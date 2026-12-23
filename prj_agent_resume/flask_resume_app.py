# -*- coding: utf-8 -*-
"""
lec07_3. 이력지원 Agent 웹 서비스 (Flask)

- lec07_2[실습]이력지원_Agent.ipynb 의 툴(PDF 추출 / 매칭 분석 / 메일 발송)과 Agent Loop 를 웹으로 옮긴 버전
- 채용공고 목록 : prj_agent_resume/lec07_jobkorea_ai.html (표 데이터만 읽어 템플릿 디자인으로 재구성)
- 화면 이동은 jQuery/Ajax 로 부분(partial) 템플릿을 받아 비동기로 교체 (history.pushState)

실행 : python flask_resume_app.py  ->  http://127.0.0.1:9898
"""
import os, re, json, uuid, hashlib, smtplib, mimetypes, threading, csv
from datetime import datetime
from pathlib import Path
from email.message import EmailMessage

import pymupdf
import anthropic
from bs4 import BeautifulSoup
from dotenv import load_dotenv
from flask import Flask, render_template, request, jsonify, abort, send_file

import warnings
warnings.filterwarnings("ignore")

# =====================================================================
# 경로 / 환경설정
# =====================================================================
BASE_DIR   = Path(__file__).resolve().parent
RAG_DIR    = BASE_DIR                         # 기본 이력서/포트폴리오 PDF, 채용공고 html/csv 위치 (프로젝트 루트)
DATA_DIR   = BASE_DIR / "data_lec07"          # 웹 서비스 전용 저장소 (기존 파일과 분리)
UPLOAD_DIR = DATA_DIR / "uploads"
UPLOAD_DIR.mkdir(parents=True, exist_ok=True)

JOB_HTML = RAG_DIR / "lec07_jobkorea_ai.html"
JOB_CSV  = RAG_DIR / "lec07_jobkorea_ai.csv"

STATE_FILE = DATA_DIR / "state.json"              # 현재 사용 중인 이력서/포트폴리오
APPS_FILE  = DATA_DIR / "applications.json"       # 메일 발송(지원) 이력
CACHE_FILE = DATA_DIR / "match_cache.json"        # AI 매칭/분석 결과 캐시

DEFAULT_RESUME     = "이력서_홍길동_추천양식.pdf"
DEFAULT_PORTFOLIO  = "이력서_홍길동_포트폴리오.pdf"
FALLBACK_RESUME    = "신입_AI개발자_가상_이력서_홍길동.pdf"   # 추천양식 PDF가 없을 때 대체

ALLOWED_EXT = {".pdf", ".doc", ".docx", ".hwp", ".hwpx", ".ppt", ".pptx", ".zip"}

load_dotenv(BASE_DIR / ".env")
ENV_MAIL_ID = os.getenv("MAIL_ID")
ENV_MAIL_PW = os.getenv("MAIL_PW")

MODEL        = "claude-opus-5-5"      # 기본 (메인 에이전트)
MODEL_WORKER = "claude-sonnet-5-5"    # 작업자/서브에이전트
MODEL_FAST   = "claude-haiku-5-5"     # 분류·라우팅 등 단순작업

_client = None
def get_client():
    global _client
    if _client is None:
        _client = anthropic.Anthropic()
    return _client


def MY_TEXT(response):
    """응답에서 text 블록만 꺼내기 (노트북 공통함수)"""
    return "".join(c.text for c in response.content if c.type == "text")


_lock = threading.Lock()

def read_json(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default

def write_json(path, data):
    with _lock:
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(path)


# =====================================================================
# 첨부파일 관리  (id 형식  rag:<파일명>  /  up:<저장파일명>)
# =====================================================================
def clean_filename(name):
    name = Path(name or "file").name
    name = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "_", name).strip(" .")
    return name or "file"

def resolve_file(file_id):
    """첨부 id -> 실제 경로 (지정 폴더 밖은 거부)"""
    if not file_id or ":" not in file_id:
        return None
    kind, name = file_id.split(":", 1)
    base = {"rag": RAG_DIR, "up": UPLOAD_DIR}.get(kind)
    if base is None:
        return None
    path = (base / name).resolve()
    if path.parent != base.resolve() or not path.is_file():
        return None
    return path

def display_name(file_id):
    kind, name = file_id.split(":", 1)
    # 업로드 파일은 "8자리접두어_원본명" 으로 저장
    return name.split("_", 1)[1] if kind == "up" and "_" in name else name

def file_info(file_id):
    path = resolve_file(file_id)
    return {
        "id": file_id,
        "name": display_name(file_id) if file_id else "",
        "exists": bool(path),
        "size": path.stat().st_size if path else 0,
        "source": "기본(프로젝트 폴더)" if file_id.startswith("rag:") else "업로드",
    }

def get_state():
    state = read_json(STATE_FILE, {})
    if not resolve_file(state.get("resume", "")):
        state["resume"] = f"rag:{DEFAULT_RESUME}" if resolve_file(f"rag:{DEFAULT_RESUME}") \
                          else f"rag:{FALLBACK_RESUME}"
    if not state.get("portfolio") or not resolve_file(state["portfolio"]):
        state["portfolio"] = f"rag:{DEFAULT_PORTFOLIO}"
    return state

def set_state(**kw):
    state = get_state()
    state.update(kw)
    write_json(STATE_FILE, state)
    return state

def list_files():
    files = []
    names = {DEFAULT_RESUME, DEFAULT_PORTFOLIO}
    names |= {p.name for p in RAG_DIR.glob("*.pdf")}
    for n in sorted(names):
        files.append(file_info(f"rag:{n}"))
    for p in sorted(UPLOAD_DIR.iterdir(), key=lambda x: x.stat().st_mtime, reverse=True):
        if p.is_file():
            files.append(file_info(f"up:{p.name}"))
    return files


# =====================================================================
# [툴1] MY_CALL_PDF : PDF 텍스트 추출
# =====================================================================
_pdf_cache = {}

def tool_pdf_reader(pdf_path):
    path = Path(pdf_path)
    if not path.is_file():
        return f"파일을 찾을 수 없습니다: {pdf_path}"
    key = (str(path), path.stat().st_mtime)
    if key in _pdf_cache:
        return _pdf_cache[key]
    doc = None
    try:
        doc = pymupdf.open(path)
        if doc.needs_pass:
            return "암호가 걸린 PDF입니다."
        if len(doc) == 0:
            return "페이지가 없는 빈 PDF입니다."
        text = "\n".join(page.get_text() for page in doc).strip()
    except pymupdf.FileDataError:
        return f"손상되었거나 유효하지 않은 PDF 파일입니다: {path.name}"
    except Exception as e:
        return f"기타 오류 발생: {e}"
    finally:
        if doc:
            doc.close()
    _pdf_cache[key] = text
    return text

def current_resume():
    """(file_id, path, text)"""
    fid = get_state()["resume"]
    path = resolve_file(fid)
    text = tool_pdf_reader(path) if path and path.suffix.lower() == ".pdf" else ""
    return fid, path, text

def resume_hash(text):
    return hashlib.sha1(text.encode("utf-8")).hexdigest()[:16]


# =====================================================================
# 채용공고 목록 : lec07_jobkorea_ai.html 의 표를 그대로 읽어온다 (+ CSV 의 경력/급여 보강)
# =====================================================================
_jobs_cache = {"mtime": None, "jobs": []}

def load_jobs():
    mtime = JOB_HTML.stat().st_mtime if JOB_HTML.exists() else None
    if _jobs_cache["mtime"] == mtime:
        return _jobs_cache["jobs"]

    extra = {}
    if JOB_CSV.exists():
        with open(JOB_CSV, encoding="utf-8-sig") as f:
            for r in csv.DictReader(f):
                extra[r.get("링크", "")] = r

    jobs = []
    if JOB_HTML.exists():
        soup = BeautifulSoup(JOB_HTML.read_text(encoding="utf-8"), "html.parser")
        headers = [th.get_text(strip=True) for th in soup.select("table thead th")]
        for tr in soup.select("table tbody tr"):
            row = dict(zip(headers, [td.get_text(" ", strip=True) for td in tr.find_all("td")]))
            a = tr.select_one("a[href]")
            href = a["href"] if a else ""
            link = href.split("#")[0]
            m = re.search(r"GI_Read/(\d+)", link)
            jid = m[1] if m else hashlib.md5(json.dumps(row, ensure_ascii=False).encode()).hexdigest()[:10]
            ex = extra.get(link, {})
            jobs.append({
                "id": jid,
                "company": row.get("업체명", ""),
                "title": row.get("공고명", ""),
                "entry_ok": row.get("신입지원가능", "") == "가능",
                "address": row.get("주소", ""),
                "deadline": row.get("마감일", ""),
                "apply_type": row.get("지원방식", "") or "공고 보기",
                "apply_href": href,
                "duty": row.get("직무", ""),
                "career": ex.get("경력", ""),
                "salary": ex.get("급여", ""),
                "link": link,
            })
    _jobs_cache.update(mtime=mtime, jobs=jobs)
    return jobs

def get_job(job_id):
    return next((j for j in load_jobs() if j["id"] == job_id), None)

def job_to_jd(job):
    return (f"회사명: {job['company']}\n공고명: {job['title']}\n경력: {job['career'] or '-'}\n"
            f"신입지원: {'가능' if job['entry_ok'] else '확인필요'}\n근무지: {job['address']}\n"
            f"마감일: {job['deadline']}\n직무: {job['duty']}\n급여: {job['salary'] or '회사내규'}")

def deadline_dday(deadline):
    try:
        d = datetime.strptime(deadline, "%Y-%m-%d").date()
        diff = (d - datetime.now().date()).days
        return "D-Day" if diff == 0 else (f"D-{diff}" if diff > 0 else "마감")
    except ValueError:
        return deadline or "-"


# =====================================================================
# 매칭률 : AI 일괄 분석(캐시) + API 미사용 시 키워드 기반 추정
# =====================================================================
KEYWORDS = ["python", "파이썬", "llm", "rag", "agent", "에이전트", "ai", "인공지능", "머신러닝", "딥러닝",
            "ml", "nlp", "자연어", "챗봇", "데이터", "백엔드", "api", "flask", "fastapi", "django",
            "sql", "db", "java", "javascript", "react", "웹", "프론트", "클라우드", "aws", "docker",
            "vision", "비전", "이미지", "cctv", "음성", "pytorch", "tensorflow", "langchain", "엔지니어",
            "서비스개발", "자동화", "sap", "erp", "si", "솔루션", "반도체", "로봇", "iot"]

def keyword_score(job, resume_text):
    rt = resume_text.lower()
    jt = f"{job['title']} {job['duty']}".lower()
    job_kw = [k for k in KEYWORDS if k in jt]
    hit = [k for k in job_kw if k in rt]
    ratio = len(hit) / len(job_kw) if job_kw else 0.3
    score = 30 + ratio * 50 + (12 if job["entry_ok"] else 0) + (5 if re.search(r"ai|llm|에이전트|agent", jt) else 0)
    return max(5, min(95, round(score))), (f"키워드 일치: {', '.join(hit[:5])}" if hit else "직무 키워드 일치 적음")

MATCH_STATE = {"running": False, "error": None, "started": None}

SCORE_TOOL = {
    "name": "report_match_scores",
    "description": "각 채용공고별 이력서 적합도(매칭률)를 보고한다.",
    "input_schema": {
        "type": "object",
        "properties": {
            "results": {
                "type": "array",
                "items": {
                    "type": "object",
                    "properties": {
                        "job_id": {"type": "string"},
                        "score":  {"type": "integer", "description": "매칭률 0~100"},
                        "reason": {"type": "string",  "description": "핵심 근거 40자 이내"},
                    },
                    "required": ["job_id", "score", "reason"],
                },
            }
        },
        "required": ["results"],
    },
}

def run_ai_matching(text, rh):
    try:
        jobs = load_jobs()
        jd_lines = "\n".join(f"[{j['id']}] {j['company']} | {j['title']} | 경력:{j['career'] or '-'} | "
                             f"신입:{'가능' if j['entry_ok'] else '확인필요'} | 직무:{j['duty']}" for j in jobs)
        res = get_client().messages.create(
            model=MODEL_FAST, max_tokens=12000,
            system="너는 다년간 해당 업무에 종사한 실무 팀장이거나 IT 채용 매칭 전문가이다.",
            tools=[SCORE_TOOL], tool_choice={"type": "tool", "name": "report_match_scores"},
            messages=[{"role": "user", "content":
                f"""아래 이력서와 채용공고 목록을 비교해 공고별 매칭률(0~100)을 산정하라.
                    - 이력서에 기재된 모든 프로젝트는 포트폴리오와 git URL을 첨부한 상태이다. 포트폴리오에 대한 분석은 제외한다.
                    - 채점 기준(합계 100점) : 직무 연관성 40점 + 기술스택 일치 30점 + 신입 지원 가능 여부/경력요건 20점 + 성장 가능성 10점
                    - 점수는 5점 단위로 뭉치지 말고 1점 단위로 공고 간 차이가 드러나게 산정한다.
                      (신입 AI 개발자 이력서와 잘 맞는 공고는 80점 이상, 무관한 공고는 40점 미만이 되도록 폭넓게 분포시킨다)
                    - 모든 공고(job_id)에 대해 빠짐없이 보고한다.
                    <resume>{text}</resume>
                    <jobs>{jd_lines}</jobs>"""}])
        block = next(b for b in res.content if b.type == "tool_use")
        scores = {}
        for r in block.input.get("results", []):
            try:
                scores[str(r["job_id"])] = {"score": max(0, min(100, int(r["score"]))), "reason": r.get("reason", "")}
            except (KeyError, ValueError, TypeError):
                continue
        cache = read_json(CACHE_FILE, {})
        entry = cache.setdefault(rh, {})
        entry.update(scores=scores, updated=datetime.now().strftime("%Y-%m-%d %H:%M"), model=MODEL_FAST)
        write_json(CACHE_FILE, cache)
        MATCH_STATE["error"] = None
    except Exception as e:
        MATCH_STATE["error"] = f"AI 매칭 실패: {e}"
    finally:
        MATCH_STATE["running"] = False

def start_ai_matching():
    if MATCH_STATE["running"]:
        return False
    _, _, text = current_resume()
    if not text:
        MATCH_STATE["error"] = "이력서(PDF) 텍스트를 읽을 수 없습니다."
        return False
    MATCH_STATE.update(running=True, error=None, started=datetime.now().strftime("%H:%M:%S"))
    threading.Thread(target=run_ai_matching, args=(text, resume_hash(text)), daemon=True).start()
    return True

def jobs_with_scores():
    """공고 + 매칭률 + 지원여부"""
    _, _, text = current_resume()
    rh = resume_hash(text)
    ai = read_json(CACHE_FILE, {}).get(rh, {})
    ai_scores = ai.get("scores", {})
    applied = applied_map()
    out = []
    for j in load_jobs():
        s = ai_scores.get(j["id"])
        if s:
            score, reason, src = s["score"], s["reason"], "AI"
        else:
            score, reason = keyword_score(j, text)
            src = "추정"
        out.append({**j, "score": score, "reason": reason, "score_src": src,
                    "dday": deadline_dday(j["deadline"]), "applied": applied.get(j["id"])})
    meta = {"ai": bool(ai_scores), "updated": ai.get("updated"), "running": MATCH_STATE["running"],
            "error": MATCH_STATE["error"]}
    return out, meta


# =====================================================================
# [툴2] MY_CALL_MATCH_JOB : 이력서-채용공고 적합도 상세 분석 (노트북 프롬프트)
# =====================================================================
def tool_match_job(resume, jd):
    res = get_client().messages.create(
        model=MODEL_FAST, max_tokens=4000,
        system="너는 다년간 해당 업무에 종사한 실무 팀장이거나 IT 채용 매칭 전문가이다.",
        messages=[{"role": "user", "content":
            f"""  0.이력서에 기재된 모든 프로젝트는 포트폴리오와 git URL을 첨부한 상태이다. 포트폴리오에 대한 분석은 제외하다.
                  1.이력서 {resume}와 채용공고 {jd} 내용을 분석후 적합도를 표 행태로 출력하시오.
                  <info>적합도점수(1~5점)   강점(1~5점)   부족한 점(1~5점)</info>
                  2.적합도에 대한 총평 300자 이내로 요약하시오.
                  3.향후 개선 방향 및 보완 사항을 100자 이내로 요약하시오.
                  4.AI신입개발 직군에 지원하면 붙을 확률은?(0.0~1.0으로 추론)
                  (마크다운 형식으로 출력)"""}])
    return MY_TEXT(res)


# =====================================================================
# [툴3] MY_CALL_SEND_EMAIL : Gmail 발송 (첨부 2개 이상 가능)
# =====================================================================
def tool_send_email(to, title, content, file_paths=None):
    if not ENV_MAIL_ID:
        raise ValueError("Gmail관련 MAIL_ID .env 설정이 없습니다.")
    if not ENV_MAIL_PW:
        raise ValueError("Gmail관련 MAIL_PW .env 설정이 없습니다.")

    msg = EmailMessage()
    msg["Subject"] = title
    msg["From"]    = ENV_MAIL_ID
    msg["To"]      = to
    msg.set_content(content)

    attached = []
    for p in file_paths or []:
        path = Path(p)
        if not path.is_file():
            raise FileNotFoundError(f"첨부파일을 찾을 수 없습니다: {path.name}")
        mime_type, _ = mimetypes.guess_type(path.name)
        maintype, subtype = mime_type.split("/", 1) if mime_type else ("application", "octet-stream")
        with open(path, "rb") as f:
            msg.add_attachment(f.read(), maintype=maintype, subtype=subtype, filename=path.name)
        attached.append(path.name)

    with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=30) as smtp:
        smtp.login(ENV_MAIL_ID, ENV_MAIL_PW)
        smtp.send_message(msg)
    return f"메일 발송 완료 -> {to} (첨부 {len(attached)}건: {', '.join(attached)})"


EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")

def load_apps():
    return read_json(APPS_FILE, [])

def applied_map():
    """job_id -> 가장 최근 '지원완료' 기록"""
    m = {}
    for a in load_apps():
        if a.get("status") == "지원완료" and a.get("job_id"):
            m[a["job_id"]] = a
    return m

def record_app(job, to, title, content, attach_ids, status, error=None, via="web"):
    apps = load_apps()
    rec = {
        "id": uuid.uuid4().hex[:10],
        "job_id": job["id"] if job else "",
        "company": job["company"] if job else "",
        "job_title": job["title"] if job else "",
        "to": to, "title": title, "content": content,
        "attachments": [display_name(a) for a in attach_ids],
        "status": status, "error": error, "via": via,
        "sent_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }
    apps.append(rec)
    write_json(APPS_FILE, apps)
    return rec


# =====================================================================
# 메일 초안 작성 (노트북 MY_CALL_SEND_EMAIL description 규칙)
# =====================================================================
DRAFT_TOOL = {
    "name": "write_mail",
    "description": "지원 메일 제목과 본문을 작성한다.",
    "input_schema": {"type": "object",
                     "properties": {"title": {"type": "string"}, "content": {"type": "string"}},
                     "required": ["title", "content"]},
}

def make_draft(job, resume_text, max_len=200):
    messages = [{"role": "user", "content":
        f"""아래 채용공고 담당자에게 보낼 지원 메일을 작성하라.
            - AI가 작성한 티를 내지 말고 신입 채용지원자답게 자연스럽고 정중하게 작성하라.
            - 본문은 공백 포함 {max_len}자 이내(4~5문장), 맺음말은 반드시 '감사합니다.'로 끝낸다.
            - 이력서와 포트폴리오를 첨부했다는 사실을 언급한다.
            - 제목은 '[지원] 공고명(30자 이내로 요약) - 지원자 이름' 형식으로 작성한다.
            <job>{job_to_jd(job)}</job>
            <resume>{resume_text[:6000]}</resume>"""}]
    for _ in range(2):                                    # 200자 초과 시 1회 재작성 요청
        res = get_client().messages.create(
            model=MODEL_FAST, max_tokens=2000,
            system="너는 신입 AI 개발자 채용에 지원하는 지원자 본인이다.",
            tools=[DRAFT_TOOL], tool_choice={"type": "tool", "name": "write_mail"}, messages=messages)
        block = next(b for b in res.content if b.type == "tool_use")
        title, content = block.input["title"], block.input["content"].strip()
        if len(content) <= max_len + 20:
            break
        messages += [{"role": "assistant", "content": res.content},
                     {"role": "user", "content": [{"type": "tool_result", "tool_use_id": block.id,
                      "content": f"본문이 {len(content)}자로 너무 깁니다. 핵심만 남겨 {max_len}자 이내로 다시 작성하라."}]}]
    if not content.endswith("감사합니다."):
        content = content.rstrip() + "\n감사합니다."
    return title, content

def fallback_draft(job, resume_text):
    name = "지원자"
    m = re.search(r"(?:성명|이름)\s*[:：]?\s*([가-힣]{2,4})", resume_text)
    if m:
        name = m[1]
    elif "홍길동" in resume_text:
        name = "홍길동"
    title = f"[지원] {job['title'][:40]} - {name}"
    content = (f"안녕하세요, {job['company']} 채용 담당자님.\n"
               f"이번 공고를 보고 지원하게 된 신입 개발자 {name}입니다.\n"
               f"이력서와 포트폴리오를 첨부드리니 검토 부탁드립니다.\n"
               f"귀사에서 함께 성장할 기회를 주신다면 성실히 배우며 기여하겠습니다.\n감사합니다.")
    return title, content


# =====================================================================
# Agent Loop (노트북 MY_AGENT_LOOP 웹 버전)
# =====================================================================
AGENT_TOOLS = [
    {"name": "MY_CALL_PDF",
     "description": "현재 등록된 이력서 PDF 파일에서 텍스트를 추출한다. 이력서 내용이 필요할 때 사용한다.",
     "input_schema": {"type": "object", "properties": {}, "required": []}},
    {"name": "MY_CALL_JOB_LIST",
     "description": "수집된 채용공고 목록을 매칭률 높은 순으로 조회한다. 각 공고의 job_id, 회사명, 공고명, 직무, 매칭률, 지원여부를 반환한다.",
     "input_schema": {"type": "object",
                      "properties": {"top_n": {"type": "integer", "description": "조회할 개수(기본 10)"},
                                     "keyword": {"type": "string", "description": "회사명/공고명/직무 검색어(선택)"}},
                      "required": []}},
    {"name": "MY_CALL_MATCH_JOB",
     "description": "이력서와 특정 채용공고(job_id)의 적합도를 상세 분석한다.",
     "input_schema": {"type": "object", "properties": {"job_id": {"type": "string"}}, "required": ["job_id"]}},
    {"name": "MY_CALL_SEND_EMAIL",
     "description": """매칭결과에서 사용자가 지정한 채용담당자에게 메일을 발송한다. 이력서/포트폴리오는 자동 첨부된다.
                       이때 발송 메일 내용은 AI 작성한 티를 내지말고 신입 채용지원자 답게 작성하라.
                       메일 내용은 200자 이내로 작성하고 맺음말은 '감사합니다.'로 작성하라""",
     "input_schema": {"type": "object",
                      "properties": {"to": {"type": "string"}, "title": {"type": "string"},
                                     "content": {"type": "string"},
                                     "job_id": {"type": "string", "description": "지원하는 공고의 job_id"}},
                      "required": ["to", "title", "content", "job_id"]}},
]

def default_attach_ids():
    st = get_state()
    return [fid for fid in (st["resume"], st["portfolio"]) if resolve_file(fid)]

def agent_execute(name, x, real_send):
    if name == "MY_CALL_PDF":
        _, path, text = current_resume()
        return text or "이력서 PDF를 읽을 수 없습니다."
    if name == "MY_CALL_JOB_LIST":
        jobs, _ = jobs_with_scores()
        kw = (x.get("keyword") or "").lower()
        if kw:
            jobs = [j for j in jobs if kw in f"{j['company']} {j['title']} {j['duty']}".lower()]
        jobs = sorted(jobs, key=lambda j: j["score"], reverse=True)[: int(x.get("top_n") or 10)]
        return json.dumps([{"job_id": j["id"], "회사명": j["company"], "공고명": j["title"], "직무": j["duty"],
                            "경력": j["career"], "마감일": j["deadline"], "매칭률": j["score"],
                            "지원여부": "지원완료" if j["applied"] else "미지원"} for j in jobs], ensure_ascii=False)
    if name == "MY_CALL_MATCH_JOB":
        job = get_job(str(x.get("job_id")))
        if not job:
            raise ValueError("해당 job_id 공고가 없습니다.")
        return tool_match_job(current_resume()[2], job_to_jd(job))
    if name == "MY_CALL_SEND_EMAIL":
        job = get_job(str(x.get("job_id")))
        to = (x.get("to") or "").strip()
        if not EMAIL_RE.match(to):
            raise ValueError("수신 메일 주소 형식이 올바르지 않습니다.")
        ids = default_attach_ids()
        if not real_send:
            return f"[모의 발송] 실제 메일은 발송되지 않았습니다. -> {to} / 첨부: {[display_name(i) for i in ids]}"
        try:
            out = tool_send_email(to, x["title"], x["content"], [resolve_file(i) for i in ids])
            record_app(job, to, x["title"], x["content"], ids, "지원완료", via="agent")
            return out
        except Exception as e:
            record_app(job, to, x["title"], x["content"], ids, "발송실패", str(e), via="agent")
            raise
    raise ValueError(f"알 수 없는 툴: {name}")

def MY_AGENT_LOOP(user_msg, real_send=False, max_turns=10):
    system = "너는 취업 지원 자동화 에이전트다. 필요하면 툴을 사용한다. 최종 보고는 마크다운으로 간결하게 작성한다."
    history = [{"role": "user", "content": user_msg}]
    logs = []
    for turn in range(max_turns):
        res = get_client().messages.create(model=MODEL_FAST, max_tokens=16000, system=system,
                                           tools=AGENT_TOOLS, messages=history)
        history.append({"role": "assistant", "content": res.content})
        if res.stop_reason != "tool_use":
            return MY_TEXT(res), logs
        results = []
        for b in res.content:
            if b.type != "tool_use":
                continue
            try:
                out, is_err = agent_execute(b.name, b.input or {}, real_send), False
            except Exception as e:
                out, is_err = f"Error: {e}", True
            logs.append({"turn": turn, "tool": b.name, "input": b.input, "output": str(out)[:300], "error": is_err})
            results.append({"type": "tool_result", "tool_use_id": b.id, "content": str(out), "is_error": is_err})
        history.append({"role": "user", "content": results})
    return "최대 반복 횟수 초과", logs


# =====================================================================
# Flask
# =====================================================================
app = Flask(__name__, template_folder=str(BASE_DIR / "templates"))
app.config["MAX_CONTENT_LENGTH"] = 20 * 1024 * 1024
app.json.ensure_ascii = False

PAGES = {"dashboard": "대시보드", "jobs": "채용공고", "apply": "지원하기",
         "resume": "이력서 관리", "sent": "메일발송리스트", "agent": "AI 에이전트"}

def common_ctx():
    st = get_state()
    return {"state": st, "resume_info": file_info(st["resume"]), "portfolio_info": file_info(st["portfolio"]),
            "mail_id": ENV_MAIL_ID or "", "mail_ready": bool(ENV_MAIL_ID and ENV_MAIL_PW)}


# ---------------- 전체 화면(최초 진입/새로고침) : 레이아웃만 내려주고 내용은 Ajax 로 ----------------
@app.route("/")
@app.route("/<page>")
@app.route("/apply/<job_id>")
def shell(page="dashboard", job_id=None):
    if job_id:
        page = "apply"
    if page not in PAGES:
        abort(404)
    return render_template("lec07_3_base.html", page=page, pages=PAGES, **common_ctx())


# ---------------- 부분 화면(partial) ----------------
@app.route("/partial/dashboard")
def p_dashboard():
    jobs, meta = jobs_with_scores()
    apps = load_apps()
    top5, seen = [], set()                               # 같은 업체·공고명 중복 게시는 1건만 노출
    for j in sorted(jobs, key=lambda j: j["score"], reverse=True):
        key = (j["company"], j["title"])
        if key not in seen:
            seen.add(key)
            top5.append(j)
        if len(top5) == 5:
            break
    done = [a for a in apps if a["status"] == "지원완료"]
    stats = {
        "total": len(jobs),
        "entry": sum(j["entry_ok"] for j in jobs),
        "applied": len({a["job_id"] for a in done}),
        "avg": round(sum(j["score"] for j in jobs) / len(jobs)) if jobs else 0,
        "high": sum(j["score"] >= 80 for j in jobs),
        "closing": sum(j["dday"].startswith("D-") and j["dday"] != "D-Day" and int(j["dday"][2:]) <= 7
                       for j in jobs) + sum(j["dday"] == "D-Day" for j in jobs),
    }
    dist = [sum(lo <= j["score"] < hi for j in jobs) for lo, hi in ((0, 40), (40, 60), (60, 80), (80, 101))]
    return render_template("lec07_3_dashboard.html", top5=top5, stats=stats, meta=meta, dist=dist,
                           recent=list(reversed(apps))[:5], **common_ctx())

@app.route("/partial/jobs")
def p_jobs():
    jobs, meta = jobs_with_scores()
    return render_template("lec07_3_jobs.html", jobs=jobs, meta=meta, **common_ctx())

@app.route("/partial/apply")
@app.route("/partial/apply/<job_id>")
def p_apply(job_id=None):
    jobs, meta = jobs_with_scores()
    job = next((j for j in jobs if j["id"] == job_id), None) if job_id else None
    top = sorted(jobs, key=lambda j: j["score"], reverse=True)
    cache = read_json(CACHE_FILE, {}).get(resume_hash(current_resume()[2]), {})
    detail = cache.get("details", {}).get(job_id) if job_id else None
    return render_template("lec07_3_apply.html", job=job, jobs=top, detail=detail,
                           default_attach=[file_info(i) for i in default_attach_ids()], **common_ctx())

@app.route("/partial/resume")
def p_resume():
    _, _, text = current_resume()
    cache = read_json(CACHE_FILE, {}).get(resume_hash(text), {})
    return render_template("lec07_3_resume.html", files=list_files(), analysis=cache.get("resume_analysis"),
                           text_len=len(text), **common_ctx())

@app.route("/partial/sent")
def p_sent():
    jobs, _ = jobs_with_scores()
    apps = list(reversed(load_apps()))
    by_job = {}
    for a in apps:
        by_job.setdefault(a["job_id"], []).append(a)
    for j in jobs:
        j["history"] = by_job.get(j["id"], [])
    jobs.sort(key=lambda j: (j["applied"] is None, -(j["score"])))
    stats = {"total": len(jobs), "applied": sum(1 for j in jobs if j["applied"]),
             "failed": sum(a["status"] == "발송실패" for a in apps), "mails": len(apps)}
    stats["rate"] = round(stats["applied"] / stats["total"] * 100) if stats["total"] else 0
    return render_template("lec07_3_sent.html", jobs=jobs, apps=apps, stats=stats, **common_ctx())

@app.route("/partial/agent")
def p_agent():
    return render_template("lec07_3_agent.html", **common_ctx())


# ---------------- API ----------------
@app.post("/api/match/run")
def api_match_run():
    started = start_ai_matching()
    return jsonify(ok=started or MATCH_STATE["running"], running=MATCH_STATE["running"], error=MATCH_STATE["error"])

@app.get("/api/match/status")
def api_match_status():
    _, meta = jobs_with_scores()
    return jsonify(meta)

@app.post("/api/match/<job_id>")
def api_match_detail(job_id):
    job = get_job(job_id)
    if not job:
        return jsonify(error="공고를 찾을 수 없습니다."), 404
    _, _, text = current_resume()
    if not text:
        return jsonify(error="이력서(PDF) 텍스트를 읽을 수 없습니다."), 400
    try:
        result = tool_match_job(text, job_to_jd(job))
    except Exception as e:
        return jsonify(error=f"AI 분석 실패: {e}"), 500
    cache = read_json(CACHE_FILE, {})
    entry = cache.setdefault(resume_hash(text), {})
    entry.setdefault("details", {})[job_id] = {"text": result, "updated": datetime.now().strftime("%Y-%m-%d %H:%M")}
    write_json(CACHE_FILE, cache)
    return jsonify(result=result)

@app.post("/api/resume/analyze")
def api_resume_analyze():
    _, _, text = current_resume()
    if not text:
        return jsonify(error="이력서(PDF) 텍스트를 읽을 수 없습니다."), 400
    try:
        res = get_client().messages.create(
            model=MODEL_FAST, max_tokens=4000, system="너는 취업 지원을 하는 컨설턴트이다.",
            messages=[{"role": "user", "content": f"""1.이력서 {text} 내용을 분석후 표 행태로 출력하시오.
                        <info>기술력(1~5점)   경력(1~5점)   기타_학력/자격등(1~5점)</info>
                        2.이력서에 대한 총평 300자 이내로 요약하시오.
                        3.향후 개선 방향 및 보완 사항을 100자 이내로 요약하시오.
                        4.AI신입개발 직군에 지원하면 붙을 확률은?(0.0~1.0으로 추론)
                        (마크다운 형식으로 출력)"""}])
        result = MY_TEXT(res)
    except Exception as e:
        return jsonify(error=f"AI 분석 실패: {e}"), 500
    cache = read_json(CACHE_FILE, {})
    cache.setdefault(resume_hash(text), {})["resume_analysis"] = {
        "text": result, "updated": datetime.now().strftime("%Y-%m-%d %H:%M")}
    write_json(CACHE_FILE, cache)
    return jsonify(result=result)

@app.post("/api/draft/<job_id>")
def api_draft(job_id):
    job = get_job(job_id)
    if not job:
        return jsonify(error="공고를 찾을 수 없습니다."), 404
    _, _, text = current_resume()
    try:
        title, content = make_draft(job, text)
        src = "AI"
    except Exception as e:
        title, content = fallback_draft(job, text)
        src = f"기본 양식 (AI 실패: {str(e)[:80]})"
    return jsonify(title=title, content=content, source=src)

@app.post("/api/upload")
def api_upload():
    f = request.files.get("file")
    if not f or not f.filename:
        return jsonify(error="파일이 없습니다."), 400
    name = clean_filename(f.filename)
    ext = Path(name).suffix.lower()
    if ext not in ALLOWED_EXT:
        return jsonify(error=f"허용되지 않는 형식입니다. ({', '.join(sorted(ALLOWED_EXT))})"), 400
    role = request.form.get("role", "")          # resume | portfolio | (첨부용 빈값)
    if role == "resume" and ext != ".pdf":
        return jsonify(error="이력서는 PDF 파일만 등록할 수 있습니다."), 400
    stored = f"{uuid.uuid4().hex[:8]}_{name}"
    f.save(UPLOAD_DIR / stored)
    fid = f"up:{stored}"
    if role in ("resume", "portfolio"):
        set_state(**{role: fid})
    return jsonify(file=file_info(fid), state=get_state())

@app.post("/api/files/use")
def api_files_use():
    data = request.get_json(silent=True) or {}
    fid, role = data.get("id", ""), data.get("role", "")
    if role not in ("resume", "portfolio") or not resolve_file(fid):
        return jsonify(error="잘못된 요청입니다."), 400
    if role == "resume" and not fid.lower().endswith(".pdf"):
        return jsonify(error="이력서는 PDF 파일만 사용할 수 있습니다."), 400
    return jsonify(state=set_state(**{role: fid}))

@app.post("/api/files/delete")
def api_files_delete():
    fid = (request.get_json(silent=True) or {}).get("id", "")
    path = resolve_file(fid)
    if not fid.startswith("up:") or not path:
        return jsonify(error="업로드한 파일만 삭제할 수 있습니다."), 400
    path.unlink()
    st = read_json(STATE_FILE, {})
    for k in ("resume", "portfolio"):
        if st.get(k) == fid:
            st.pop(k)
    write_json(STATE_FILE, st)
    return jsonify(ok=True, state=get_state())

@app.get("/files/<path:fid>")
def view_file(fid):
    path = resolve_file(fid)
    if not path:
        abort(404)
    return send_file(path, download_name=display_name(fid), as_attachment=request.args.get("dl") == "1")

@app.post("/api/apply")
def api_apply():
    d = request.get_json(silent=True) or {}
    job = get_job(d.get("job_id", ""))
    to, title, content = (d.get("to") or "").strip(), (d.get("title") or "").strip(), (d.get("content") or "").strip()
    ids = [i for i in d.get("attachments", []) if isinstance(i, str)]
    if not job:
        return jsonify(error="공고를 선택하세요."), 400
    if not EMAIL_RE.match(to):
        return jsonify(error="수신 메일 주소 형식이 올바르지 않습니다."), 400
    if not title or not content:
        return jsonify(error="제목과 본문을 입력하세요."), 400
    paths = [resolve_file(i) for i in ids]
    if any(p is None for p in paths):
        return jsonify(error="첨부파일 중 찾을 수 없는 파일이 있습니다."), 400
    try:
        msg = tool_send_email(to, title, content, paths)
    except Exception as e:
        rec = record_app(job, to, title, content, ids, "발송실패", str(e))
        return jsonify(error=f"메일 발송 실패: {e}", record=rec), 500
    rec = record_app(job, to, title, content, ids, "지원완료")
    return jsonify(ok=True, message=msg, record=rec)

@app.post("/api/agent")
def api_agent():
    d = request.get_json(silent=True) or {}
    msg = (d.get("message") or "").strip()
    if not msg:
        return jsonify(error="요청 내용을 입력하세요."), 400
    try:
        answer, logs = MY_AGENT_LOOP(msg, real_send=bool(d.get("real_send")))
    except Exception as e:
        return jsonify(error=f"에이전트 실행 실패: {e}"), 500
    return jsonify(answer=answer, logs=logs)


if __name__ == "__main__":
    app.run(host="127.0.0.1", port=9898, debug=True)
