import base64, csv, hashlib, io, os, secrets, sqlite3, struct, sys, time, re, json, threading, uuid
from datetime import datetime, timedelta
from functools import wraps
from urllib.parse import parse_qsl, quote, urlencode
from urllib.request import Request, urlopen
from flask import Flask, request, redirect, Response, render_template_string, g, url_for, session

try:
    import simple_websocket
except ImportError:
    simple_websocket = None

# ----------------------------- config --------------------------------------
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB = os.environ.get("PORTAL_DB", os.path.join(BASE_DIR, "portal.db"))
TRACE_LOG = os.environ.get("TRACE_LOG", os.path.join(BASE_DIR, "trace.log"))
TRACE_MAX_BODY = int(os.environ.get("TRACE_MAX_BODY", "16384"))
TRACE_PATHS = ("/v1/ping", "/v1/auth", "/v1/auth-successful", "/v1/auth-fail")
TRACE_HEADERS = ("host", "user-agent", "content-type")
WS_PATH = os.environ.get("WS_PATH", "/ws")
_TRACE_LOCK = threading.Lock()
_WS_LOCK = threading.Lock()
_WS_CLIENTS = {}  # key -> {"sock": ..., "gw_ids": set(), "device_id": str, "send_lock": Lock}

ADMIN_USER = os.environ.get("ADMIN_USER", "admin")
ADMIN_PASS = os.environ.get("ADMIN_PASS", "admin123")
ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"

OTP_TTL = int(os.environ.get("OTP_TTL", "300"))          # 5 min
OTP_MAX_ATTEMPTS = int(os.environ.get("OTP_MAX_ATTEMPTS", "5"))
OTP_COOLDOWN = int(os.environ.get("OTP_COOLDOWN", "30"))
DEFAULT_SESSION_MINUTES = int(os.environ.get("DEFAULT_SESSION_MINUTES", "60"))
_q = os.environ.get("DEFAULT_SESSION_QUOTA_MB", "")
DEFAULT_SESSION_QUOTA_MB = int(_q) if _q else None
ONLINE_WINDOW = 180

# ApFree WiFiDog auth_code values, as defined in the firmware source (src/auth.h)
AUTH_DENIED = 0              # firewall block + remove client
AUTH_ALLOWED = 1
AUTH_VALIDATION = 5
AUTH_VALIDATION_FAILED = 6   # firewall block + remove client

GW_KEYS = ("gw_address", "gw_port", "gw_id", "ip", "mac", "url")

app = Flask(__name__)

# ----------------------------- trace logger --------------------------------
def _truncate(val, limit=TRACE_MAX_BODY):
    if val is None:
        return None
    if len(val) <= limit:
        return val
    return val[:limit] + f"...<truncated {len(val) - limit} bytes>"

def _filtered_headers(headers):
    return {k: v for k, v in headers.items() if k.lower() in TRACE_HEADERS}

def _parsed_query_dict():
    return {k: v for k, v in request.args.items()}

def _parsed_form_dict():
    return {k: v for k, v in request.form.items()} if request.form else {}

def write_trace_line(kind, payload):
    ts = time.strftime("%H:%M:%S")
    line = f"{ts} | {kind:<20} {json.dumps(payload, ensure_ascii=False, default=str)}"
    with _TRACE_LOCK:
        parent = os.path.dirname(os.path.abspath(TRACE_LOG))
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(TRACE_LOG, "a", encoding="utf-8") as f:
            f.write(line + "\n")

def write_trace(event):
    direction = event.get("direction", "TRACE")
    write_trace_line(direction, event)

# ----------------------------- websocket helpers ---------------------------
WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

def _ws_accept_key(key):
    return base64.b64encode(hashlib.sha1((key + WS_GUID).encode("ascii")).digest()).decode("ascii")

def _ws_frame(opcode, payload):
    length = len(payload)
    if length < 126:
        header = struct.pack("!BB", 0x80 | opcode, length)
    elif length < 65536:
        header = struct.pack("!BBH", 0x80 | opcode, 126, length)
    else:
        header = struct.pack("!BBQ", 0x80 | opcode, 127, length)
    return header + payload

def _ws_send_text(client, text):
    with client["send_lock"]:
        client["sock"].sendall(_ws_frame(0x1, text.encode("utf-8")))

def _ws_recv_exact(sock, n):
    data = bytearray()
    while len(data) < n:
        chunk = sock.recv(n - len(data))
        if not chunk:
            return None
        data.extend(chunk)
    return bytes(data)

def _ws_recv_frame(sock):
    hdr = _ws_recv_exact(sock, 2)
    if hdr is None:
        return None, None
    b1, b2 = hdr[0], hdr[1]
    opcode = b1 & 0x0F
    masked = bool(b2 & 0x80)
    length = b2 & 0x7F
    if length in (126, 127):
        ext = _ws_recv_exact(sock, 2 if length == 126 else 8)
        if ext is None:
            return None, None
        length = int.from_bytes(ext, "big")
    if length > 1048576:
        return None, None
    mask = _ws_recv_exact(sock, 4) if masked else b""
    data = _ws_recv_exact(sock, length)
    if mask is None or data is None:
        return None, None
    if masked:
        data = bytes(b ^ mask[i % 4] for i, b in enumerate(data))
    return opcode, data

def send_ws_kickoff(gw_id, ip, mac, device_id=None):
    """Deliver the documented WebSocket 'kickoff' message.

    Per AUTH_SERVER_API_EN.md section 3.3:
      "Type: 'kickoff' ... validates device_id and gw_id. If correct and
       client exists, applies firewall rules to deny access and removes
       the client from the active list."
    """
    if not mac and not ip:
        return 0
    sent = 0
    with _WS_LOCK:
        targets = []
        for entry in _WS_CLIENTS.values():
            if gw_id and gw_id in entry["gw_ids"]:
                targets.append(entry)
            elif device_id and entry["device_id"] == device_id:
                targets.append(entry)
        if not targets and not gw_id and not device_id:
            targets = list(_WS_CLIENTS.values())
    if not targets:
        write_trace({
            "direction": "SERVER->AP_WS_KICK_SKIP",
            "gw_id": gw_id,
            "device_id": device_id,
            "reason": "no_ws_target",
            "connected_gw_ids": [sorted(e["gw_ids"]) for e in _WS_CLIENTS.values()],
        })
        return 0
    for entry in targets:
        dev_id = device_id or entry["device_id"] or gw_id or ""
        msg = {
            "type": "kickoff",
            "client_ip": ip or "",
            "client_mac": (mac or "").lower(),
            "device_id": dev_id,
            "gw_id": gw_id or "",
        }
        try:
            _ws_send_text(entry, json.dumps(msg))
            sent += 1
            write_trace({
                "direction": "SERVER->AP_WS_KICK",
                "gw_id": gw_id,
                "device_id": dev_id,
                "client_ip": ip,
                "client_mac": mac,
            })
        except Exception as e:
            write_trace({
                "direction": "SERVER->AP_WS_ERR",
                "gw_id": gw_id,
                "error": str(e),
            })
    return sent

def push_kickoffs_for_sessions(rows):
    conn = None
    try:
        conn = sqlite3.connect(DB, timeout=5)
        conn.row_factory = sqlite3.Row
        for r in rows:
            gw_id = r["gw_id"] if "gw_id" in r.keys() else None
            ip = r["ip"] if "ip" in r.keys() else None
            mac = r["mac"] if "mac" in r.keys() else None
            dev_id = None
            if gw_id:
                ap = conn.execute("SELECT device_id FROM access_points WHERE gw_id=?", (gw_id,)).fetchone()
                if ap:
                    dev_id = ap["device_id"]
            send_ws_kickoff(gw_id, ip, mac, device_id=dev_id)
    finally:
        if conn:
            conn.close()

# ----------------------------- schema --------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS client_samples (
    ts INTEGER PRIMARY KEY,
    total INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS settings (
    key TEXT PRIMARY KEY,
    value TEXT
);
CREATE TABLE IF NOT EXISTS vouchers (
    code TEXT PRIMARY KEY,
    minutes INTEGER NOT NULL,
    quota_mb INTEGER,
    status TEXT NOT NULL DEFAULT 'unused',
    first_used_at INTEGER,
    created_at INTEGER NOT NULL,
    note TEXT
);
CREATE TABLE IF NOT EXISTS sessions (
    token TEXT PRIMARY KEY,
    code TEXT REFERENCES vouchers(code),
    phone TEXT,
    auth_method TEXT NOT NULL DEFAULT 'voucher',
    otp_verified INTEGER NOT NULL DEFAULT 0,
    otp_code_id INTEGER,
    mac TEXT,
    gw_id TEXT,
    ip TEXT,
    consumed INTEGER NOT NULL DEFAULT 0,
    incoming INTEGER NOT NULL DEFAULT 0,
    outgoing INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL,
    last_seen INTEGER,
    is_online INTEGER DEFAULT 0,
    online_time INTEGER,
    kicked INTEGER NOT NULL DEFAULT 0,
    kicked_at INTEGER,
    expires_at INTEGER,
    quota_mb INTEGER,
    first_login INTEGER
);
CREATE TABLE IF NOT EXISTS access_points (
    gw_id TEXT PRIMARY KEY,
    device_id TEXT,
    last_ping INTEGER,
    ip TEXT,
    ssid TEXT,
    online_clients INTEGER,
    sys_uptime INTEGER,
    wifidog_uptime INTEGER,
    cpu_usage TEXT,
    last_meta TEXT
);
CREATE TABLE IF NOT EXISTS users (
    phone TEXT PRIMARY KEY,
    name TEXT,
    status TEXT NOT NULL DEFAULT 'active',
    session_minutes INTEGER NOT NULL DEFAULT 60,
    session_quota_mb INTEGER,
    expires_at INTEGER,
    created_at INTEGER NOT NULL,
    last_login INTEGER
);
CREATE TABLE IF NOT EXISTS otp_codes (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    phone TEXT NOT NULL,
    code TEXT NOT NULL,
    purpose TEXT NOT NULL,
    voucher_code TEXT,
    created_at INTEGER NOT NULL,
    expires_at INTEGER NOT NULL,
    attempts INTEGER NOT NULL DEFAULT 0,
    verified INTEGER NOT NULL DEFAULT 0,
    verified_at INTEGER
);
"""

INDEXES = """
CREATE INDEX IF NOT EXISTS idx_otp_phone ON otp_codes(phone, created_at DESC);
CREATE INDEX IF NOT EXISTS idx_sessions_code ON sessions(code);
CREATE INDEX IF NOT EXISTS idx_sessions_phone ON sessions(phone);
CREATE INDEX IF NOT EXISTS idx_sessions_gw   ON sessions(gw_id);
CREATE INDEX IF NOT EXISTS idx_sessions_mac  ON sessions(mac);
"""

# ----------------------------- helpers -------------------------------------
def db():
    if "db" not in g:
        g.db = sqlite3.connect(DB, timeout=10)
        g.db.row_factory = sqlite3.Row
    return g.db

@app.teardown_appcontext
def close_db(_):
    c = g.pop("db", None)
    if c:
        c.close()

def migrate(c):
    vcols = [r[1] for r in c.execute("PRAGMA table_info(vouchers)")]
    if "note" not in vcols:
        c.execute("ALTER TABLE vouchers ADD COLUMN note TEXT")

    ucols = [r[1] for r in c.execute("PRAGMA table_info(users)")]
    if "expires_at" not in ucols:
        c.execute("ALTER TABLE users ADD COLUMN expires_at INTEGER")

    scols = [r[1] for r in c.execute("PRAGMA table_info(sessions)")]
    needed = {"phone", "auth_method", "otp_verified", "otp_code_id", "ip",
              "is_online", "online_time", "kicked", "kicked_at", "expires_at",
              "quota_mb", "first_login"}
    if not needed.issubset(set(scols)):
        c.executescript("""
            CREATE TABLE sessions_new (
                token TEXT PRIMARY KEY,
                code TEXT REFERENCES vouchers(code),
                phone TEXT,
                auth_method TEXT NOT NULL DEFAULT 'voucher',
                otp_verified INTEGER NOT NULL DEFAULT 0,
                otp_code_id INTEGER,
                mac TEXT,
                gw_id TEXT,
                ip TEXT,
                consumed INTEGER NOT NULL DEFAULT 0,
                incoming INTEGER NOT NULL DEFAULT 0,
                outgoing INTEGER NOT NULL DEFAULT 0,
                created_at INTEGER NOT NULL,
                last_seen INTEGER,
                is_online INTEGER DEFAULT 0,
                online_time INTEGER,
                kicked INTEGER NOT NULL DEFAULT 0,
                kicked_at INTEGER,
                expires_at INTEGER,
                quota_mb INTEGER,
                first_login INTEGER
            );
        """)
        keep = [x for x in scols if x in (
            "token", "code", "phone", "auth_method", "mac", "gw_id", "ip",
            "consumed", "incoming", "outgoing", "created_at", "last_seen",
            "is_online", "online_time", "kicked", "kicked_at", "expires_at",
            "quota_mb", "first_login")]
        if keep:
            c.execute(f"INSERT INTO sessions_new({','.join(keep)}) "
                      f"SELECT {','.join(keep)} FROM sessions")
        c.execute("DROP TABLE sessions")
        c.execute("ALTER TABLE sessions_new RENAME TO sessions")

    acols = [r[1] for r in c.execute("PRAGMA table_info(access_points)")]
    for col, typ in (("device_id", "TEXT"), ("ssid", "TEXT"), ("online_clients", "INTEGER"),
                     ("sys_uptime", "INTEGER"), ("wifidog_uptime", "INTEGER"),
                     ("cpu_usage", "TEXT"), ("last_meta", "TEXT")):
        if col not in acols:
            c.execute(f"ALTER TABLE access_points ADD COLUMN {col} {typ}")

def add_usage_columns(c):
    cols = [r[1] for r in c.execute("PRAGMA table_info(sessions)")]
    for col in ("prev_incoming", "prev_outgoing"):
        if col not in cols:
            c.execute(f"ALTER TABLE sessions ADD COLUMN {col} INTEGER NOT NULL DEFAULT 0")

def add_billing_columns(c):
    cols = [r[1] for r in c.execute("PRAGMA table_info(sessions)")]
    for col, typ in (("billing_checked_at", "INTEGER"), ("quota_base", "INTEGER NOT NULL DEFAULT 0")):
        if col not in cols:
            c.execute(f"ALTER TABLE sessions ADD COLUMN {col} {typ}")
    # Retire accounts that an earlier version created from billing replies.
    if "billing" in [r[1] for r in c.execute("PRAGMA table_info(users)")]:
        c.execute("""UPDATE users SET billing=0, expires_at=COALESCE(
                       (SELECT MAX(expires_at) FROM sessions s
                        WHERE s.phone=users.phone AND s.auth_method='voucher'), 1)
                     WHERE billing=1""")
    # Earlier settings kept parameters apart from the URL: join them.
    for p in ("sms", "billing"):
        old = c.execute("SELECT value FROM settings WHERE key=?", (p + "_params",)).fetchone()
        url = c.execute("SELECT value FROM settings WHERE key=?", (p + "_url",)).fetchone()
        if old and url and url[0] and old[0]:
            query = "&".join(x.strip() for x in old[0].splitlines() if "=" in x)
            c.execute("UPDATE settings SET value=? WHERE key=?",
                      (url[0] + ("&" if "?" in url[0] else "?") + query, p + "_url"))
        c.execute("DELETE FROM settings WHERE key=?", (p + "_params",))

def add_online_column(c):
    if "prev_online" not in [r[1] for r in c.execute("PRAGMA table_info(sessions)")]:
        c.execute("ALTER TABLE sessions ADD COLUMN prev_online INTEGER NOT NULL DEFAULT 0")

def add_approval_column(c):
    cols = [r[1] for r in c.execute("PRAGMA table_info(access_points)")]
    if "approved" not in cols:
        c.execute("ALTER TABLE access_points ADD COLUMN approved INTEGER NOT NULL DEFAULT 0")
        c.execute("UPDATE access_points SET approved=1")  # routers already in use

def init_db():
    c = sqlite3.connect(DB)
    c.execute("PRAGMA journal_mode=WAL")
    c.executescript(SCHEMA)
    migrate(c)
    add_usage_columns(c)
    add_approval_column(c)
    add_online_column(c)
    add_billing_columns(c)
    c.executescript(INDEXES)
    # Cookie signing key: created once and kept, so logins survive a restart.
    c.execute("INSERT OR IGNORE INTO settings(key,value) VALUES('secret_key',?)",
              (secrets.token_hex(32),))
    app.secret_key = c.execute("SELECT value FROM settings WHERE key='secret_key'").fetchone()[0]
    c.commit()
    c.close()

def now_ts():
    return int(time.time())

def txt(body):
    return Response(body, mimetype="text/plain")

def mask_phone(p):
    if not p or len(p) <= 4:
        return p or ""
    return p[:2] + "*" * (len(p) - 4) + p[-2:]

def normalize_phone(p):
    if not p:
        return ""
    p = re.sub(r"[\s\-()]", "", str(p).strip())
    if p.startswith("00"):
        p = "+" + p[2:]
    return p

def valid_phone(p):
    return bool(re.match(r"^\+?[0-9]{8,15}$", p or ""))

def new_otp():
    return "".join(str(secrets.randbelow(10)) for _ in range(6))

def new_code(length=8):
    return "".join(secrets.choice(ALPHABET) for _ in range(length))

def normalize_mac(m):
    if not m:
        return ""
    return re.sub(r"[^0-9a-f]", "", str(m).lower())

# ----------------------------- external APIs -------------------------------
OTP_MAX_PER_HOUR = int(os.environ.get("OTP_MAX_PER_HOUR", "5"))
BILLING_RECHECK_SEC = int(os.environ.get("BILLING_RECHECK_SEC", "300"))
SETTING_DEFAULTS = {
    "sms_enabled": "0", "sms_url": "", "sms_method": "GET", "sms_headers": "",
    "sms_message": "Your WiFi OTP is {otp}", "sms_success": "",
    "billing_enabled": "0", "billing_url": "", "billing_method": "GET", "billing_headers": "",
}

def settings():
    values = dict(SETTING_DEFAULTS)
    values.update({r["key"]: r["value"] for r in db().execute("SELECT key, value FROM settings")})
    return values

def phone_values(phone):
    """{phone} as typed, {phone880} = 8801XXXXXXXXX, {phone01} = 01XXXXXXXXX."""
    digits = phone.lstrip("+")
    if digits.startswith("880"):
        digits = digits[2:]
    local = digits if digits.startswith("0") else phone
    intl = "88" + digits if digits.startswith("01") else phone.lstrip("+")
    return {"{phone}": phone, "{phone01}": local, "{phone880}": intl}

def _fill(text, values):
    for k, v in values.items():
        text = text.replace(k, v)
    return text

def call_api(cfg, prefix, values):
    """Call the configured URL and return (HTTP ok, response text).

    Parameters are written in the URL; for POST they are sent as the body.
    """
    base, _, query = cfg[prefix + "_url"].strip().partition("?")
    for key, value in values.items():
        base = base.replace(key, quote(value, safe=""))
    params = {k: _fill(v, values) for k, v in parse_qsl(query, keep_blank_values=True)}
    if prefix == "billing" and "{phone" not in cfg["billing_url"]:
        params["phone"] = values["{phone}"]
    headers = {"User-Agent": "WiFiPortal/1.0"}
    for line in cfg[prefix + "_headers"].splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            headers[k.strip()] = v.strip()
    url, data, method = base, None, cfg[prefix + "_method"]
    if method == "GET":
        if params:
            url += ("&" if "?" in url else "?") + urlencode(params)
    elif method == "POST_JSON":
        data = json.dumps(params).encode("utf-8")
        headers["Content-Type"] = "application/json"
    else:
        data = urlencode(params).encode("utf-8")
        headers["Content-Type"] = "application/x-www-form-urlencoded"
    if not url.lower().startswith(("http://", "https://")):
        return False, "API URL must start with http:// or https://"
    try:
        with urlopen(Request(url, data=data, headers=headers), timeout=8) as r:
            return True, r.read(4096).decode("utf-8", errors="replace")
    except Exception as e:
        return False, f"{type(e).__name__}: {getattr(e, 'code', '')}".strip()

def send_sms(phone, code, cfg):
    values = phone_values(phone)
    values["{message}"] = cfg["sms_message"].replace("{otp}", code)
    values["{otp}"] = code
    ok, text = call_api(cfg, "sms", values)
    if ok and cfg["sms_success"] and cfg["sms_success"] not in text:
        ok = False
    return ok, text

def parse_expiry(value):
    """Unix time, ISO 8601, or 'YYYY-MM-DD[ HH:MM:SS]'. Blank means no expiry."""
    if value in (None, ""):
        return None
    text = str(value).strip()
    if text.isdigit() and len(text) >= 10:
        return int(text[:10])            # seconds, or milliseconds cut to seconds
    if len(text) == 10:
        text += " 23:59:59"              # a date alone lasts to the end of that day
    return int(datetime.fromisoformat(text.replace("Z", "+00:00")).timestamp())

def parse_billing(text):
    """Reply: {"active":1,"expires_at":"...","quota_mb":500} or {"active":0}. None = unusable."""
    try:
        data = json.loads(text.strip())
        if not isinstance(data, dict):
            data = {"active": data}
        active = {"1": 1, "true": 1, "0": 0, "false": 0}[str(data["active"]).lower()]
        quota = data.get("quota_mb")
        quota = None if quota in (None, "") else int(float(quota))
        expires = parse_expiry(data.get("expires_at")) if active else None
        if active and expires is None:
            return None  # an active subscriber must have an expiry date
        if (expires and expires <= now_ts()) or (quota is not None and quota <= 0):
            active = 0
        return {"active": active, "expires_at": expires, "quota_mb": quota}
    except (ValueError, KeyError, TypeError, OverflowError):
        return None

def billing_check(phone, cfg):
    ok, text = call_api(cfg, "billing", phone_values(phone))
    result = parse_billing(text) if ok else None
    write_trace({"direction": "SERVER->BILLING", "phone_masked": mask_phone(phone),
                 "result": result})
    return result

def billing_usage(phone, expires_at):
    """Bytes used by this subscriber in the period that ends at expires_at."""
    return db().execute(
        """SELECT COALESCE(SUM(incoming+outgoing+prev_incoming+prev_outgoing-quota_base),0)
           FROM sessions WHERE phone=? AND auth_method='billing' AND expires_at IS ?""",
        (phone, expires_at)).fetchone()[0]

def billing_allows(phone, found):
    if not found or not found["active"]:
        return False
    quota = found["quota_mb"]
    return quota is None or billing_usage(phone, found["expires_at"]) < quota * 1048576

def recheck_billing(phone):
    """Background check so renewals and suspensions reach live sessions."""
    with app.app_context():
        found = billing_check(phone, settings())
        if found is None:
            return  # billing unreachable: leave the session as it is
        where = "phone=? AND auth_method='billing' AND kicked=0"
        if not found["active"]:
            db().execute(f"UPDATE sessions SET kicked=1, kicked_at=? WHERE {where}",
                         (now_ts(), phone))
        else:
            # A new expiry date starts a new period: earlier bytes do not count.
            db().execute(
                f"""UPDATE sessions SET
                      quota_base=CASE WHEN expires_at IS ? THEN quota_base
                        ELSE incoming+outgoing+prev_incoming+prev_outgoing END,
                      expires_at=?, quota_mb=?
                    WHERE {where} AND (expires_at IS NULL OR expires_at > ?)""",
                (found["expires_at"], found["expires_at"], found["quota_mb"], phone, now_ts()))
        db().commit()

def recheck_if_due(row):
    ts = now_ts()
    if (not row or row["auth_method"] != "billing" or row["kicked"]
            or ts - (row["billing_checked_at"] or 0) < BILLING_RECHECK_SEC
            or settings()["billing_enabled"] != "1"):
        return
    db().execute("UPDATE sessions SET billing_checked_at=? WHERE token=?", (ts, row["token"]))
    db().commit()
    threading.Thread(target=recheck_billing, args=(row["phone"],), daemon=True).start()

def send_otp(phone, code, purpose):
    """Send by the SMS API when enabled, else print to the server console."""
    cfg = settings()
    if cfg["sms_enabled"] != "1":
        print_otp(phone, code, purpose)
        return True
    recent = db().execute("SELECT COUNT(*) FROM otp_codes WHERE phone=? AND created_at>?",
                          (phone, now_ts() - 3600)).fetchone()[0]
    if recent > OTP_MAX_PER_HOUR:
        return False
    ok, _text = send_sms(phone, code, cfg)
    write_trace({"direction": "SERVER->USER_SMS", "phone_masked": mask_phone(phone),
                 "purpose": purpose, "sent": ok})
    return ok

@app.context_processor
def inject_sms_state():
    return {"sms_on": settings()["sms_enabled"] == "1"}

SMS_ERROR = "Could not send the OTP. Please try again later."

def print_otp(phone, code, purpose):
    ts = time.strftime("%Y-%m-%d %H:%M:%S")
    print("\n" + "=" * 78, flush=True)
    print(f"[{ts}]  OTP SENT", flush=True)
    print(f"  phone   : {phone}", flush=True)
    print(f"  code    : {code}", flush=True)
    print(f"  purpose : {purpose}", flush=True)
    print(f"  expires : {OTP_TTL}s", flush=True)
    print("=" * 78 + "\n", flush=True)
    write_trace({
        "direction": "SERVER->USER_SMS",
        "phone_masked": mask_phone(phone),
        "purpose": purpose,
        "expires_in_s": OTP_TTL,
    })

# ----------------------------- state checks --------------------------------
def sync_expirations(conn, ts=None):
    ts = ts or now_ts()
    conn.execute(
        """UPDATE vouchers SET status='expired'
           WHERE status='active' AND first_used_at IS NOT NULL
             AND (first_used_at + minutes * 60) <= ?""",
        (ts,),
    )
    newly_expired = conn.execute(
        """SELECT s.token, s.gw_id, s.ip, s.mac
           FROM sessions s
           LEFT JOIN users u ON s.phone=u.phone AND s.auth_method!='billing'
           WHERE s.is_online != 0 AND (
               (s.expires_at IS NOT NULL AND s.expires_at <= ?)
               OR (u.expires_at IS NOT NULL AND u.expires_at <= ?)
           )""",
        (ts, ts),
    ).fetchall()
    if newly_expired:
        tokens = [r["token"] for r in newly_expired]
        placeholders = ",".join("?" for _ in tokens)
        conn.execute(
            f"UPDATE sessions SET is_online=0 WHERE token IN ({placeholders})",
            tokens,
        )
        threading.Thread(
            target=push_kickoffs_for_sessions,
            args=([dict(r) for r in newly_expired],),
            daemon=True,
        ).start()

def voucher_state(v):
    if not v:
        return False, "Invalid voucher"
    if v["status"] == "revoked":
        return False, "Voucher revoked"
    if v["status"] == "expired":
        return False, "Voucher expired"
    if v["first_used_at"] and now_ts() >= v["first_used_at"] + v["minutes"] * 60:
        return False, "Voucher expired"
    return True, ""

def read_session_usage_for_quota(s):
    if s["auth_method"] == "billing":
        return billing_usage(s["phone"], s["expires_at"])
    if s["auth_method"] == "voucher" and s["code"]:
        return db().execute(
            "SELECT COALESCE(SUM(incoming+outgoing+prev_incoming+prev_outgoing),0) FROM sessions WHERE code=?",
            (s["code"],),
        ).fetchone()[0]
    return db().execute(
        "SELECT COALESCE(SUM(incoming+outgoing+prev_incoming+prev_outgoing),0) FROM sessions WHERE token=?",
        (s["token"],),
    ).fetchone()[0]

def session_quota_exceeded(conn, s, extra_inc=0, extra_out=0):
    quota_mb = s["quota_mb"]
    if quota_mb is None and s["auth_method"] == "voucher" and s["code"]:
        v = conn.execute("SELECT quota_mb FROM vouchers WHERE code=?", (s["code"],)).fetchone()
        quota_mb = v["quota_mb"] if v else None
    elif quota_mb is None and s["auth_method"] == "otp" and s["phone"]:
        u = conn.execute("SELECT session_quota_mb FROM users WHERE phone=?", (s["phone"],)).fetchone()
        quota_mb = u["session_quota_mb"] if u else None
    if not quota_mb:
        return False
    used = read_session_usage_for_quota(s) + max(0, int(extra_inc)) + max(0, int(extra_out))
    return used >= int(quota_mb) * 1048576

def otp_is_verified_for_session(s):
    if not s["otp_verified"] or not s["otp_code_id"] or not s["phone"]:
        return False
    otp_row = db().execute(
        "SELECT id, phone, verified, verified_at FROM otp_codes WHERE id=?",
        (s["otp_code_id"],),
    ).fetchone()
    if not otp_row or otp_row["verified"] != 1 or not otp_row["verified_at"]:
        return False
    return otp_row["phone"] == s["phone"]

def evaluate_client_auth(conn, row):
    ts = now_ts()
    if not row:
        return False, "session_not_found"
    if not otp_is_verified_for_session(row):
        return False, "otp_not_verified"
    if row["kicked"]:
        return False, "kicked"
    if row["expires_at"] and ts >= row["expires_at"]:
        return False, "expired"

    # A users row (if any) can block anyone. Its expiry does not apply to billing
    # sessions, whose expiry comes from the billing system.
    u = conn.execute("SELECT status, expires_at FROM users WHERE phone=?",
                     (row["phone"],)).fetchone()
    if u and u["status"] != "active":
        return False, f"user:{u['status']}"
    if row["auth_method"] != "billing":
        if not u:
            return False, "user_not_found"
        if u["expires_at"] and ts >= u["expires_at"]:
            return False, "user:expired"

    if row["auth_method"] == "voucher":
        v = conn.execute("SELECT * FROM vouchers WHERE code=?", (row["code"],)).fetchone()
        ok, reason = voucher_state(v)
        if not ok:
            return False, f"voucher:{reason}"

    if session_quota_exceeded(conn, row):
        return False, "quota_exceeded"
    return True, "ok"

def create_verified_session(code, phone, auth_method, otp_code_id, mac, gw_id, ip,
                            minutes, quota_mb, first_login=None):
    if not otp_code_id or not phone:
        raise ValueError("OTP verification and phone are required to create a session")
    otp_row = db().execute(
        "SELECT id, phone, verified FROM otp_codes WHERE id=?",
        (otp_code_id,),
    ).fetchone()
    if not otp_row or otp_row["verified"] != 1 or otp_row["phone"] != phone:
        raise ValueError("OTP code is not verified for this phone")

    now = now_ts()
    token = secrets.token_urlsafe(24)
    expires_at = now + int(minutes) * 60
    db().execute("""INSERT INTO sessions
        (token,code,phone,auth_method,otp_verified,otp_code_id,mac,gw_id,ip,
         created_at,expires_at,quota_mb,first_login)
        VALUES(?,?,?,?,1,?,?,?,?,?,?,?,?)""",
        (token, code, phone, auth_method, otp_code_id, mac, gw_id, ip,
         now, expires_at, quota_mb, first_login))
    return token

def _decision_entry(row, ts, ok, reason, **extra):
    exp = row["expires_at"] if row else None
    entry = {
        "allow": ok,
        "reason": reason,
        "now": ts,
        "expires_at": exp,
        "sec_left": (exp - ts) if exp is not None else None,
    }
    entry.update(extra)
    return entry

# ----------------------------- customer status page ------------------------
SESSION_COOKIE = "portal_session"

STATUS_HTML = """
<!doctype html>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="refresh" content="60">
<title>My WiFi status</title>
<style>
:root{color-scheme:light dark;--bg:#f3f5f9;--card:#fff;--text:#172033;--mute:#667085;--line:#e4e7ec;--brand:#4f46e5;--brand2:#0ea5a4;--ok:#079455;--bad:#d92d20;--field:#f9fafb}
@media (prefers-color-scheme:dark){:root{--bg:#0d1117;--card:#161b26;--text:#e6e9f0;--mute:#98a2b3;--line:#293042;--field:#0f1420}}
*{box-sizing:border-box}
body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:20px;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--text);background:linear-gradient(160deg,rgba(79,70,229,.18),rgba(14,165,164,.14)),var(--bg)}
.card{width:100%;max-width:400px;background:var(--card);border:1px solid var(--line);border-radius:20px;padding:28px 24px;box-shadow:0 18px 45px rgba(16,24,40,.12)}
.logo{width:60px;height:60px;margin:0 auto 14px;border-radius:18px;display:flex;align-items:center;justify-content:center;background:linear-gradient(135deg,var(--brand),var(--brand2))}
.logo svg{width:32px;height:32px;fill:none;stroke:#fff;stroke-width:2.2;stroke-linecap:round}
h3{margin:0 0 6px;font-size:22px;text-align:center}
p{color:var(--mute);text-align:center}
h3::after{content:"";display:inline-block;width:10px;height:10px;margin-left:8px;border-radius:50%;background:var(--ok);box-shadow:0 0 0 5px rgba(7,148,85,.18)}
h4{margin:20px 0 6px;font-size:12px;text-transform:uppercase;letter-spacing:.08em;color:var(--mute)}
table{width:100%;border-collapse:collapse;font-size:14px;background:var(--field);border-radius:12px}
td{padding:10px 12px;border-bottom:1px solid var(--line)}tr:last-child td{border:0}
td:first-child{color:var(--mute)}td+td{text-align:right;font-weight:600;word-break:break-all}
small{display:block;margin-top:14px;text-align:center;color:var(--mute)}
</style>
<div class="card">
  <div class="logo"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2.5 9a14 14 0 0 1 19 0M6 12.8a9 9 0 0 1 12 0M9.5 16.4a4 4 0 0 1 5 0M12 20h.01"/></svg></div>
  <h3>Connected</h3>
  {% for title, rows in sections %}
  <h4>{{ title }}</h4>
  <table>{% for k, v in rows %}<tr><td>{{ k }}</td><td>{{ v }}</td></tr>{% endfor %}</table>
  {% endfor %}
  <small>Usage updates about once a minute.</small>
</div>
"""

def fmt_bytes(n):
    n = float(n or 0)
    for unit in ("B", "KB", "MB"):
        if n < 1024:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.2f} GB"

def fmt_duration(sec):
    sec = max(0, int(sec))
    h, m = sec // 3600, sec % 3600 // 60
    if h >= 24:
        return f"{h // 24}d {h % 24}h {m}m"
    return f"{h}h {m}m" if h else f"{m}m {sec % 60}s"

def current_session():
    """Find the visitor's live session by cookie, else by the router-supplied MAC.

    The client IP is not used: behind NAT many customers share one address.
    """
    mac = normalize_mac(request.args.get("mac"))
    token = request.cookies.get(SESSION_COOKIE)
    if token:
        s = db().execute("SELECT * FROM sessions WHERE token=?", (token,)).fetchone()
        if s and (not mac or normalize_mac(s["mac"]) == mac) and evaluate_client_auth(db(), s)[0]:
            return s
    return find_active_session_for_mac(mac) if mac else None

def remember(response, token):
    response.set_cookie(SESSION_COOKIE, token, max_age=30 * 86400,
                        httponly=True, samesite="Lax")
    return response

def status_page(s):
    ts = now_ts()
    u = db().execute("SELECT expires_at FROM users WHERE phone=?", (s["phone"],)).fetchone()
    user_end = u["expires_at"] if u and s["auth_method"] != "billing" else None
    ends = [t for t in (s["expires_at"], user_end) if t]
    down = s["incoming"] + s["prev_incoming"]
    up = s["outgoing"] + s["prev_outgoing"]
    total = db().execute(
        """SELECT COALESCE(SUM(incoming+prev_incoming),0) AS d,
                  COALESCE(SUM(outgoing+prev_outgoing),0) AS u,
                  COUNT(*) AS n
           FROM sessions WHERE phone=?""", (s["phone"],)).fetchone()

    quota_mb = s["quota_mb"]
    if quota_mb is None and s["auth_method"] == "voucher":
        v = db().execute("SELECT quota_mb FROM vouchers WHERE code=?", (s["code"],)).fetchone()
        quota_mb = v["quota_mb"] if v else None
    data_left = "Unlimited"
    if quota_mb:
        data_left = fmt_bytes(max(0, quota_mb * 1048576 - read_session_usage_for_quota(s)))

    sections = [
        ("This session", [
            ("Time left", fmt_duration(min(ends) - ts) if ends else "No limit"),
            ("Connected for", fmt_duration(ts - s["created_at"])),
            ("Expires at", fmt_ts(min(ends)) if ends else "-"),
            ("Downloaded", fmt_bytes(down)),
            ("Uploaded", fmt_bytes(up)),
            ("Used", fmt_bytes(down + up)),
            ("Data left", data_left),
        ]),
        ("All sessions", [
            ("Sessions", total["n"]),
            ("Downloaded", fmt_bytes(total["d"])),
            ("Uploaded", fmt_bytes(total["u"])),
            ("Total used", fmt_bytes(total["d"] + total["u"])),
        ]),
        ("Device", [
            ("Phone", mask_phone(s["phone"])),
            ("IP address", s["ip"] or "-"),
            ("MAC address", s["mac"] or "-"),
        ]),
    ]
    resp = Response(render_template_string(STATUS_HTML, sections=sections), mimetype="text/html")
    resp.headers["Cache-Control"] = "no-store"
    return remember(resp, s["token"])

def status_or_login():
    s = current_session()
    return status_page(s) if s else redirect("/v1/login.html")

def from_router(gw):
    """True when the router redirected an unauthorised client to us."""
    return bool(gw.get("gw_address") and gw.get("gw_port"))

@app.get("/v1/status")
def status():
    return status_or_login()

# ----------------------------- MAC session persistence ---------------------
def find_active_session_for_mac(mac, gw_id=None):
    mac_norm = normalize_mac(mac)
    if not mac_norm:
        return None
    ts = now_ts()
    rows = db().execute(
        """SELECT * FROM sessions
           WHERE REPLACE(REPLACE(REPLACE(LOWER(COALESCE(mac,'')),':',''),'-',''),'.','') = ?
             AND otp_verified = 1
             AND kicked = 0
             AND (expires_at IS NULL OR expires_at > ?)
           ORDER BY COALESCE(last_seen, created_at) DESC
           LIMIT 5""",
        (mac_norm, ts),
    ).fetchall()
    for s in rows:
        ok, _reason = evaluate_client_auth(db(), s)
        if ok:
            return s
    return None

def _mac_autologin_redirect(gw):
    if not from_router(gw):
        s = current_session()
        return status_page(s) if s else None
    existing = find_active_session_for_mac(gw.get("mac"), gw_id=gw.get("gw_id"))
    if not existing:
        return None
    token = existing["token"]
    ts = now_ts()
    # Roaming to another router: bank the old router's counters first.
    if gw.get("gw_id") and existing["gw_id"] and gw["gw_id"] != existing["gw_id"]:
        db().execute(
            """UPDATE sessions SET prev_incoming=prev_incoming+incoming,
                 prev_outgoing=prev_outgoing+outgoing, incoming=0, outgoing=0,
                 prev_online=prev_online+COALESCE(online_time,0), online_time=0
               WHERE token=?""", (token,))
    db().execute(
        """UPDATE sessions
           SET consumed=0, is_online=1, last_seen=?,
               gw_id=COALESCE(?, gw_id),
               ip=COALESCE(?, ip),
               mac=COALESCE(?, mac)
           WHERE token=?""",
        (ts, gw.get("gw_id") or None, gw.get("ip") or None,
         gw.get("mac") or None, token),
    )
    db().commit()
    write_trace({
        "direction": "PORTAL->AP_MAC_AUTOLOGIN",
        "gw_id": gw.get("gw_id"),
        "mac": gw.get("mac"),
        "token": token[:10],
    })
    target = f"http://{gw['gw_address']}:{gw['gw_port']}/v1/auth?token={token}"
    # Wait 2s so the phone's connection to the new router is ready.
    page = render_template_string(
        BASE_CSS + '<meta http-equiv="refresh" content="2;url={{ t }}">'
        '<div class="card"><h3>Reconnecting…</h3><p>Please wait a moment.</p></div>',
        t=target)
    resp = Response(page, mimetype="text/html")
    resp.headers["Cache-Control"] = "no-store"
    return remember(resp, token)

# ----------------------------- request / trace logging ---------------------
@app.before_request
def log_everything():
    g.trace_id = uuid.uuid4().hex[:12]
    g.trace_start = time.monotonic()
    g.trace_decisions = []
    raw_bytes = request.get_data(cache=True)
    req_body = raw_bytes.decode("utf-8", errors="replace") if raw_bytes else ""
    g.trace_req_body = _truncate(req_body) if req_body else ""
    print(f"[{time.strftime('%H:%M:%S')}] {request.method} "
          f"{request.full_path} from {request.remote_addr}", flush=True)

    if request.path.startswith(TRACE_PATHS):
        write_trace_line("REQ", {
            "id": g.trace_id,
            "src": request.remote_addr,
            "method": request.method,
            "path": request.path,
            "query": _parsed_query_dict(),
            "form": _parsed_form_dict(),
            "headers": _filtered_headers(request.headers),
            "body": g.trace_req_body,
        })

def from_hotspot(addr):
    """True if an approved router pinged from this address recently."""
    return db().execute(
        "SELECT 1 FROM access_points WHERE approved=1 AND ip=? AND last_ping>?",
        (addr, now_ts() - ONLINE_WINDOW),
    ).fetchone() is not None

@app.before_request
def hotspot_only():
    """Customer URLs are closed to visitors who are not behind an approved router."""
    if not (request.path.startswith("/v1/") or request.path == WS_PATH):
        return None
    if request.path == "/v1/ping" and request.args.get("gw_id"):
        return None  # the router's ping is how its address is learned
    if not from_hotspot(request.remote_addr):
        return Response("Please connect to the WiFi hotspot to use this page.",
                        403, mimetype="text/plain")

@app.after_request
def log_response_trace(response):
    if response.status_code == 101:
        return response
    if request.path.startswith(TRACE_PATHS):
        resp_body = ""
        if not response.direct_passthrough:
            raw = response.get_data()
            resp_body = _truncate(raw.decode("utf-8", errors="replace")) if raw else ""
        elapsed_ms = int(round((time.monotonic() - getattr(g, "trace_start", time.monotonic())) * 1000))
        payload = {
            "id": getattr(g, "trace_id", None),
            "path": request.path,
            "status": response.status_code,
            "ms": elapsed_ms,
            "location": response.headers.get("Location"),
            "body": resp_body,
        }
        decisions = getattr(g, "trace_decisions", None)
        if decisions:
            payload["decisions"] = decisions
        write_trace_line("RESP", payload)
    return response

# ----------------------------- websocket endpoint --------------------------
class _WebSocketClosed(Response):
    """Stops Werkzeug writing a second HTTP response onto a finished WebSocket."""
    def __call__(self, environ, start_response):
        raise ConnectionError("websocket closed")

# websocket=True is required: Werkzeug only routes upgrade requests to such rules.
@app.route(WS_PATH, websocket=True)
def ws_gateway():
    if request.headers.get("Upgrade", "").lower() != "websocket":
        return Response("Expected WebSocket", 426)
    key = request.headers.get("Sec-WebSocket-Key", "")
    if not key:
        return Response("Missing Sec-WebSocket-Key", 400)

    conn_id = uuid.uuid4().hex[:12]
    accept = _ws_accept_key(key)
    sock = request.environ.get("werkzeug.socket")
    if sock is None:
        write_trace({
            "direction": "AP->SERVER_WS_ERR",
            "reason": "socket_unavailable",
            "src": request.remote_addr,
        })
        return Response("Socket unavailable", 500)

    handshake = (
        "HTTP/1.1 101 Switching Protocols\r\n"
        "Upgrade: websocket\r\n"
        "Connection: Upgrade\r\n"
        f"Sec-WebSocket-Accept: {accept}\r\n\r\n"
    ).encode("ascii")
    sock.sendall(handshake)

    entry = {"sock": sock, "gw_ids": set(), "device_id": "", "send_lock": threading.Lock()}
    with _WS_LOCK:
        _WS_CLIENTS[conn_id] = entry

    write_trace({"direction": "AP->SERVER_WS_OPEN", "conn_id": conn_id, "src": request.remote_addr})

    try:
        while True:
            opcode, data = _ws_recv_frame(sock)
            if opcode is None or opcode == 0x8:
                break
            if opcode == 0x9:  # ping -> pong with the same payload
                with entry["send_lock"]:
                    sock.sendall(_ws_frame(0xA, data))
                continue
            if opcode != 0x1:
                continue
            try:
                payload = json.loads(data.decode("utf-8", errors="replace"))
            except ValueError:
                continue

            msg_type = payload.get("type")
            dev_id = payload.get("device_id") or ""
            gws = payload.get("gateway") or []
            if dev_id:
                entry["device_id"] = dev_id
            gw_ack = []
            for gobj in gws:
                gid = gobj.get("gw_id")
                if gid:
                    entry["gw_ids"].add(gid)
                    gw_ack.append({"gw_id": gid, "auth_mode": int(gobj.get("auth_mode") or 1)})
                    c = sqlite3.connect(DB, timeout=10)
                    c.execute(
                        """INSERT INTO access_points(gw_id, device_id, last_ping, ip)
                           VALUES(?,?,?,?)
                           ON CONFLICT(gw_id) DO UPDATE SET
                             device_id=COALESCE(excluded.device_id, access_points.device_id),
                             last_ping=excluded.last_ping,
                             ip=excluded.ip""",
                        (gid, dev_id or None, now_ts(), request.remote_addr),
                    )
                    c.commit()
                    c.close()

            if msg_type in ("connect", "heartbeat"):
                _ws_send_text(entry, json.dumps({"type": msg_type, "gateway": gw_ack}))
    except OSError:
        pass  # router dropped the connection
    finally:
        with _WS_LOCK:
            _WS_CLIENTS.pop(conn_id, None)
        write_trace({"direction": "AP->SERVER_WS_CLOSE", "conn_id": conn_id})

    return _WebSocketClosed(status=101)

# ----------------------------- gateway endpoints ---------------------------
@app.get("/v1/ping")
def ping():
    gw_id = request.args.get("gw_id") or request.args.get("device_id")
    device_id = request.args.get("device_id")
    if not gw_id:  # a browser, not the router
        return status_or_login()
    if gw_id:
        meta = {k: v for k, v in request.args.items() if k != "gw_id"}
        db().execute("""INSERT INTO access_points
            (gw_id,device_id,last_ping,ip,ssid,online_clients,sys_uptime,
             wifidog_uptime,cpu_usage,last_meta)
            VALUES(?,?,?,?,?,?,?,?,?,?)
            ON CONFLICT(gw_id) DO UPDATE SET
              device_id=COALESCE(excluded.device_id, access_points.device_id),
              last_ping=excluded.last_ping, ip=excluded.ip,
              ssid=excluded.ssid, online_clients=excluded.online_clients,
              sys_uptime=excluded.sys_uptime,
              wifidog_uptime=excluded.wifidog_uptime,
              cpu_usage=excluded.cpu_usage, last_meta=excluded.last_meta""",
            (gw_id, device_id, now_ts(), request.remote_addr,
             request.args.get("ssid"),
             int(request.args.get("online_clients") or 0),
             int(request.args.get("sys_uptime") or 0),
             int(request.args.get("wifidog_uptime") or 0),
             request.args.get("cpu_usage"),
             json.dumps(meta)[:2000]))
        record_clients()
        db().commit()
    return txt("Pong")

@app.get("/v1/auth-successful")
def portal():
    s = current_session()
    if s:
        return status_page(s)
    return (BASE_CSS + "<div class='card'><h3>Connected!</h3>"
            "<p>You may now browse.</p></div>")

@app.get("/v1/auth-fail")
def message():
    s = current_session()
    if s:
        return status_page(s)
    return render_template_string(BASE_CSS + "<div class='card'><h3>Access denied</h3><p>{{ m }}</p></div>",
                                  m=request.args.get("message", ""))

@app.route("/v1/auth", methods=["GET", "POST"])
def auth():
    if request.method == "POST":
        return counters_v2()

    ts = now_ts()
    sync_expirations(db(), ts)
    stage = request.args.get("stage")
    if not stage:  # a browser, not the router
        return status_or_login()
    token = request.args.get("token", "")
    s = db().execute("SELECT * FROM sessions WHERE token=?", (token,)).fetchone()
    if not s:
        g.trace_decisions.append(_decision_entry(None, ts, False, "session_not_found", stage=stage, token=token[:10]))
        db().commit()
        return txt("Auth: 0\n")

    if stage == "login":
        if s["consumed"]:
            g.trace_decisions.append(_decision_entry(s, ts, False, "already_consumed", stage="login", token=token[:10]))
            db().commit()
            return txt("Auth: 0\n")
        ok, reason = evaluate_client_auth(db(), s)
        g.trace_decisions.append(_decision_entry(s, ts, ok, reason, stage="login", token=token[:10]))
        if not ok:
            db().execute("UPDATE sessions SET is_online=0 WHERE token=?", (token,))
            db().commit()
            return txt("Auth: 0\n")
        db().execute(
            "UPDATE sessions SET consumed=1, last_seen=?, is_online=1 WHERE token=?",
            (ts, token),
        )
        db().commit()
        return txt("Auth: 1\n")

    if stage == "counters":
        inc = int(request.args.get("incoming") or 0)
        out = int(request.args.get("outgoing") or 0)
        db().execute(
            """UPDATE sessions SET
                 prev_incoming=prev_incoming + CASE WHEN ? < incoming THEN incoming ELSE 0 END,
                 prev_outgoing=prev_outgoing + CASE WHEN ? < outgoing THEN outgoing ELSE 0 END,
                 incoming=?, outgoing=?, last_seen=? WHERE token=?""",
            (inc, out, inc, out, ts, token),
        )
        s = db().execute("SELECT * FROM sessions WHERE token=?", (token,)).fetchone()
        ok, reason = evaluate_client_auth(db(), s)
        g.trace_decisions.append(_decision_entry(s, ts, ok, reason, stage="counters", token=token[:10]))
        db().execute(
            "UPDATE sessions SET is_online=? WHERE token=?",
            (1 if ok else 0, token),
        )
        db().commit()
        if not ok:
            push_kickoffs_for_sessions([s])
        return txt("Auth: 1\n" if ok else "Auth: 0\n")

    g.trace_decisions.append(_decision_entry(s, ts, False, "unknown_stage", stage=stage, token=token[:10]))
    db().commit()
    return txt("Auth: 0\n")

def counters_v2():
    raw = request.get_data(cache=True, as_text=True)
    try:
        data = json.loads(raw or "{}")
    except ValueError:
        data = {}
    top_dev_id = data.get("device_id")
    # Older firmware sends {"gw_id", "clients"} and expects a flat reply.
    legacy = "gateway" not in data
    if legacy:
        gateways = [{"gw_id": data.get("gw_id"), "clients": data.get("clients", [])}]
    else:
        gateways = data.get("gateway") or []

    ts = now_ts()
    sync_expirations(db(), ts)
    result = []

    for gw in gateways:
        ops = []
        gw_id = gw.get("gw_id")
        if gw_id and top_dev_id:
            db().execute(
                """INSERT INTO access_points(gw_id, device_id, last_ping)
                   VALUES(?,?,?)
                   ON CONFLICT(gw_id) DO UPDATE SET device_id=excluded.device_id""",
                (gw_id, top_dev_id, ts),
            )
        for c in gw.get("clients", []):
            cid = c.get("id")
            token = c.get("token", "")
            inc = int(c.get("incoming") or c.get("incoming_bytes") or 0)
            out = int(c.get("outgoing") or c.get("outgoing_bytes") or 0)
            is_online = 1 if c.get("is_online") else 0
            online_time = int(c.get("online_time") or 0)
            ip = c.get("ip")
            mac = c.get("mac")

            row = db().execute("SELECT * FROM sessions WHERE token=?", (token,)).fetchone()
            # The customer has roamed: drop the stale entry on the old router
            # and ignore its counters.
            if row and gw_id and row["gw_id"] and row["gw_id"] != gw_id:
                g.trace_decisions.append(_decision_entry(
                    row, ts, False, "roamed", id=cid, token=token[:10], auth_code=AUTH_DENIED))
                ops.append({"id": cid, "auth_code": AUTH_DENIED})
                continue
            if row:
                db().execute(
                    """UPDATE sessions SET
                        prev_incoming=prev_incoming + CASE WHEN ? < incoming THEN incoming ELSE 0 END,
                        prev_outgoing=prev_outgoing + CASE WHEN ? < outgoing THEN outgoing ELSE 0 END,
                        prev_online=prev_online + CASE WHEN ? < online_time THEN online_time ELSE 0 END,
                        incoming=?, outgoing=?, last_seen=?, is_online=?,
                        online_time=?, ip=COALESCE(?,ip), mac=COALESCE(?,mac),
                        gw_id=COALESCE(?,gw_id),
                        first_login=COALESCE(first_login,?)
                       WHERE token=?""",
                    (inc, out, online_time, inc, out, ts, is_online, online_time, ip, mac, gw_id,
                     int(c.get("first_login") or 0) or None, token),
                )
                row = db().execute("SELECT * FROM sessions WHERE token=?", (token,)).fetchone()

            recheck_if_due(row)
            ok, reason = evaluate_client_auth(db(), row)
            if row and not ok:
                db().execute("UPDATE sessions SET is_online=0 WHERE token=?", (token,))
                # Also try the WebSocket kickoff (skipped if no WS connection).
                send_ws_kickoff(
                    row["gw_id"] or gw_id,
                    row["ip"] or ip,
                    row["mac"] or mac,
                    device_id=top_dev_id,
                )

            auth_code = AUTH_ALLOWED if ok else AUTH_DENIED
            g.trace_decisions.append(
                _decision_entry(row, ts, ok, reason, id=cid, token=token[:10], auth_code=auth_code)
            )
            ops.append({"id": cid, "auth_code": auth_code})
        result.append({"gw_id": gw_id, "auth_op": ops})

    db().commit()
    if legacy:
        body = {"gw_id": result[0]["gw_id"], "auth_op": result[0]["auth_op"]}
    else:
        body = {"result": result}
    return Response(json.dumps(body), mimetype="application/json")

# ----------------------------- OTP login flow ------------------------------
BASE_CSS = """
<!doctype html>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>WiFi Login</title>
<style>
:root{color-scheme:light dark;--bg:#f3f5f9;--card:#fff;--text:#172033;--mute:#667085;--line:#e4e7ec;--brand:#4f46e5;--brand2:#0ea5a4;--ok:#079455;--bad:#d92d20;--field:#f9fafb}
@media (prefers-color-scheme:dark){:root{--bg:#0d1117;--card:#161b26;--text:#e6e9f0;--mute:#98a2b3;--line:#293042;--field:#0f1420}}
*{box-sizing:border-box}
body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:20px;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--text);background:linear-gradient(160deg,rgba(79,70,229,.18),rgba(14,165,164,.14)),var(--bg)}
.card{width:100%;max-width:400px;background:var(--card);border:1px solid var(--line);border-radius:20px;padding:28px 24px;box-shadow:0 18px 45px rgba(16,24,40,.12)}
.logo{width:60px;height:60px;margin:0 auto 14px;border-radius:18px;display:flex;align-items:center;justify-content:center;background:linear-gradient(135deg,var(--brand),var(--brand2))}
.logo svg{width:32px;height:32px;fill:none;stroke:#fff;stroke-width:2.2;stroke-linecap:round}
h3{margin:0 0 6px;font-size:22px;text-align:center}
p{color:var(--mute);text-align:center}
input,button{width:100%;font:inherit;font-size:16px;border-radius:12px;padding:13px 14px;margin:6px 0}
input{border:1px solid var(--line);background:var(--field);color:var(--text)}
input:focus{outline:3px solid rgba(79,70,229,.25);border-color:var(--brand)}
input[readonly]{color:var(--mute)}
input[name=otp]{text-align:center;font-size:24px;letter-spacing:8px}
input[name=otp]::placeholder{font-size:15px;letter-spacing:0}
button{border:0;cursor:pointer;font-weight:600;color:#fff;background:linear-gradient(135deg,var(--brand),var(--brand2))}
button.alt{background:none;color:var(--brand2);border:1px solid var(--line)}
.hint{color:var(--mute);font-size:14px;text-align:center;margin:6px 0 14px}
.err{color:var(--bad);background:rgba(217,45,32,.1);border-radius:10px;padding:10px 12px;margin:10px 0;font-size:14px}
</style>
"""

LOGIN_HTML = BASE_CSS + """
<div class="card">
  <div class="logo"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2.5 9a14 14 0 0 1 19 0M6 12.8a9 9 0 0 1 12 0M9.5 16.4a4 4 0 0 1 5 0M12 20h.01"/></svg></div>
  <h3>WiFi Login</h3>
  {% if error %}<div class="err">{{ error }}</div>{% endif %}
  <div class="hint">Enter your phone number to receive an OTP.</div>
  <form method="post">
    <input type="hidden" name="action" value="check_phone">
    <input name="phone" placeholder="Phone number" autofocus
           inputmode="tel" value="{{ phone or '' }}">
    {% for k, v in gw.items() %}<input type="hidden" name="{{ k }}" value="{{ v }}">{% endfor %}
    <button>Send OTP</button>
  </form>
</div>
"""

VOUCHER_HTML = BASE_CSS + """
<div class="card">
  <div class="logo"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2.5 9a14 14 0 0 1 19 0M6 12.8a9 9 0 0 1 12 0M9.5 16.4a4 4 0 0 1 5 0M12 20h.01"/></svg></div>
  <h3>Voucher Required</h3>
  <div class="hint">Enter a voucher code for <b>{{ phone }}</b> to continue.
    An OTP will be sent for verification.</div>
  {% if error %}<div class="err">{{ error }}</div>{% endif %}
  <form method="post">
    <input type="hidden" name="action" value="check_voucher">
    <input name="code" placeholder="Voucher code" autofocus>
    <input name="phone" value="{{ phone }}" readonly>
    {% for k, v in gw.items() %}<input type="hidden" name="{{ k }}" value="{{ v }}">{% endfor %}
    <button>Send OTP</button>
  </form>
</div>
"""

OTP_HTML = BASE_CSS + """
<div class="card">
  <div class="logo"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2.5 9a14 14 0 0 1 19 0M6 12.8a9 9 0 0 1 12 0M9.5 16.4a4 4 0 0 1 5 0M12 20h.01"/></svg></div>
  <h3>Verify OTP</h3>
  <div class="hint">OTP sent to <b>{{ phone_masked }}</b>.
    {% if voucher %}Voucher: <code>{{ voucher }}</code>{% endif %}</div>
  {% if not sms_on %}
  <div class="hint" style="color:#07c"><b>Dev tip:</b> check your server log —
    the OTP is printed there in a bright banner.</div>
  {% endif %}
  {% if error %}<div class="err">{{ error }}</div>{% endif %}
  <form method="post">
    <input type="hidden" name="action" value="verify_otp">
    <input name="otp" placeholder="6-digit code" autofocus
           inputmode="numeric" maxlength="6" autocomplete="one-time-code">
    <input type="hidden" name="phone" value="{{ phone }}">
    {% for k, v in gw.items() %}<input type="hidden" name="{{ k }}" value="{{ v }}">{% endfor %}
    <button>Verify & Connect</button>
  </form>
  <form method="post">
    <input type="hidden" name="action" value="resend_otp">
    <input type="hidden" name="phone" value="{{ phone }}">
    {% for k, v in gw.items() %}<input type="hidden" name="{{ k }}" value="{{ v }}">{% endfor %}
    <button class="alt">Resend OTP</button>
  </form>
</div>
"""

def gw_from(source):
    if source == "form":
        return {k: request.form.get(k, "") for k in GW_KEYS}
    return {k: request.args.get(k, "") for k in GW_KEYS}

def gw_query(gw):
    return urlencode({k: v for k, v in gw.items() if v})

def page_url(path, gw, **params):
    """Build a redirect URL; urlencode keeps the '+' in phone numbers intact."""
    params.update({k: v for k, v in gw.items() if v})
    return f"{path}?{urlencode(params)}"

@app.route("/v1/login.html", methods=["GET", "POST"])
def login():
    gw = gw_from("form") if request.method == "POST" else gw_from("args")
    if request.method == "GET":
        auto = _mac_autologin_redirect(gw)
        if auto is not None:
            return auto
        return render_template_string(LOGIN_HTML, gw=gw, error=None, phone="")

    action = request.form.get("action", "")
    if action != "check_phone":
        return render_template_string(LOGIN_HTML, gw=gw, error="Bad request", phone="")

    phone_raw = request.form.get("phone", "")
    phone = normalize_phone(phone_raw)
    if not valid_phone(phone):
        return render_template_string(LOGIN_HTML, gw=gw,
                                      error="Enter a valid phone number.",
                                      phone=phone_raw)

    u = db().execute("SELECT * FROM users WHERE phone=?", (phone,)).fetchone()
    cfg = settings()
    if cfg["billing_enabled"] == "1" and not (u and u["status"] != "active"):
        if billing_allows(phone, billing_check(phone, cfg)):
            code = new_otp()
            db().execute("""INSERT INTO otp_codes
                (phone,code,purpose,created_at,expires_at) VALUES(?,?,'billing_login',?,?)""",
                (phone, code, now_ts(), now_ts() + OTP_TTL))
            db().commit()
            if not send_otp(phone, code, "billing_login"):
                return render_template_string(LOGIN_HTML, gw=gw, error=SMS_ERROR, phone=phone_raw)
            return redirect(page_url("/v1/otp.html", gw, phone=phone))
    if not u:
        return redirect(page_url("/v1/voucher.html", gw, phone=phone))

    if u["status"] != "active":
        return render_template_string(LOGIN_HTML, gw=gw,
                                      error="Account is blocked. Contact admin.",
                                      phone=phone_raw)
    if u["expires_at"] and now_ts() >= u["expires_at"]:
        return redirect(page_url("/v1/voucher.html", gw, phone=phone))

    code = new_otp()
    db().execute("""INSERT INTO otp_codes
        (phone,code,purpose,voucher_code,created_at,expires_at)
        VALUES(?,?,?,?,?,?)""",
        (phone, code, "user_login", None, now_ts(), now_ts() + OTP_TTL))
    db().commit()
    if not send_otp(phone, code, "user_login"):
        return render_template_string(LOGIN_HTML, gw=gw, error=SMS_ERROR, phone=phone_raw)
    return redirect(page_url("/v1/otp.html", gw, phone=phone))

@app.route("/v1/voucher.html", methods=["GET", "POST"])
def voucher_page():
    gw = gw_from("form") if request.method == "POST" else gw_from("args")
    phone = (request.values.get("phone") or "").strip()

    if request.method == "GET":
        auto = _mac_autologin_redirect(gw)
        if auto is not None:
            return auto
        if not valid_phone(phone):
            return redirect(url_for("login"))
        return render_template_string(VOUCHER_HTML, gw=gw, phone=phone, error=None)

    action = request.form.get("action", "")
    if action != "check_voucher" or not valid_phone(phone):
        return render_template_string(VOUCHER_HTML, gw=gw, phone=phone, error="Bad request")

    sync_expirations(db())
    db().commit()

    code = request.form.get("code", "").strip().upper()
    v = db().execute("SELECT * FROM vouchers WHERE code=?", (code,)).fetchone()
    if too_many("voucher", 20, 600):
        return render_template_string(VOUCHER_HTML, gw=gw, phone=phone,
                                      error="Too many wrong codes. Try again later.")
    ok, reason = voucher_state(v)
    if not ok:
        record_fail("voucher")
        return render_template_string(VOUCHER_HTML, gw=gw, phone=phone, error=reason)

    otp_code = new_otp()
    db().execute("""INSERT INTO otp_codes
        (phone,code,purpose,voucher_code,created_at,expires_at)
        VALUES(?,?,?,?,?,?)""",
        (phone, otp_code, "voucher_enroll", code, now_ts(), now_ts() + OTP_TTL))
    db().commit()
    if not send_otp(phone, otp_code, "voucher_enroll"):
        return render_template_string(VOUCHER_HTML, gw=gw, phone=phone, error=SMS_ERROR)
    return redirect(page_url("/v1/otp.html", gw, phone=phone, voucher=code))

@app.route("/v1/otp.html", methods=["GET", "POST"])
def otp_page():
    gw = gw_from("form") if request.method == "POST" else gw_from("args")
    phone = (request.values.get("phone") or "").strip()
    voucher = (request.values.get("voucher") or "").strip().upper() or None

    if request.method == "GET":
        auto = _mac_autologin_redirect(gw)
        if auto is not None:
            return auto
        if not valid_phone(phone):
            return redirect(url_for("login"))
        latest = db().execute(
            "SELECT voucher_code FROM otp_codes WHERE phone=? ORDER BY id DESC LIMIT 1",
            (phone,),
        ).fetchone()
        if not voucher and latest:
            voucher = latest["voucher_code"]
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=voucher, error=None)

    if not valid_phone(phone):
        return redirect(url_for("login"))

    action = request.form.get("action", "")

    if action == "resend_otp":
        latest = db().execute(
            "SELECT * FROM otp_codes WHERE phone=? AND verified=0 ORDER BY id DESC LIMIT 1",
            (phone,),
        ).fetchone()
        if not latest:
            return redirect(f"/v1/login.html?{gw_query(gw)}")
        if now_ts() - latest["created_at"] < OTP_COOLDOWN:
            return render_template_string(
                OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                voucher=latest["voucher_code"],
                error=f"Please wait {OTP_COOLDOWN}s before resending.")
        code = new_otp()
        db().execute("""INSERT INTO otp_codes
            (phone,code,purpose,voucher_code,created_at,expires_at)
            VALUES(?,?,?,?,?,?)""",
            (phone, code, latest["purpose"], latest["voucher_code"],
             now_ts(), now_ts() + OTP_TTL))
        db().commit()
        sent = send_otp(phone, code, latest["purpose"])
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=latest["voucher_code"], error=None if sent else SMS_ERROR)

    if action != "verify_otp":
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=voucher, error="Bad request")

    entered = (request.form.get("otp") or "").strip()
    row = db().execute(
        "SELECT * FROM otp_codes WHERE phone=? AND verified=0 ORDER BY id DESC LIMIT 1",
        (phone,),
    ).fetchone()
    if not row:
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=voucher, error="No active OTP. Please start again.")

    ts = now_ts()
    if ts > row["expires_at"]:
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=row["voucher_code"], error="OTP expired. Please resend.")

    if row["attempts"] >= OTP_MAX_ATTEMPTS:
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=row["voucher_code"], error="Too many attempts. Request a new code.")

    if entered != row["code"]:
        db().execute("UPDATE otp_codes SET attempts=attempts+1 WHERE id=?", (row["id"],))
        db().commit()
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=row["voucher_code"], error="Incorrect code.")

    cur = db().execute(
        "UPDATE otp_codes SET verified=1, verified_at=? WHERE id=? AND verified=0",
        (ts, row["id"]),
    )
    if cur.rowcount != 1:
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=row["voucher_code"], error="OTP already used.")

    # Direct visit (the router did not send us here): never create a session.
    # The OTP proves the phone number, so show that customer's live session.
    if not from_router(gw):
        db().commit()
        for live in db().execute(
                """SELECT * FROM sessions WHERE phone=? AND consumed=1
                   ORDER BY COALESCE(last_seen, created_at) DESC LIMIT 5""",
                (phone,)).fetchall():
            if evaluate_client_auth(db(), live)[0]:
                return status_page(live)
        return render_template_string(
            OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
            voucher=None, error="No active session. Open http://neverssl.com to log in.")

    sync_expirations(db(), ts)
    otp_id = row["id"]
    mac, gw_id, ip = gw["mac"], gw["gw_id"], gw["ip"]

    if row["purpose"] == "voucher_enroll":
        vcode = row["voucher_code"]
        v = db().execute("SELECT * FROM vouchers WHERE code=?", (vcode,)).fetchone()
        ok, reason = voucher_state(v)
        if not ok:
            db().rollback()
            return render_template_string(
                OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                voucher=vcode, error=f"Voucher: {reason}")

        if not v["first_used_at"]:
            db().execute(
                "UPDATE vouchers SET first_used_at=?, status='active' WHERE code=?",
                (ts, vcode),
            )
        fu = v["first_used_at"] or ts
        voucher_expires_at = fu + v["minutes"] * 60
        remaining_sec = voucher_expires_at - ts
        if remaining_sec <= 0:
            db().execute("UPDATE vouchers SET status='expired' WHERE code=?", (vcode,))
            db().commit()
            return render_template_string(
                OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                voucher=vcode, error="Voucher expired.")

        u = db().execute("SELECT status FROM users WHERE phone=?", (phone,)).fetchone()
        if not u:
            db().execute("""INSERT INTO users
                (phone,status,session_minutes,session_quota_mb,expires_at,created_at,last_login)
                VALUES(?,?,?,?,?,?,?)""",
                (phone, "active", DEFAULT_SESSION_MINUTES, DEFAULT_SESSION_QUOTA_MB,
                 voucher_expires_at, ts, ts))
        else:
            if u["status"] != "active":
                db().rollback()
                return render_template_string(
                    OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                    voucher=vcode, error="Account is blocked. Contact admin.")
            db().execute(
                """UPDATE users SET last_login=?,
                   expires_at=CASE WHEN expires_at IS NULL OR expires_at < ? THEN ? ELSE expires_at END
                   WHERE phone=?""",
                (ts, voucher_expires_at, voucher_expires_at, phone),
            )

        token = create_verified_session(
            vcode, phone, "voucher", otp_id, mac, gw_id, ip, 0, v["quota_mb"]
        )
        db().execute("UPDATE sessions SET expires_at=? WHERE token=?", (voucher_expires_at, token))
    elif row["purpose"] == "billing_login":
        db().commit()  # do not hold the database lock during the API call
        found = billing_check(phone, settings())
        u = db().execute("SELECT status FROM users WHERE phone=?", (phone,)).fetchone()
        if (u and u["status"] != "active") or not billing_allows(phone, found):
            return render_template_string(
                OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                voucher=None, error="Could not confirm your account. Please start again.")
        token = create_verified_session(
            None, phone, "billing", otp_id, mac, gw_id, ip, 0, found["quota_mb"])
        db().execute("UPDATE sessions SET expires_at=?, billing_checked_at=? WHERE token=?",
                     (found["expires_at"], ts, token))
    else:
        u = db().execute("SELECT * FROM users WHERE phone=?", (phone,)).fetchone()
        if not u or u["status"] != "active":
            db().rollback()
            return render_template_string(
                OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                voucher=None, error="Account no longer active.")
        if u["expires_at"] and ts >= u["expires_at"]:
            db().rollback()
            return redirect(page_url("/v1/voucher.html", gw, phone=phone))
        if (u["session_minutes"] or 0) <= 0:
            db().rollback()
            return render_template_string(
                OTP_HTML, gw=gw, phone=phone, phone_masked=mask_phone(phone),
                voucher=None, error="No internet minutes on your account. Contact admin.")
        db().execute("UPDATE users SET last_login=? WHERE phone=?", (ts, phone))
        token = create_verified_session(
            None, phone, "otp", otp_id, mac, gw_id, ip,
            u["session_minutes"], u["session_quota_mb"]
        )

    db().commit()

    target = f"http://{gw['gw_address']}:{gw['gw_port']}/v1/auth?token={token}"
    print("LOGIN OK ->", target, flush=True)
    write_trace({
        "direction": "SERVER->AP_REDIRECT",
        "gw_id": gw_id,
        "phone_masked": mask_phone(phone),
        "target": target,
    })
    return remember(redirect(target), token)

# ----------------------------- attempt limits ------------------------------
_FAILS = {}  # (kind, ip) -> times of recent failures (cleared on restart)

def too_many(kind, limit, window):
    key = (kind, request.remote_addr)
    _FAILS[key] = [t for t in _FAILS.get(key, []) if t > now_ts() - window]
    return len(_FAILS[key]) >= limit

def record_fail(kind):
    _FAILS.setdefault((kind, request.remote_addr), []).append(now_ts())

# ----------------------------- admin auth ----------------------------------
app.config.update(SESSION_COOKIE_NAME="admin_session", SESSION_COOKIE_SAMESITE="Lax",
                  PERMANENT_SESSION_LIFETIME=timedelta(minutes=30))  # idle timeout

def admin_stamp():
    """Changes with the username or password, which logs out older logins."""
    return hashlib.sha256(f"{ADMIN_USER}\0{ADMIN_PASS}".encode("utf-8")).hexdigest()

def cross_site():
    origin = request.headers.get("Origin")
    return request.method == "POST" and bool(origin) and origin.split("://")[-1] != request.host

def admin_required(f):
    @wraps(f)
    def wrapper(*a, **kw):
        if cross_site():
            return Response("Cross-site request refused", 403)
        if session.get("admin") != admin_stamp():
            return redirect(url_for("admin_login"))
        return f(*a, **kw)
    return wrapper

ADMIN_LOGIN_HTML = BASE_CSS + """
<title>Admin login</title>
<div class="card">
  <h3>Admin Login</h3>
  <div class="hint">Sign in to manage the hotspot.</div>
  {% if error %}<div class="err">{{ error }}</div>{% endif %}
  <form method="post">
    <input name="username" placeholder="Username" autocomplete="username" required autofocus>
    <input name="password" type="password" placeholder="Password"
           autocomplete="current-password" required>
    <button>Log in</button>
  </form>
</div>
"""

@app.route("/admin/login", methods=["GET", "POST"])
def admin_login():
    error = None
    if request.method == "POST":
        if cross_site():
            return Response("Cross-site request refused", 403)
        user = request.form.get("username", "").encode("utf-8")
        password = request.form.get("password", "").encode("utf-8")
        if too_many("admin", 5, 900):
            error = "Too many failed logins. Try again in 15 minutes."
        elif (secrets.compare_digest(user, ADMIN_USER.encode("utf-8"))
              & secrets.compare_digest(password, ADMIN_PASS.encode("utf-8"))):
            session.clear()
            session.permanent = True
            session["admin"] = admin_stamp()
            return redirect(url_for("admin_dashboard"))
        else:
            record_fail("admin")
            error = "Wrong username or password."
    elif session.get("admin") == admin_stamp():
        return redirect(url_for("admin_dashboard"))
    return render_template_string(ADMIN_LOGIN_HTML, error=error)

@app.post("/admin/logout")
def admin_logout():
    if cross_site():
        return Response("Cross-site request refused", 403)
    session.clear()
    return redirect(url_for("admin_login"))

# ----------------------------- voucher creation ----------------------------
def create_vouchers(conn, count, minutes, quota_mb=None, note=None, custom_code=None):
    codes, now = [], now_ts()
    while len(codes) < count:
        code = custom_code if custom_code else new_code()
        try:
            conn.execute(
                "INSERT INTO vouchers(code,minutes,quota_mb,created_at,note) VALUES(?,?,?,?,?)",
                (code, minutes, quota_mb, now, note),
            )
            codes.append(code)
        except sqlite3.IntegrityError:
            if custom_code:
                raise
    conn.commit()
    return codes

# ----------------------------- admin UI ------------------------------------
ADMIN_NAV = """
<aside>
  <div class="brand"><span></span>WiFi Admin</div>
  {% for ep, icon, label in [('admin_dashboard','📊','Dashboard'),('admin_home','🎟️','Vouchers'),('admin_sessions','📶','Sessions'),('admin_users','👥','Hotspot Users'),('admin_gateways','🛰️','Gateways'),('admin_otps','🔑','OTPs'),('admin_integrations','🔌','API Integrations'),('admin_logs','📜','Logs')] %}
  <a href="{{ url_for(ep) }}" class="{{ 'here' if request.endpoint == ep else '' }}"><i>{{ icon }}</i>{{ label }}</a>
  {% endfor %}
  <form method="post" action="{{ url_for('admin_logout') }}" class="logout">
    <button>⏻ Logout</button>
  </form>
</aside>
<script>
document.addEventListener("DOMContentLoaded", function () {
  var table = document.querySelector("table");
  if (!table || table.classList.contains("nosearch")) return;
  var box = document.createElement("input");
  box.type = "search"; box.className = "search"; box.placeholder = "Search this table…";
  box.addEventListener("input", function () {
    var q = box.value.toLowerCase();
    Array.prototype.slice.call(table.rows, 1).forEach(function (row) {
      row.hidden = row.textContent.toLowerCase().indexOf(q) < 0;
    });
  });
  table.parentNode.insertBefore(box, table);
});
</script>
"""

ADMIN_CSS = """
<!doctype html>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
:root{color-scheme:light dark;--bg:#f3f5f9;--card:#fff;--text:#172033;--mute:#667085;--line:#e4e7ec;--brand:#4f46e5;--brand2:#0ea5a4;--ok:#079455;--bad:#d92d20;--field:#f9fafb}
@media (prefers-color-scheme:dark){:root{--bg:#0d1117;--card:#161b26;--text:#e6e9f0;--mute:#98a2b3;--line:#293042;--field:#0f1420}}
*{box-sizing:border-box}
body{margin:0 auto;max-width:1280px;padding:16px;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;background:var(--bg);color:var(--text);font-size:14px}
nav{display:flex;flex-wrap:wrap;align-items:center;gap:4px;background:var(--card);border:1px solid var(--line);border-radius:14px;padding:10px 14px}
nav b{margin-right:auto;font-size:16px}
nav a{padding:7px 12px;border-radius:9px;text-decoration:none;color:var(--mute)}
nav a.here{background:var(--brand);color:#fff}
a{color:var(--brand2)}h2{margin:22px 0 12px}
fieldset{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:16px}
legend{font-weight:600}
label{display:inline-block;margin:6px 14px 6px 0;color:var(--mute)}
input{font:inherit;padding:8px 10px;border:1px solid var(--line);border-radius:9px;background:var(--field);color:var(--text)}
button{font:inherit;cursor:pointer;border:0;border-radius:9px;padding:9px 16px;background:var(--brand);color:#fff;font-weight:600}
button.small{padding:5px 10px;font-size:12px;margin:2px;background:var(--field);color:var(--text);border:1px solid var(--line)}
form[action*="delete"] button,form[action*="revoke"] button,form[action*="block/"]:not([action*="unblock"]) button{color:var(--bad)}
table{display:block;overflow-x:auto;border-collapse:collapse;margin-top:10px;background:var(--card);border:1px solid var(--line);border-radius:14px}
tbody{display:table;width:100%;border-collapse:collapse}
th,td{padding:10px 12px;text-align:left;border-bottom:1px solid var(--line);white-space:nowrap}
th{font-size:11px;text-transform:uppercase;letter-spacing:.06em;color:var(--mute);background:var(--field)}
.unused,.active,.on{color:var(--ok);font-weight:600}.revoked,.expired,.kick{color:var(--bad);font-weight:600}.off{color:var(--mute)}
.new,.err{border-radius:12px;padding:12px;margin:12px 0;border:1px solid var(--ok);background:rgba(7,148,85,.1)}
.err{border-color:var(--bad);background:rgba(217,45,32,.1)}
code{font-size:14px}form.inline{display:inline}
body{max-width:none;margin:0;padding:28px 32px 40px 252px}
aside{position:fixed;inset:0 auto 0 0;width:220px;padding:20px 14px;background:#101828;display:flex;flex-direction:column;gap:4px;overflow:auto}
.brand{display:flex;align-items:center;gap:10px;color:#fff;font-weight:700;font-size:17px;padding:4px 10px 20px}
.brand span{width:28px;height:28px;border-radius:9px;background:linear-gradient(135deg,var(--brand),var(--brand2))}
aside a{display:flex;gap:10px;align-items:center;padding:11px 12px;border-radius:10px;color:#98a2b3;text-decoration:none;font-weight:500}
aside a:hover{background:#1d2939;color:#fff}aside a.here{background:var(--brand);color:#fff}
aside i{font-style:normal}
.logout{margin-top:auto}.logout button{width:100%;background:none;border:1px solid #344054;color:#d0d5dd}
h2{margin:0 0 18px;font-size:24px}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(160px,1fr));gap:14px;margin-bottom:20px}
.stat{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:16px 18px;box-shadow:0 2px 8px rgba(16,24,40,.05)}
.stat small{display:block;color:var(--mute);font-size:12px;text-transform:uppercase;letter-spacing:.06em}
.stat b{display:block;font-size:28px;margin-top:4px}
.search{display:block;width:100%;max-width:320px;margin:14px 0 0}
tr[hidden]{display:none}tr:hover td{background:var(--field)}
.badge{display:inline-block;padding:3px 10px;border-radius:99px;font-size:12px;font-weight:600;background:rgba(152,162,179,.18)}
.badge.unused,.badge.active,.badge.on{background:rgba(7,148,85,.14)}
.badge.revoked,.badge.expired,.badge.kick{background:rgba(217,45,32,.13)}
button:hover{filter:brightness(1.08)}
@media (max-width:760px){
 body{padding:12px}
 aside{position:static;width:auto;flex-direction:row;flex-wrap:wrap;border-radius:14px;padding:10px;margin-bottom:18px}
 .brand{width:100%;padding:4px 6px 8px}aside a{padding:8px 10px}
}
</style>
"""

ADMIN_HTML = ADMIN_CSS + """
<!doctype html>
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Voucher admin</title>
""" + ADMIN_NAV + """
<h2>Voucher admin</h2>
<div class="stats">
  <div class="stat"><small>Shown</small><b>{{ rows|length }}</b></div>
  <div class="stat"><small>Unused</small><b>{{ rows|selectattr('state','equalto','unused')|list|length }}</b></div>
  <div class="stat"><small>Active</small><b>{{ rows|selectattr('state','equalto','active')|list|length }}</b></div>
  <div class="stat"><small>Expired / revoked</small><b>{{ rows|selectattr('state','in',['expired','revoked'])|list|length }}</b></div>
</div>
{% if error %}<div class="err">{{ error }}</div>{% endif %}
{% if new_codes %}
<div class="new">
  <b>{{ new_codes|length }} voucher(s) created:</b><br>
  {% for c in new_codes %}<code>{{ c }}</code>{% if not loop.last %}, {% endif %}{% endfor %}
</div>
{% endif %}
<fieldset>
  <legend>Add vouchers</legend>
  <form method="post" action="{{ url_for('admin_add') }}">
    <label>Quantity <input type="number" name="count" value="10" min="1" max="500" required></label>
    <label>Minutes <input type="number" name="minutes" value="60" min="1" required></label>
    <label>Quota MB (blank = unlimited) <input type="number" name="quota_mb" min="1"></label><br>
    <label>Note/batch <input name="note" placeholder="e.g. Hotel lobby Dec"></label>
    <label>Custom code (qty 1 only) <input name="custom_code" maxlength="20" placeholder="optional"></label>
    <button>Create</button>
  </form>
</fieldset>
<p>
  Filter:
  <a href="/admin?status=">all</a> |
  <a href="/admin?status=unused">unused</a> |
  <a href="/admin?status=active">active</a> |
  <a href="/admin?status=expired">expired</a> |
  <a href="/admin?status=revoked">revoked</a>
  &nbsp;|&nbsp; <a href="{{ url_for('admin_export', status=status) }}">Download CSV</a>
  &nbsp;|&nbsp; Total shown: {{ rows|length }}
</p>
<table>
  <tr><th>Code</th><th>Status</th><th>Minutes</th><th>Quota</th><th>Used (MB)</th>
      <th>First used</th><th>Note</th><th>Actions</th></tr>
  {% for r in rows %}
  <tr>
    <td><code>{{ r.code }}</code></td>
    <td><span class="badge {{ r.state }}">{{ r.state }}</span></td>
    <td>{{ r.minutes }}</td>
    <td>{{ r.quota_mb or "unlimited" }}</td>
    <td>{{ r.used_mb }}</td>
    <td>{{ r.first_used }}</td>
    <td>{{ r.note or "" }}</td>
    <td>
      {% if r.status != 'revoked' %}
      <form class="inline" method="post" action="{{ url_for('admin_revoke', code=r.code) }}">
        <button class="small">Revoke</button></form>
      {% endif %}
      <form class="inline" method="post" action="{{ url_for('admin_kick_voucher', code=r.code) }}">
        <button class="small">Kick all</button></form>
      <form class="inline" method="post" action="{{ url_for('admin_delete', code=r.code) }}"
            onsubmit="return confirm('Delete {{ r.code }}?')">
        <button class="small">Delete</button></form>
    </td>
  </tr>
  {% endfor %}
</table>
"""

SESSIONS_HTML = ADMIN_CSS + """
<!doctype html>
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Sessions</title>
""" + ADMIN_NAV + """
<h2>Sessions</h2>
<div class="stats">
  <div class="stat"><small>Shown</small><b>{{ rows|length }}</b></div>
  <div class="stat"><small>Online</small><b>{{ rows|selectattr('state','equalto','online')|list|length }}</b></div>
  <div class="stat"><small>Expired</small><b>{{ rows|selectattr('state','equalto','expired')|list|length }}</b></div>
  <div class="stat"><small>Kicked</small><b>{{ rows|selectattr('state','equalto','kicked')|list|length }}</b></div>
</div>
<p>
  Filter:
  <a href="/admin/sessions">all</a> |
  <a href="/admin/sessions?filter=online">online</a> |
  <a href="/admin/sessions?filter=offline">offline</a> |
  <a href="/admin/sessions?filter=expired">expired</a> |
  <a href="/admin/sessions?filter=kicked">kicked</a>
  &nbsp;|&nbsp; Total: {{ rows|length }}
</p>
<table>
  <tr><th>Token</th><th>Method</th><th>OTP</th><th>Phone</th><th>Voucher</th><th>MAC</th>
      <th>IP</th><th>GW</th><th>Started</th><th>Expires</th><th>Last seen</th><th>Online time</th>
      <th>Used MB</th><th>State</th><th>Actions</th></tr>
  {% for s in rows %}
  <tr>
    <td><code>{{ s.token_short }}</code></td>
    <td>{{ s.auth_method }}</td>
    <td>{{ "yes" if s.otp_verified else "no" }}</td>
    <td>{{ s.phone or "-" }}</td>
    <td>{{ s.code or "-" }}</td>
    <td>{{ s.mac or "-" }}</td>
    <td>{{ s.ip or "-" }}</td>
    <td>{{ s.gw_id or "-" }}</td>
    <td>{{ s.created }}</td>
    <td>{{ s.expires }}</td>
    <td>{{ s.last_seen }}</td>
    <td>{{ s.online_for }}</td>
    <td>{{ s.used_mb }}</td>
    <td><span class="badge {{ 'on' if s.state == 'online' else ('kick' if s.state in ('kicked','expired') else 'off') }}">{{ s.state }}</span></td>
    <td>
      {% if not s.kicked %}
      <form class="inline" method="post" action="{{ url_for('admin_kick_session', token=s.token) }}">
        <button class="small">Kick</button></form>
      {% endif %}
      {% if s.state != 'expired' %}
      <form class="inline" method="post" action="{{ url_for('admin_expire_session', token=s.token) }}">
        <button class="small">Expire now</button></form>
      {% endif %}
    </td>
  </tr>
  {% endfor %}
</table>
"""

USERS_HTML = ADMIN_CSS + """
<!doctype html>
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Users</title>
""" + ADMIN_NAV + """
<h2>Users</h2>
<div class="stats">
  <div class="stat"><small>Total</small><b>{{ rows|length }}</b></div>
  <div class="stat"><small>Expired</small><b>{{ rows|selectattr('is_expired')|list|length }}</b></div>
  <div class="stat"><small>Blocked</small><b>{{ rows|rejectattr('status','equalto','active')|list|length }}</b></div>
</div>
<fieldset>
  <legend>Add / update user</legend>
  <form method="post" action="{{ url_for('admin_user_add') }}">
    <label>Phone <input name="phone" required></label>
    <label>Name <input name="name"></label>
    <label>Session minutes <input type="number" name="session_minutes" value="60" min="1"></label>
    <label>Session quota MB <input type="number" name="session_quota_mb" min="1"></label>
    <label>Expires in hours (blank = never) <input type="number" name="expires_hours" min="1"></label>
    <button>Save</button>
  </form>
</fieldset>
<table>
  <tr><th>Phone</th><th>Name</th><th>Status</th><th>Session min</th>
      <th>Session quota MB</th><th>Account expires</th><th>Created</th><th>Last login</th><th>Actions</th></tr>
  {% for u in rows %}
  <tr>
    <td>{{ u.phone }}</td>
    <td>{{ u.name or "" }}</td>
    <td><span class="badge {{ 'expired' if u.is_expired else ('revoked' if u.status != 'active' else 'active') }}">
      {{ 'expired' if u.is_expired else u.status }}</span></td>
    <td>{{ u.session_minutes }}</td>
    <td>{{ u.session_quota_mb or "unlimited" }}</td>
    <td>{{ u.expires }}</td>
    <td>{{ u.created }}</td>
    <td>{{ u.last_login }}</td>
    <td>
      {% if u.status == 'active' %}
      <form class="inline" method="post" action="{{ url_for('admin_user_block', phone=u.phone) }}">
        <button class="small">Block</button></form>
      {% else %}
      <form class="inline" method="post" action="{{ url_for('admin_user_unblock', phone=u.phone) }}">
        <button class="small">Unblock</button></form>
      {% endif %}
      <form class="inline" method="post" action="{{ url_for('admin_user_extend', phone=u.phone) }}">
        <input type="hidden" name="hours" value="24">
        <button class="small">+24h</button></form>
      <form class="inline" method="post" action="{{ url_for('admin_user_expire', phone=u.phone) }}">
        <button class="small">Expire now</button></form>
      <form class="inline" method="post" action="{{ url_for('admin_kick_phone', phone=u.phone) }}">
        <button class="small">Kick all</button></form>
      <form class="inline" method="post" action="{{ url_for('admin_user_delete', phone=u.phone) }}"
            onsubmit="return confirm('Delete user {{ u.phone }}?')">
        <button class="small">Delete</button></form>
    </td>
  </tr>
  {% endfor %}
</table>
"""

GATEWAYS_HTML = ADMIN_CSS + """
<!doctype html>
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Gateways</title>
""" + ADMIN_NAV + """
<h2>Gateways</h2>
<div class="stats">
  <div class="stat"><small>Gateways</small><b>{{ rows|length }}</b></div>
  <div class="stat"><small>Approved</small><b>{{ rows|selectattr('approved')|list|length }}</b></div>
  <div class="stat"><small>Online clients</small><b>{{ rows|selectattr('online_clients')|sum(attribute='online_clients') }}</b></div>
</div>
<table>
  <tr><th>gw_id</th><th>device_id</th><th>WS</th><th>IP</th><th>SSID</th><th>Last ping</th>
      <th>Online clients</th><th>Sys uptime</th><th>Wifidog uptime</th><th>CPU</th><th>Access</th></tr>
  {% for g in rows %}
  <tr>
    <td>{{ g.gw_id }}</td>
    <td>{{ g.device_id or "-" }}</td>
    <td>{{ "connected" if g.ws_connected else "no" }}</td>
    <td>{{ g.ip or "-" }}</td>
    <td>{{ g.ssid or "-" }}</td>
    <td>{{ g.last_ping }}</td>
    <td>{{ g.online_clients }}</td>
    <td>{{ g.sys_uptime }}</td>
    <td>{{ g.wifidog_uptime }}</td>
    <td>{{ g.cpu_usage or "-" }}</td>
    <td>
      <form class="inline" method="post"
            action="{{ url_for('admin_gateway_approve', gw_id=g.gw_id) }}">
        <button class="small">{{ "Remove approval" if g.approved else "Approve" }}</button></form>
    </td>
  </tr>
  {% endfor %}
</table>
"""

OTPS_HTML = ADMIN_CSS + """
<!doctype html>
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>OTPs</title>
""" + ADMIN_NAV + """
<h2>Recent OTPs (last 100)</h2>
<table>
  <tr><th>ID</th><th>Phone</th><th>Code</th><th>Purpose</th><th>Voucher</th>
      <th>Created</th><th>Expires</th><th>Attempts</th><th>Verified</th></tr>
  {% for o in rows %}
  <tr>
    <td>{{ o.id }}</td>
    <td>{{ o.phone }}</td>
    <td><code>{{ "******" if sms_on else o.code }}</code></td>
    <td>{{ o.purpose }}</td>
    <td>{{ o.voucher_code or "-" }}</td>
    <td>{{ o.created }}</td>
    <td>{{ o.expires }}</td>
    <td>{{ o.attempts }}</td>
    <td>{{ o.verified }}</td>
  </tr>
  {% endfor %}
</table>
"""

def fmt_ts(ts):
    return time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(ts)) if ts else "-"

def fmt_uptime(seconds):
    """93784 -> '1d 2h 3m 4s'. A month counts as 30 days and a year as 365."""
    if seconds is None:
        return "-"
    left, parts = max(0, int(seconds)), []
    for unit, size in (("y", 31536000), ("mo", 2592000), ("w", 604800),
                       ("d", 86400), ("h", 3600), ("m", 60), ("s", 1)):
        n, left = divmod(left, size)
        if n:
            parts.append(f"{n}{unit}")
    return " ".join(parts) or "0s"

def fetch_rows(status=""):
    sync_expirations(db())
    db().commit()

    sql = ("SELECT v.*, COALESCE((SELECT SUM(incoming+outgoing+prev_incoming+prev_outgoing) "
           "FROM sessions s WHERE s.code=v.code),0) AS used_bytes "
           "FROM vouchers v")
    args = ()
    if status in ("unused", "active", "expired", "revoked"):
        sql += " WHERE v.status=?"
        args = (status,)
    sql += " ORDER BY v.created_at DESC, v.code LIMIT 2000"
    out = []
    for r in db().execute(sql, args).fetchall():
        d = dict(r)
        d["state"] = d["status"]
        d["used_mb"] = round(d["used_bytes"] / 1048576, 1)
        d["first_used"] = fmt_ts(d["first_used_at"]) if d["first_used_at"] else "-"
        out.append(type("R", (), d))
    return out

def render_admin(new_codes=None, error=None):
    status = request.args.get("status", "")
    return render_template_string(ADMIN_HTML, rows=fetch_rows(status), status=status,
                                  new_codes=new_codes, error=error)

@app.get("/admin")
@admin_required
def admin_home():
    return render_admin()

@app.post("/admin/add")
@admin_required
def admin_add():
    try:
        count = int(request.form.get("count", 1))
        minutes = int(request.form.get("minutes", 60))
        q = request.form.get("quota_mb", "").strip()
        quota = int(q) if q else None
    except ValueError:
        return render_admin(error="Quantity, minutes and quota must be numbers.")
    if not (1 <= count <= 500) or minutes < 1 or (quota is not None and quota < 1):
        return render_admin(error="Invalid values.")
    note = request.form.get("note", "").strip()[:100] or None
    custom = request.form.get("custom_code", "").strip().upper() or None
    if custom:
        if count != 1:
            return render_admin(error="Custom code only with qty 1.")
        if not all(ch.isalnum() or ch in "-_" for ch in custom):
            return render_admin(error="Custom code: letters/digits/-_ only.")
    try:
        codes = create_vouchers(db(), count, minutes, quota, note, custom)
    except sqlite3.IntegrityError:
        return render_admin(error=f"Code {custom} already exists.")
    return render_admin(new_codes=codes)

@app.post("/admin/revoke/<code>")
@admin_required
def admin_revoke(code):
    ts = now_ts()
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE code=? AND kicked=0", (code,)).fetchall()
    db().execute("UPDATE vouchers SET status='revoked' WHERE code=?", (code,))
    db().execute(
        "UPDATE sessions SET kicked=1, kicked_at=?, is_online=0 WHERE code=? AND kicked=0",
        (ts, code),
    )
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_home"))

@app.post("/admin/kick_voucher/<code>")
@admin_required
def admin_kick_voucher(code):
    ts = now_ts()
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE code=? AND kicked=0", (code,)).fetchall()
    db().execute(
        "UPDATE sessions SET kicked=1, kicked_at=?, is_online=0 WHERE code=? AND kicked=0",
        (ts, code),
    )
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_home"))

@app.post("/admin/delete/<code>")
@admin_required
def admin_delete(code):
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE code=?", (code,)).fetchall()
    db().execute("DELETE FROM sessions WHERE code=?", (code,))
    db().execute("DELETE FROM vouchers WHERE code=?", (code,))
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_home"))

@app.get("/admin/export.csv")
@admin_required
def admin_export():
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["code", "status", "minutes", "quota_mb", "note", "created_at"])
    for r in fetch_rows(request.args.get("status", "")):
        w.writerow([r.code, r.state, r.minutes, r.quota_mb or "", r.note or "",
                    fmt_ts(r.created_at)])
    return Response(buf.getvalue(), mimetype="text/csv",
                    headers={"Content-Disposition": "attachment; filename=vouchers.csv"})

# ----------------------------- sessions admin ------------------------------
def fetch_sessions(filter_=""):
    now = now_ts()
    sync_expirations(db(), now)
    db().commit()

    sql = ("SELECT s.*, COALESCE((SELECT SUM(incoming+outgoing+prev_incoming+prev_outgoing) FROM sessions s2 "
           "          WHERE s2.token=s.token),0) AS used_bytes "
           "FROM sessions s")
    where = []
    args = ()
    if filter_ == "online":
        where.append("s.last_seen > ? AND s.kicked = 0 AND s.otp_verified = 1 AND (s.expires_at IS NULL OR s.expires_at > ?)")
        args = (now - ONLINE_WINDOW, now)
    elif filter_ == "offline":
        where.append("(s.last_seen IS NULL OR s.last_seen <= ?) AND s.kicked = 0 AND (s.expires_at IS NULL OR s.expires_at > ?)")
        args = (now - ONLINE_WINDOW, now)
    elif filter_ == "expired":
        where.append("s.expires_at IS NOT NULL AND s.expires_at <= ?")
        args = (now,)
    elif filter_ == "kicked":
        where.append("s.kicked = 1")
    if where:
        sql += " WHERE " + " AND ".join(where)
    sql += " ORDER BY (s.last_seen IS NULL), s.last_seen DESC, s.created_at DESC LIMIT 2000"

    out = []
    for r in db().execute(sql, args).fetchall():
        d = dict(r)
        is_expired = bool(d["expires_at"] and d["expires_at"] <= now)
        d["used_mb"] = round(d["used_bytes"] / 1048576, 2)
        d["online_for"] = fmt_uptime(d["online_time"])
        d["token_short"] = (d["token"][:6] + "…" + d["token"][-4:]) if d["token"] else ""
        d["created"] = fmt_ts(d["created_at"])
        d["expires"] = fmt_ts(d["expires_at"])
        d["online"] = bool(d["last_seen"] and now - d["last_seen"] < ONLINE_WINDOW
                           and not d["kicked"] and not is_expired and d["otp_verified"])
        d["last_seen"] = fmt_ts(d["last_seen"])
        if d["kicked"]:
            d["state"] = "kicked"
        elif not d["otp_verified"]:
            d["state"] = "unverified"
        elif is_expired:
            d["state"] = "expired"
        elif d["online"]:
            d["state"] = "online"
        elif d["consumed"] == 0:
            d["state"] = "pending"
        else:
            d["state"] = "offline"
        out.append(type("R", (), d))
    return out

@app.get("/admin/sessions")
@admin_required
def admin_sessions():
    f = request.args.get("filter", "")
    return render_template_string(SESSIONS_HTML, rows=fetch_sessions(f))

@app.post("/admin/sessions/kick/<token>")
@admin_required
def admin_kick_session(token):
    row = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE token=?", (token,)).fetchone()
    db().execute(
        "UPDATE sessions SET kicked=1, kicked_at=?, is_online=0 WHERE token=?",
        (now_ts(), token),
    )
    db().commit()
    if row:
        push_kickoffs_for_sessions([row])
    return redirect(url_for("admin_sessions"))

@app.post("/admin/sessions/expire/<token>")
@admin_required
def admin_expire_session(token):
    ts = now_ts()
    row = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE token=?", (token,)).fetchone()
    db().execute(
        "UPDATE sessions SET expires_at=?, is_online=0 WHERE token=?",
        (ts - 1, token),
    )
    db().commit()
    if row:
        push_kickoffs_for_sessions([row])
    return redirect(url_for("admin_sessions"))

# ----------------------------- users admin ---------------------------------
@app.get("/admin/users")
@admin_required
def admin_users():
    ts = now_ts()
    rows = []
    for r in db().execute("SELECT * FROM users ORDER BY created_at DESC").fetchall():
        d = dict(r)
        d["created"] = fmt_ts(d["created_at"])
        d["last_login"] = fmt_ts(d["last_login"])
        d["expires"] = fmt_ts(d["expires_at"]) if d["expires_at"] else "never"
        d["is_expired"] = bool(d["expires_at"] and d["expires_at"] <= ts)
        rows.append(type("R", (), d))
    return render_template_string(USERS_HTML, rows=rows)

@app.post("/admin/users/add")
@admin_required
def admin_user_add():
    phone = normalize_phone(request.form.get("phone", ""))
    if not valid_phone(phone):
        return Response("Invalid phone", 400)
    name = request.form.get("name", "").strip()[:100] or None
    try:
        minutes = int(request.form.get("session_minutes", "60"))
        q = request.form.get("session_quota_mb", "").strip()
        quota = int(q) if q else None
        eh = request.form.get("expires_hours", "").strip()
        expires_hours = int(eh) if eh else None
    except ValueError:
        return Response("Invalid numbers", 400)
    ts = now_ts()
    expires_at = (ts + expires_hours * 3600) if expires_hours is not None else None
    db().execute("""INSERT INTO users(phone,name,status,session_minutes,
                    session_quota_mb,expires_at,created_at) VALUES(?,?,?,?,?,?,?)
                    ON CONFLICT(phone) DO UPDATE SET
                      name=excluded.name,
                      session_minutes=excluded.session_minutes,
                      session_quota_mb=excluded.session_quota_mb,
                      expires_at=COALESCE(excluded.expires_at, users.expires_at)""",
                 (phone, name, "active", minutes, quota, expires_at, ts))
    db().commit()
    return redirect(url_for("admin_users"))

@app.post("/admin/users/expire/<phone>")
@admin_required
def admin_user_expire(phone):
    ts = now_ts()
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE phone=? AND kicked=0", (phone,)).fetchall()
    db().execute("UPDATE users SET expires_at=? WHERE phone=?", (ts - 1, phone))
    db().execute("UPDATE sessions SET is_online=0 WHERE phone=?", (phone,))
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_users"))

@app.post("/admin/users/extend/<phone>")
@admin_required
def admin_user_extend(phone):
    try:
        hours = int(request.form.get("hours", "24") or 24)
    except ValueError:
        hours = 24
    ts = now_ts()
    row = db().execute("SELECT expires_at FROM users WHERE phone=?", (phone,)).fetchone()
    base = max(ts, (row["expires_at"] or 0) if row else 0)
    db().execute("UPDATE users SET expires_at=? WHERE phone=?", (base + hours * 3600, phone))
    db().commit()
    return redirect(url_for("admin_users"))

@app.post("/admin/users/block/<phone>")
@admin_required
def admin_user_block(phone):
    ts = now_ts()
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE phone=? AND kicked=0", (phone,)).fetchall()
    db().execute("UPDATE users SET status='blocked' WHERE phone=?", (phone,))
    db().execute(
        "UPDATE sessions SET kicked=1, kicked_at=?, is_online=0 WHERE phone=? AND kicked=0",
        (ts, phone),
    )
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_users"))

@app.post("/admin/users/unblock/<phone>")
@admin_required
def admin_user_unblock(phone):
    db().execute("UPDATE users SET status='active' WHERE phone=?", (phone,))
    db().commit()
    return redirect(url_for("admin_users"))

@app.post("/admin/users/kick/<phone>")
@admin_required
def admin_kick_phone(phone):
    ts = now_ts()
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE phone=? AND kicked=0", (phone,)).fetchall()
    db().execute(
        "UPDATE sessions SET kicked=1, kicked_at=?, is_online=0 WHERE phone=? AND kicked=0",
        (ts, phone),
    )
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_users"))

@app.post("/admin/users/delete/<phone>")
@admin_required
def admin_user_delete(phone):
    rows = db().execute("SELECT gw_id, ip, mac FROM sessions WHERE phone=?", (phone,)).fetchall()
    db().execute("DELETE FROM sessions WHERE phone=?", (phone,))
    db().execute("DELETE FROM users WHERE phone=?", (phone,))
    db().commit()
    push_kickoffs_for_sessions(rows)
    return redirect(url_for("admin_users"))

# ----------------------------- gateways admin ------------------------------
@app.get("/admin/gateways")
@admin_required
def admin_gateways():
    with _WS_LOCK:
        active_gws = set()
        for entry in _WS_CLIENTS.values():
            active_gws.update(entry["gw_ids"])
    rows = []
    for r in db().execute("SELECT * FROM access_points ORDER BY last_ping DESC").fetchall():
        d = dict(r)
        d["last_ping"] = fmt_ts(d["last_ping"])
        d["ws_connected"] = d["gw_id"] in active_gws
        d["sys_uptime"] = fmt_uptime(d["sys_uptime"])
        d["wifidog_uptime"] = fmt_uptime(d["wifidog_uptime"])
        rows.append(type("R", (), d))
    return render_template_string(GATEWAYS_HTML, rows=rows)

@app.post("/admin/gateways/approve/<gw_id>")
@admin_required
def admin_gateway_approve(gw_id):
    db().execute("UPDATE access_points SET approved=1-approved WHERE gw_id=?", (gw_id,))
    db().commit()
    return redirect(url_for("admin_gateways"))

# ----------------------------- OTP admin -----------------------------------
@app.get("/admin/otps")
@admin_required
def admin_otps():
    rows = []
    for r in db().execute("SELECT * FROM otp_codes ORDER BY id DESC LIMIT 100").fetchall():
        d = dict(r)
        d["created"] = fmt_ts(d["created_at"])
        d["expires"] = fmt_ts(d["expires_at"])
        rows.append(type("R", (), d))
    return render_template_string(OTPS_HTML, rows=rows)

# ----------------------------- integrations admin --------------------------
INTEGRATIONS_HTML = ADMIN_CSS + """
<title>Integrations</title>
<style>
 fieldset{margin-bottom:18px}fieldset label{display:block;max-width:640px}
 fieldset label input:not([type=checkbox]),fieldset select,textarea{display:block;width:100%;margin-top:4px;
   font:inherit;padding:8px 10px;border:1px solid var(--line);border-radius:9px;background:var(--field);color:var(--text)}
</style>
""" + ADMIN_NAV + """
<h2>Integrations</h2>
{% if message %}<div class="new">{{ message }}</div>{% endif %}
<form method="post" action="{{ url_for('admin_integrations_save') }}">
{% for p, title, help in [
  ('sms', 'SMS gateway', 'Paste the gateway URL with its parameters. Use {phone880} or {phone01} for the number and {message} for the text.'),
  ('billing', 'Billing system', 'The number is added as ?phone=... Reply: {"active":1,"expires_at":"2027-01-31","quota_mb":50000} or {"active":0}')] %}
  <fieldset><legend>{{ title }}</legend>
    <label><input type="checkbox" name="{{ p }}_enabled" value="1" {{ 'checked' if c[p ~ '_enabled'] == '1' }}> Enabled</label>
    <label>API URL <input name="{{ p }}_url" value="{{ c[p ~ '_url'] }}" placeholder="https://..."></label>
    <small>{{ help }}</small>
    <details><summary>Advanced</summary>
      <label>Method <select name="{{ p }}_method">
        {% for m in ['GET', 'POST_FORM', 'POST_JSON'] %}<option {{ 'selected' if c[p ~ '_method'] == m }}>{{ m }}</option>{% endfor %}
      </select></label>
      <label>Headers, one Name: value per line <textarea name="{{ p }}_headers" rows="2">{{ c[p ~ '_headers'] }}</textarea></label>
      {% if p == 'sms' %}
      <label>Message text <input name="sms_message" value="{{ c.sms_message }}"></label>
      <label>Text a successful reply must contain <input name="sms_success" value="{{ c.sms_success }}"></label>
      {% endif %}
    </details>
  </fieldset>
{% endfor %}
<button>Save settings</button>
</form>
<h2 style="margin-top:28px">Test (save first)</h2>
<form method="post" action="{{ url_for('admin_integrations_test') }}">
  <input name="phone" placeholder="Phone number" required>
  <button name="what" value="sms">Send test SMS</button>
  <button name="what" value="billing">Check billing</button>
</form>
"""

def render_integrations(message=None):
    return render_template_string(INTEGRATIONS_HTML, c=settings(), message=message)

@app.get("/admin/integrations")
@admin_required
def admin_integrations():
    return render_integrations()

@app.post("/admin/integrations")
@admin_required
def admin_integrations_save():
    for key, default in SETTING_DEFAULTS.items():
        value = request.form.get(key, "0" if key.endswith("_enabled") else "").strip()
        db().execute("INSERT INTO settings(key,value) VALUES(?,?) "
                     "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (key, value))
    db().commit()
    return render_integrations("Settings saved.")

@app.post("/admin/integrations/test")
@admin_required
def admin_integrations_test():
    phone = normalize_phone(request.form.get("phone", ""))
    if not valid_phone(phone):
        return render_integrations("Enter a valid phone number.")
    cfg = settings()
    if request.form.get("what") == "sms":
        ok, text = send_sms(phone, "123456", cfg)
        return render_integrations(f"SMS {'accepted' if ok else 'FAILED'}. Reply: {text[:200]}")
    ok, text = call_api(cfg, "billing", phone_values(phone))
    if not ok:
        return render_integrations(f"Billing FAILED: {text[:200]}")
    found = parse_billing(text)
    if found is None:
        return render_integrations(f"Billing reply NOT understood: {text[:300]}")
    return render_integrations(
        f"Active: {found['active']} | Expires: {fmt_ts(found['expires_at'])} | "
        f"Quota MB: {'unlimited' if found['quota_mb'] is None else found['quota_mb']}")

# ----------------------------- dashboard -----------------------------------
def live_stats():
    cutoff = now_ts() - ONLINE_WINDOW
    total, online, clients = db().execute(
        """SELECT COUNT(*),
                  COALESCE(SUM(last_ping > ?),0),
                  COALESCE(SUM(CASE WHEN last_ping > ? THEN online_clients ELSE 0 END),0)
           FROM access_points""", (cutoff, cutoff)).fetchone()
    return {"gateways": total, "online": online, "offline": total - online, "clients": clients}

def record_clients():
    """Keep a 24-hour history of connected clients, at most one point per 15s."""
    ts = now_ts()
    last = db().execute("SELECT MAX(ts) FROM client_samples").fetchone()[0]
    if not last or ts - last >= 15:
        db().execute("INSERT OR REPLACE INTO client_samples(ts,total) VALUES(?,?)",
                     (ts, live_stats()["clients"]))
        db().execute("DELETE FROM client_samples WHERE ts < ?", (ts - 86400,))

DASHBOARD_HTML = ADMIN_CSS + """
<title>Dashboard</title>
<style>
 .panels{display:grid;grid-template-columns:repeat(auto-fit,minmax(320px,1fr));gap:18px}
 .panel{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:16px;min-width:0;margin-bottom:18px}
 .panel h3{margin:0 0 6px;font-size:15px}.panel table{border:0;margin:0}
 #chart{width:100%;height:240px;display:block}
 #chart text{fill:var(--mute);font-size:11px}
</style>
""" + ADMIN_NAV + """
<h2>Dashboard</h2>
<div class="stats">
  <div class="stat"><small>Connected clients</small><b id="clients">{{ live.clients }}</b></div>
  <div class="stat"><small>Total gateways</small><b id="gateways">{{ live.gateways }}</b></div>
  <div class="stat"><small>Online gateways</small><b id="online" class="on">{{ live.online }}</b></div>
  <div class="stat"><small>Offline gateways</small><b id="offline" class="kick">{{ live.offline }}</b></div>
</div>
<div class="stats">
  {% for k, v in vouchers %}<div class="stat"><small>{{ k }}</small><b>{{ v }}</b></div>{% endfor %}
</div>
<div class="panel">
  <h3>Connected clients, last hour</h3>
  <svg id="chart" viewBox="0 0 800 240" preserveAspectRatio="none"></svg>
</div>
<div class="panels">
  {% for title, column, rows in tops %}
  <div class="panel"><h3>{{ title }}</h3>
    <table class="nosearch">
      <tr><th>#</th><th>Phone number</th><th>{{ column }}</th></tr>
      {% for phone, value in rows %}<tr><td>{{ loop.index }}</td><td>{{ phone }}</td><td>{{ value }}</td></tr>
      {% else %}<tr><td colspan="3">No data yet</td></tr>{% endfor %}
    </table>
  </div>
  {% endfor %}
</div>
<script>
function draw(d) {
  ["clients","gateways","online","offline"].forEach(function (k) {
    document.getElementById(k).textContent = d[k];
  });
  var max = Math.max(4, Math.max.apply(null, d.points.map(function (p) { return p[1]; })));
  var x = function (t) { return 40 + (t - (d.now - 3600)) / 3600 * 750; };
  var y = function (v) { return 210 - v / max * 195; };
  var out = "";
  [0, 0.5, 1].forEach(function (f) {
    var v = Math.round(max * f);
    out += '<path d="M40 ' + y(v) + 'H790" stroke="var(--line)"/><text x="6" y="' + (y(v) + 4) + '">' + v + '</text>';
  });
  var line = d.points.map(function (p, i) { return (i ? "L" : "M") + x(p[0]) + " " + y(p[1]); }).join(" ");
  var first = x(d.points[0][0]), last = x(d.now);
  out += '<path d="' + line + ' L' + last + ' 210 L' + first + ' 210 Z" fill="var(--brand)" opacity=".15"/>';
  out += '<path d="' + line + '" fill="none" stroke="var(--brand)" stroke-width="2.5"/>';
  [3600, 2700, 1800, 900, 0].forEach(function (ago) {
    var t = new Date((d.now - ago) * 1000);
    out += '<text text-anchor="middle" x="' + Math.min(x(d.now - ago), 772) + '" y="232">' +
           t.toLocaleTimeString([], {hour: "2-digit", minute: "2-digit"}) + '</text>';
  });
  document.getElementById("chart").innerHTML = out;
}
function refresh() {
  fetch("{{ url_for('admin_dashboard_data') }}", {cache: "no-store"})
    .then(function (r) { if (r.redirected) location.reload(); return r.json(); })
    .then(draw).catch(function () {});
}
refresh(); setInterval(refresh, 10000);
</script>
"""

def top_by_phone(expression, where="1", limit=10):
    return db().execute(
        f"""SELECT phone, {expression} AS value FROM sessions
            WHERE phone IS NOT NULL AND {where}
            GROUP BY phone HAVING value > 0 ORDER BY value DESC LIMIT {limit}""").fetchall()

@app.get("/admin/dashboard")
@admin_required
def admin_dashboard():
    sync_expirations(db())
    db().commit()
    counts = dict(db().execute("SELECT status, COUNT(*) FROM vouchers GROUP BY status").fetchall())
    used = db().execute("SELECT COUNT(*) FROM vouchers WHERE first_used_at IS NOT NULL").fetchone()[0]
    vouchers = [("Total vouchers", sum(counts.values())), ("Used vouchers", used)]
    vouchers += [(k.title(), counts.get(k, 0)) for k in ("unused", "active", "expired", "revoked")]
    tops = [
        ("Top phone numbers by vouchers", "Vouchers",
         [(r["phone"], r["value"]) for r in top_by_phone("COUNT(DISTINCT code)", "code IS NOT NULL")]),
        ("Top users by data usage", "Used", [(r["phone"], fmt_bytes(r["value"])) for r in
         top_by_phone("SUM(incoming+outgoing+prev_incoming+prev_outgoing)")]),
        ("Top users by online time", "Online", [(r["phone"], fmt_uptime(r["value"])) for r in
         top_by_phone("SUM(COALESCE(online_time,0)+prev_online)")]),
    ]
    return render_template_string(DASHBOARD_HTML, live=live_stats(), vouchers=vouchers, tops=tops)

@app.get("/admin/dashboard/data")
@admin_required
def admin_dashboard_data():
    ts, data = now_ts(), live_stats()
    rows = db().execute("SELECT ts, total FROM client_samples WHERE ts > ? ORDER BY ts",
                        (ts - 3600,)).fetchall()
    data.update(now=ts, points=[[r["ts"], r["total"]] for r in rows] + [[ts, data["clients"]]])
    return Response(json.dumps(data), mimetype="application/json")

# ----------------------------- AP <-> server logs --------------------------
def read_trace(limit=300, kind=""):
    """Newest first. Each request is joined with the reply that has the same id."""
    try:
        with open(TRACE_LOG, "rb") as f:
            f.seek(max(0, f.seek(0, 2) - 2_000_000))   # only the last 2 MB
            lines = f.read().decode("utf-8", errors="replace").splitlines()
    except FileNotFoundError:
        return []
    entries, waiting = [], {}
    for line in lines:
        m = re.match(r"^(\S+) \| (\S+)\s+(\{.*)$", line)
        if not m:
            continue
        clock, tag, raw = m.groups()
        try:
            data = json.loads(raw)
        except ValueError:
            continue
        if tag == "REQ":
            agent = (data.get("headers") or {}).get("User-Agent", "")
            stage = (data.get("query") or {}).get("stage", "")
            name = data.get("path", "") + (f" ({stage})" if stage else "")
            entry = {"time": clock, "name": name, "status": "",
                     "direction": "AP → Server" if "WiFiDog" in agent else "Browser → Server",
                     "request": data, "reply": None}
            entries.append(entry)
            if data.get("id"):
                waiting[data["id"]] = entry
        elif tag == "RESP":
            entry = waiting.pop(data.get("id"), None)
            if entry:
                entry["reply"], entry["status"] = data, data.get("status")
            else:
                entries.append({"time": clock, "name": data.get("path", ""), "request": None,
                                "reply": data, "status": data.get("status"),
                                "direction": "Server → reply"})
        else:
            entries.append({"time": clock, "name": tag, "direction": tag.replace("->", " → "),
                            "status": "", "request": data, "reply": None})
    words = {"ping": "/v1/ping", "login": "(login)", "counters": "(counters", "events": "->"}
    if kind in words:
        entries = [e for e in entries if words[kind] in e["name"]
                   or (kind == "events" and "→" in e["direction"] and not e["name"].startswith("/"))]
    out = entries[-limit:][::-1]
    for e in out:
        for key in ("request", "reply"):
            if e[key] is not None:
                e[key] = json.dumps(e[key], indent=2, ensure_ascii=False)[:6000]
    return out

LOGS_HTML = ADMIN_CSS + """
<title>Logs</title>
<style>
 td{vertical-align:top}pre{white-space:pre-wrap;word-break:break-all;max-width:680px;margin:6px 0;
  background:var(--field);border:1px solid var(--line);border-radius:9px;padding:10px;font-size:12px}
 summary{cursor:pointer;color:var(--brand2)}
</style>
""" + ADMIN_NAV + """
<h2>AP ↔ Server logs</h2>
<p>
  {% for k in ['', 'ping', 'login', 'counters', 'events'] %}
  <a href="?kind={{ k }}">{% if k == kind %}<b>{{ k or 'all' }}</b>{% else %}{{ k or 'all' }}{% endif %}</a> |
  {% endfor %}
  <a href="?kind={{ kind }}">Refresh</a> |
  <a href="?kind={{ kind }}&auto={{ 0 if auto else 1 }}">{{ 'Stop auto refresh' if auto else 'Auto refresh (10s)' }}</a>
</p>
{% if auto %}<script>setTimeout(function () { location.reload(); }, 10000);</script>{% endif %}
<table>
  <tr><th>Time</th><th>Direction</th><th>Request</th><th>Status</th><th>Details</th></tr>
  {% for e in rows %}
  <tr>
    <td>{{ e.time }}</td><td>{{ e.direction }}</td><td>{{ e.name }}</td><td>{{ e.status }}</td>
    <td><details><summary>View</summary>
      {% if e.request %}<b>Request / event</b><pre>{{ e.request }}</pre>{% endif %}
      {% if e.reply %}<b>Server reply</b><pre>{{ e.reply }}</pre>{% endif %}
    </details></td>
  </tr>
  {% else %}<tr><td colspan="5">No log entries</td></tr>{% endfor %}
</table>
"""

@app.get("/admin/logs")
@admin_required
def admin_logs():
    kind = request.args.get("kind", "")
    return render_template_string(LOGS_HTML, rows=read_trace(kind=kind), kind=kind,
                                  auto=request.args.get("auto") == "1")

# ----------------------------- CLI -----------------------------------------
if __name__ == "__main__":
    init_db()
    if len(sys.argv) >= 2 and sys.argv[1] == "gen":
        count, minutes = int(sys.argv[2]), int(sys.argv[3])
        quota = int(sys.argv[4]) if len(sys.argv) > 4 else None
        c = sqlite3.connect(DB)
        for code in create_vouchers(c, count, minutes, quota, note="cli"):
            print(code)
        c.close()
        sys.exit()
    if ADMIN_PASS == "admin123" or len(ADMIN_PASS) < 10:
        sys.exit("Set ADMIN_PASS to a new password of at least 10 characters.")
    app.run(host="0.0.0.0", port=80, threaded=True)