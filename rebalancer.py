"""
rebalancer.py - Thematic-fund ranking (3Y trailing, Jensen alpha / beta) + holdings rebalancer.

Data
  * Scheme universe + latest NAV : AMFI  https://www.amfiindia.com/spages/NAVAll.txt   (end-of-day, official)
  * NAV history                   : MFapi.in  https://api.mfapi.in/mf/{code}            (community mirror of AMFI data)
  NAVs are published once per business day, so nothing here is "live"; every number carries its NAV date.

Method (all on one weekly Friday grid over the same 3-year window)
  * 3Y return   = CAGR between first and last grid NAV
  * beta/alpha  = OLS of weekly fund excess return on weekly benchmark excess return (Jensen's alpha,
                  annualised x52, in % points). Benchmark = a Nifty 50 index fund (direct, growth) used as a
                  total-return proxy. Risk-free = RB_RISK_FREE (default 6.5% p.a.) - set it to a current T-bill yield.
  * Funds with < 3 years of history are NOT ranked; they are listed separately (e.g. most defence funds).

Wire-up (app.py):
    from rebalancer import rebalancer_bp
    app.register_blueprint(rebalancer_bp)
Nightly refresh (cron, ~23:30 IST, after AMCs publish):   python rebalancer.py refresh
"""
import json
import math
import os
import re
import sys
import threading
import time
import traceback
import urllib.parse
import urllib.request
from datetime import date, datetime, timedelta

from flask import Blueprint, jsonify, render_template, request

# ----------------------------------------------------------------------------- config
AMFI_NAV_URL = "https://amfiindia.com"
MFAPI_BASE = "https://api.mfapi.in"
CACHE_PATH = os.environ.get(
    "RB_CACHE_PATH", os.path.join(os.path.dirname(os.path.abspath(__file__)), "rebalancer_cache.json"))
RISK_FREE = float(os.environ.get("RB_RISK_FREE", "0.065"))      # annual, decimal
BENCHMARK_CODE = os.environ.get("RB_BENCHMARK_CODE", "")        # optional explicit override
ADMIN_TOKEN = os.environ.get("RB_ADMIN_TOKEN", "")              # enables POST /rebalancer/api/refresh
LOOKBACK_DAYS = round(365.25 * 3)
TOP_N = 10
MAX_HOLDINGS = 25
MAX_TARGETS = 40
MIN_OBS = 100                                                   # weekly returns required for a regression
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

SECTOR_SCHEMA = 2                 # bump whenever SECTORS changes -> forces a re-tag from AMFI + analytics rebuild
SECTORS = {                       # TOP sectors; first match wins; evaluated only for AMFI EQUITY schemes
    "Banking & Financial Services": r"\bbank|financial services|\bbfsi\b|\bfinancials?\b|\binsurance\b|\bnbfc\b",
    "IT & Technology":              r"technolog|\btech\b|digital|(?-i:\bIT\b)|\bsoftware\b",
    "Pharma & Healthcare":          r"pharma|health\s*care|\bmedical\b|\bbiotech|\bhospital",
    "FMCG & Consumption":           r"consum|\bfmcg\b|\bretail\b|\blifestyle\b",
    "Automobile":                   r"\bauto(motive)?\b|\bmobility\b|electric vehicle|(?-i:\bEV\b)",
    "Energy & Power":               r"\benergy\b|\bpower\b|\boil\b|\bgas\b|\bpetro|\bsolar\b|\butilit",
    "Infrastructure":               r"infrastructure|\binfra\b|logistic|transportation|\brailway",
    "Metals & Commodities":         r"commodit|\bmetals?\b|\bmining\b|natural resources|\bmaterials\b",
    "Defence":                      r"\bdefen[cs]e\b|\baerospace\b",
    "Realty":                       r"\brealty\b|real estate|\bhousing\b",
}
SECTOR_ORDER = list(SECTORS)       # tab / display order for the analytics headers
_SECTOR_RX = {k: re.compile(v, re.I) for k, v in SECTORS.items()}
_NOT_GROWTH = re.compile(r"idcw|dividend|payout|reinvest|bonus", re.I)


_AMC_BANK = re.compile(r"\bbank of (india|baroda|maharashtra)\b", re.I)      # AMC brand, not a banking-sector fund


def sector_of(name, category):
    if not category or "equity" not in category.lower():
        return None
    if re.search(r"\bETF\b|\bFoF\b|fund of fund", name, re.I):
        return None
    name = _AMC_BANK.sub("", name)
    for sec, rx in _SECTOR_RX.items():
        if rx.search(name):
            return sec
    return None


def is_direct_growth(name, plan="", option=""):
    """New AMFI layout has separate Plan / Option columns; old layout packs both into the name."""
    direct = ("direct" in plan.lower()) if plan else bool(re.search(r"direct", name, re.I))
    if option:
        growth = bool(re.search(r"growth", option, re.I)) and not _NOT_GROWTH.search(option)
    else:
        growth = bool(re.search(r"growth", name, re.I)) and not _NOT_GROWTH.search(name)
    return direct and growth


# ----------------------------------------------------------------------------- http (patched in tests)
def _http_get(url, timeout=40, retries=3):
    last = None
    for i in range(retries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=timeout) as r:
                return r.read()
        except Exception as e:                     # noqa: BLE001
            last = e
            time.sleep(1.5 * (i + 1))
    raise last


def _text(b):
    """bytes or str -> str (tolerates patched/proxied HTTP layers that already return text)."""
    return b.decode("utf-8", "replace") if isinstance(b, (bytes, bytearray)) else str(b)


# ----------------------------------------------------------------------------- AMFI universe
_NEW_COLS = {"code": 0, "name": 3, "plan": 4, "opt": 5, "nav": 6, "date": 7}   # current AMFI layout (8 columns)
_OLD_COLS = {"code": 0, "name": 3, "plan": None, "opt": None, "nav": 4, "date": 5}   # legacy layout (6 columns)


def _cols_from_header(line):
    h = [x.strip().lower() for x in line.split(";")]

    def ix(key):
        return next((i for i, x in enumerate(h) if key in x), None)
    cols = {"code": ix("scheme code"), "name": ix("scheme name"), "plan": ix("plan"),
            "opt": ix("option"), "nav": ix("net asset value"), "date": ix("date")}
    return cols if None not in (cols["code"], cols["name"], cols["nav"], cols["date"]) else None


def parse_navall(text):
    """AMFI NAVAll.txt -> {code: {name, cat, amc, nav, date, g, s}}.
    Column positions come from the header line; falls back to the 8-col or legacy 6-col layout.
    g = direct + growth plan, s = theme tag (see SECTORS) or None. Zero/invalid NAVs are skipped."""
    out, cat, amc, cols = {}, None, None, None
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.lower().startswith("scheme code"):
            cols = _cols_from_header(line) or cols
            continue
        if ";" in line:
            p = [x.strip() for x in line.split(";")]
            if not p[0].isdigit():
                continue
            c = cols or (_NEW_COLS if len(p) >= 8 else _OLD_COLS)
            try:
                nav = float(p[c["nav"]])
                dt = datetime.strptime(p[c["date"]], "%d-%b-%Y").date()
            except (ValueError, IndexError):
                continue
            if nav <= 0:
                continue
            base = re.sub(r"\s+", " ", p[c["name"]]).strip()
            plan = p[c["plan"]] if c["plan"] is not None and c["plan"] < len(p) else ""
            opt = p[c["opt"]] if c["opt"] is not None and c["opt"] < len(p) else ""
            full = " - ".join(x for x in (base, plan, opt) if x)
            out[p[0]] = {"name": full, "cat": cat or "", "amc": amc or "", "nav": nav, "date": dt.isoformat(),
                         "g": is_direct_growth(base, plan, opt), "s": sector_of(base, cat)}
            continue
        m = re.search(r"Schemes?\s*\((.*)\)\s*$", line)
        if m:
            cat = m.group(1).strip()
        else:
            amc = line
    seen = {}
    for code, v in out.items():                                       # AMFI lists some schemes twice under one name
        seen.setdefault(v["name"], []).append(code)
    for name, codes in seen.items():
        if len(codes) > 1:
            for code in codes:
                out[code]["name"] = f"{name} [{code}]"
    return out


# ----------------------------------------------------------------------------- history + maths
def fetch_history(code, since):
    """-> (meta, [(date, nav)] ascending). since = date to start from."""
    url = f"{MFAPI_BASE}/mf/{code}?startDate={since.isoformat()}"
    j = json.loads(_text(_http_get(url)))
    rows = []
    for r in j.get("data", []):
        try:
            d = datetime.strptime(r["date"], "%d-%m-%Y").date()
            v = float(r["nav"])
        except (KeyError, ValueError):
            continue
        if v > 0:
            rows.append((d, v))
    rows.sort()
    return j.get("meta", {}), rows


def weekly_grid(start, end):
    d = start + timedelta(days=(4 - start.weekday()) % 7)      # first Friday >= start
    out = []
    while d <= end:
        out.append(d)
        d += timedelta(days=7)
    return out


def sample_on_grid(series, grid):
    out, i, last = [], 0, None
    for g in grid:
        while i < len(series) and series[i][0] <= g:
            last = series[i][1]
            i += 1
        out.append(last)
    return out


def jensen(fund, bench, rf_annual=RISK_FREE, ppy=52):
    """OLS on weekly excess returns. Returns beta, alpha (% pts p.a.), r2, vol % p.a., sharpe."""
    rf = rf_annual / ppy
    ef = [fund[i + 1] / fund[i] - 1 - rf for i in range(len(fund) - 1)]
    em = [bench[i + 1] / bench[i] - 1 - rf for i in range(len(bench) - 1)]
    n = len(ef)
    if n < MIN_OBS:
        return None
    mf, mm = sum(ef) / n, sum(em) / n
    cov = sum((a - mf) * (b - mm) for a, b in zip(ef, em)) / (n - 1)
    vm = sum((b - mm) ** 2 for b in em) / (n - 1)
    vf = sum((a - mf) ** 2 for a in ef) / (n - 1)
    if vm <= 0 or vf <= 0:
        return None
    beta = cov / vm
    alpha_w = mf - beta * mm
    return {"beta": beta, "alpha": alpha_w * ppy * 100, "r2": cov * cov / (vm * vf),
            "vol": math.sqrt(vf * ppy) * 100, "sharpe": (mf * ppy) / math.sqrt(vf * ppy)}


def cagr(nav0, nav1, d0, d1):
    days = (d1 - d0).days
    return ((nav1 / nav0) ** (365.25 / days) - 1) * 100 if days > 0 and nav0 > 0 else None


        if mode == "full" or not cache.get("universe"):
            try:
                uni = parse_navall(_text(_http_get(AMFI_NAV_URL, timeout=15, retries=2)))
            except Exception:
                # Fallback: build universe from MFapi.in scheme list if AMFI blocks GitHub IPs
                schemes = json.loads(_text(_http_get(f"{MFAPI_BASE}/mf", timeout=30, retries=2)))
                today_iso = expected_nav_date().isoformat()
                uni = {}
                for item in schemes:
                    code = str(item.get("schemeCode", "")).strip()
                    name = re.sub(r"\s+", " ", str(item.get("schemeName", ""))).strip()
                    if not code.isdigit() or not name:
                        continue
                    # MFapi /mf doesn't include category, so infer equity from non-debt/non-ETF names
                    is_debt = bool(re.search(r"\b(liquid|overnight|gilt|bond|debt|money market|ultra short|low duration|short duration|medium duration|credit risk|banking & psu|arbitrage|fmp|fixed maturity|interval)\b", name, re.I))
                    cat = "Debt" if is_debt else "Equity"
                    uni[code] = {
                        "name": name,
                        "cat": cat,
                        "amc": name.split()[0],
                        "nav": 0.0,
                        "date": today_iso,
                        "g": is_direct_growth(name),
                        "s": sector_of(name, cat),
                    }



def pick_benchmark(uni, since):
    cands = []
    if BENCHMARK_CODE and BENCHMARK_CODE in uni:
        cands = [BENCHMARK_CODE]
    else:
        cands = sorted((c for c, s in uni.items()
                        if s["g"] and "index" in s["cat"].lower() and "index" in s["name"].lower()
                        and _BENCH_RX.search(s["name"])), key=lambda c: len(uni[c]["name"]))[:6]
    for c in cands:
        try:
            _, ser = fetch_history(c, since)
        except Exception:                                           # noqa: BLE001
            continue
        if len(ser) > 500:
            return {"code": c, "name": uni[c]["name"], "series": ser, "as_of": ser[-1][0]}
    raise RuntimeError("No usable Nifty 50 benchmark found (set RB_BENCHMARK_CODE).")


def build_analytics(uni, progress=None, sleep=0.12):
    probe_from = date.today() - timedelta(days=LOOKBACK_DAYS + 45)
    bench = pick_benchmark(uni, probe_from)
    as_of = bench["as_of"]
    grid = weekly_grid(as_of - timedelta(days=LOOKBACK_DAYS), as_of)
    bn = sample_on_grid(bench["series"], grid)
    if bn[0] is None:
        raise RuntimeError("Benchmark history too short for a 3-year window.")
    since = grid[0] - timedelta(days=30)
    cands = [(c, s) for c, s in uni.items() if s["g"] and s["s"]]
    ranked, insufficient, errors, stale = [], [], 0, 0
    for k, (code, s) in enumerate(cands):
        if progress:
            progress(k, len(cands))
        try:
            meta, ser = fetch_history(code, since)
        except Exception:                                           # noqa: BLE001
            errors += 1
            continue
        time.sleep(sleep)
        if not ser:
            continue
        if (as_of - ser[-1][0]).days > 10:                          # closed / merged / not updating
            stale += 1
            continue
        fn = sample_on_grid(ser, grid)
        if fn[0] is None:                                           # younger than the window
            months = (ser[-1][0] - ser[0][0]).days / 30.44
            insufficient.append({"code": code, "name": s["name"], "sector": s["s"], "amc": s["amc"],
                                 "months": round(months, 1),
                                 "cum_return": round((ser[-1][1] / ser[0][1] - 1) * 100, 2)})
            continue
        stats = jensen(fn, bn)
        if not stats:
            continue
        ranked.append({"code": code, "name": s["name"], "amc": s["amc"], "sector": s["s"],
                       "cagr3y": round(cagr(fn[0], fn[-1], grid[0], grid[-1]), 2),
                       "alpha": round(stats["alpha"], 2), "beta": round(stats["beta"], 2),
                       "r2": round(stats["r2"], 2), "vol": round(stats["vol"], 1),
                       "sharpe": round(stats["sharpe"], 2), "nav": ser[-1][1],
                       "nav_date": ser[-1][0].isoformat()})
    ranked.sort(key=lambda r: r["cagr3y"], reverse=True)
    per = {}
    for i, r in enumerate(ranked, 1):
        r["rank"] = i
        per[r["sector"]] = per.get(r["sector"], 0) + 1
        r["sector_rank"] = per[r["sector"]]
    insufficient.sort(key=lambda r: r["cum_return"], reverse=True)
    return {"as_of": as_of.isoformat(), "window": [grid[0].isoformat(), grid[-1].isoformat()],
            "benchmark": {"code": bench["code"], "name": bench["name"]}, "risk_free": RISK_FREE,
            "ranked": ranked, "insufficient": insufficient,
            "counts": {"candidates": len(cands), "ranked": len(ranked), "insufficient": len(insufficient),
                       "stale_skipped": stale, "fetch_errors": errors}}


# ----------------------------------------------------------------------------- cache + refresh
# Freshness is driven by NAV DATES, not wall-clock age:
#   * AMCs publish end-of-day NAVs to AMFI by ~11 PM IST on business days.
#   * After 23:30 IST on a business day we expect that day's NAV; until it appears we re-poll AMFI (one
#     cheap file) every LIGHT_RECHECK_H hours. The heavy 3Y analytics rebuild only when a NEW NAV date lands.
#   * Market holidays publish nothing; the re-poll throttle keeps that harmless.
# Several gunicorn workers may run: a lock file lets exactly one build, and progress is mirrored to a
# state file so every worker (and the page) reports the same progress.
from datetime import timezone

LIGHT_RECHECK_H = 2
ANALYTICS_RETRY_H = 3
PUBLISH_AFTER = (23, 30)                                        # IST
LOCK_PATH = CACHE_PATH + ".lock"
STATE_PATH = CACHE_PATH + ".state"
_LOCK = threading.Lock()
_STATE = {"running": False, "phase": "", "done": 0, "total": 0, "error": None, "started": None, "finished": 0.0}
_MEM = {"mtime": None, "data": None}


def _now_ist():
    return datetime.now(timezone.utc).replace(tzinfo=None) + timedelta(hours=5, minutes=30)


def _prev_bday(d):
    d -= timedelta(days=1)
    while d.weekday() >= 5:
        d -= timedelta(days=1)
    return d


def expected_nav_date(now=None):
    """Latest business day whose NAVs AMFI should have by `now` (IST)."""
    now = now or _now_ist()
    d = now.date()
    if d.weekday() < 5 and (now.hour, now.minute) >= PUBLISH_AFTER:
        return d
    return _prev_bday(d)


def _hours_since(iso, now):
    return (now - datetime.fromisoformat(iso)).total_seconds() / 3600 if iso else 1e9


def universe_nav_date(uni):
    """NAV date of the funds we actually rank (themed direct-growth equity), NOT max(date) of the whole file:
    liquid/overnight funds and ETFs publish on weekends/holidays and would otherwise push nav_date to a
    Sunday that equity funds never reach. Falls back to the most common date, capped at the expected date."""
    eq = [v["date"] for v in uni.values() if v["g"] and v["s"]]
    if eq:
        return max(eq)
    dates = [v["date"] for v in uni.values()]
    top = max(set(dates), key=dates.count) if dates else None
    return min(top, expected_nav_date().isoformat()) if top else None


def needs_refresh(c, now=None):
    """-> 'full' (re-fetch AMFI + maybe analytics), 'analytics' (rebuild only) or None."""
    now = now or _now_ist()
    if not c or not c.get("universe") or c.get("sector_schema") != SECTOR_SCHEMA:
        return "full"                                           # first run, or sector list changed -> re-tag from AMFI
    nav = universe_nav_date(c["universe"])                      # self-heals caches written with the old max(date)
    if nav < expected_nav_date(now).isoformat() and _hours_since(c.get("checked_at"), now) >= LIGHT_RECHECK_H:
        return "full"
    # rebuild analytics once per NEW NAV date (not whenever benchmark as_of != nav_date, which can loop forever)
    if (c.get("analytics_nav_date") or c.get("as_of") or "") < nav and \
            _hours_since(c.get("analytics_attempt_at"), now) >= ANALYTICS_RETRY_H:
        return "analytics"
    return None


def _load_cache():
    try:
        mt = os.path.getmtime(CACHE_PATH)
    except OSError:
        return None
    if _MEM["mtime"] != mt:
        try:
            with open(CACHE_PATH, encoding="utf-8") as f:
                _MEM["data"], _MEM["mtime"] = json.load(f), mt
        except (OSError, ValueError):
            return None
    return _MEM["data"]


def _atomic_write(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(obj, f, separators=(",", ":"))
    os.replace(tmp, path)


def _save_cache(data):
    _atomic_write(CACHE_PATH, data)
    _MEM["mtime"] = None


def _set_state(**kw):
    _STATE.update(kw)
    try:
        _atomic_write(STATE_PATH, _STATE)
    except OSError:
        pass


def get_state():
    """Progress as seen by ANY worker: the file mirror while another process holds the build lock."""
    if _STATE["running"]:
        return dict(_STATE)
    try:
        if time.time() - os.path.getmtime(LOCK_PATH) < 1800:
            with open(STATE_PATH, encoding="utf-8") as f:
                return json.load(f)
    except (OSError, ValueError):
        pass
    return dict(_STATE)


def _acquire():
    for _ in range(2):
        try:
            fd = os.open(LOCK_PATH, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.close(fd)
            return True
        except FileExistsError:
            try:
                if time.time() - os.path.getmtime(LOCK_PATH) > 1800:     # crashed builder
                    os.remove(LOCK_PATH)
                    continue
            except OSError:
                pass
            return False
    return False


def _release():
    try:
        os.remove(LOCK_PATH)
    except OSError:
        pass


def refresh(mode="full"):
    with _LOCK:
        if _STATE["running"]:
            return False
        _STATE["running"] = True
    if not _acquire():                                                 # another worker is building
        _STATE["running"] = False
        return False
    _set_state(running=True, phase="universe" if mode == "full" else "analytics",
               done=0, total=0, error=None, started=time.time())
    try:
        cache = dict(_load_cache() or {})
        if mode == "full" or not cache.get("universe"):
            uni = parse_navall(_text(_http_get(AMFI_NAV_URL)))
            if len(uni) < 1000:
                raise RuntimeError("AMFI file looked incomplete; keeping previous cache.")
            cache.update(universe=uni, nav_date=universe_nav_date(uni),
                         checked_at=_now_ist().isoformat(timespec="seconds"))
            _save_cache(cache)
        now = _now_ist()
        due = mode == "analytics" or cache.get("as_of") is None or cache.get("sector_schema") != SECTOR_SCHEMA or (
            (cache.get("analytics_nav_date") or cache.get("as_of") or "") < cache["nav_date"]
            and _hours_since(cache.get("analytics_attempt_at"), now) >= ANALYTICS_RETRY_H)
        if due:
            cache["analytics_attempt_at"] = now.isoformat(timespec="seconds")
            _save_cache(cache)
            _set_state(phase="analytics")
            res = build_analytics(cache["universe"], progress=lambda i, n: _set_state(done=i, total=n))
            cache.update(res)
            cache["analytics_nav_date"] = cache["nav_date"]
            cache["sector_schema"] = SECTOR_SCHEMA
            cache["generated"] = now.isoformat(timespec="seconds")
            _save_cache(cache)
    except Exception as e:                                             # noqa: BLE001
        fr = traceback.extract_tb(e.__traceback__)[-1]
        _set_state(error=f"{type(e).__name__}: {e} [at {os.path.basename(fr.filename)}:{fr.lineno} in {fr.name}]"[:400])
    finally:
        _set_state(running=False, phase="", finished=time.time())
        _release()
    return True


def ensure_fresh():
    if _STATE["running"]:
        return
    if _STATE["error"] and time.time() - _STATE["finished"] < 600:     # back off after a failure
        return
    mode = needs_refresh(_load_cache())
    if mode:
        threading.Thread(target=refresh, kwargs={"mode": mode}, daemon=True).start()


# ----------------------------------------------------------------------------- rebalance engine
def compute_rebalance(holdings, targets, uni, new_cash=0.0, min_trade=500.0, band_pct=0.5):
    """holdings {code: value}, targets {code: weight %}. Self-funding: buys are scaled to sells + new cash."""
    total_now = sum(holdings.values())
    base = total_now + new_cash
    if base <= 0:
        raise ValueError("Portfolio value must be greater than zero.")
    wsum = sum(targets.values())
    if abs(wsum - 100) > 0.05:
        raise ValueError(f"Target weights add up to {wsum:.2f}%, not 100%.")
    rows = []
    for c in sorted(set(holdings) | set(targets)):
        cur, w = holdings.get(c, 0.0), targets.get(c, 0.0)
        delta = base * w / 100 - cur
        exit_all = cur > 0 and w == 0
        small = abs(delta) < min_trade or abs(delta) / base * 100 < band_pct
        if exit_all or not small:
            act = "SELL" if delta < 0 else "BUY"
            amt = -delta if delta < 0 else delta
        else:
            act, amt = "HOLD", 0.0
        rows.append({"code": c, "current": cur, "target_w": w, "action": act, "amount": amt})
    sells = sum(r["amount"] for r in rows if r["action"] == "SELL")
    buys = sum(r["amount"] for r in rows if r["action"] == "BUY")
    funding = sells + new_cash
    scale = funding / buys if buys > funding and buys > 0 else 1.0
    out = []
    for r in rows:
        s = uni.get(r["code"], {})
        amt = r["amount"] * (scale if r["action"] == "BUY" else 1.0)
        after = r["current"] + (amt if r["action"] == "BUY" else -amt if r["action"] == "SELL" else 0.0)
        nav = s.get("nav")
        out.append({"code": r["code"], "name": s.get("name", r["code"]), "sector": s.get("s") or "Other",
                    "action": r["action"], "amount": round(amt, 2), "current": round(r["current"], 2),
                    "after": round(after, 2), "current_w": round(r["current"] / total_now * 100, 2) if total_now else 0,
                    "after_w": round(after / base * 100, 2), "target_w": r["target_w"], "nav": nav,
                    "nav_date": s.get("date"),
                    "units": round(amt / nav, 3) if nav and amt else 0.0,
                    "full_exit": bool(r["action"] == "SELL" and after <= 0.005)})
    order = {"SELL": 0, "BUY": 1, "HOLD": 2}
    out.sort(key=lambda x: (order[x["action"]], -x["amount"]))
    spent = sum(x["amount"] for x in out if x["action"] == "BUY")
    def sector_mix(key, tot):
        m = {}
        for x in out:
            m[x["sector"]] = m.get(x["sector"], 0.0) + x[key]
        return {k: round(v / tot * 100, 2) for k, v in m.items() if v > 0 and tot > 0}
    return {"trades": out,
            "summary": {"portfolio_value": round(total_now, 2), "new_cash": round(new_cash, 2),
                        "total_sell": round(sells, 2), "total_buy": round(spent, 2),
                        "unallocated_cash": round(funding - spent, 2),
                        "turnover_pct": round(sells / total_now * 100, 2) if total_now else 0,
                        "buys_scaled_down": scale < 1.0},
            "sector_before": sector_mix("current", total_now),
            "sector_after": sector_mix("after", sum(x["after"] for x in out) or 1)}


# ----------------------------------------------------------------------------- Flask
rebalancer_bp = Blueprint("rebalancer", __name__, url_prefix="/rebalancer")


def access_check():
    """HOOK - return True to allow, False to block (-> 402). Wire this to your paid-report check."""
    return True


def _num(v, lo=0.0, hi=1e12, name="value"):
    try:
        x = float(v)
    except (TypeError, ValueError):
        raise ValueError(f"{name} must be a number.")
    if not math.isfinite(x) or x < lo or x > hi:
        raise ValueError(f"{name} is out of range.")
    return x


@rebalancer_bp.route("/")
def page():
    return render_template("rebalancer.html")


@rebalancer_bp.route("/api/status")
def api_status():
    ensure_fresh()
    c, st = _load_cache() or {}, get_state()
    return jsonify({"running": st["running"], "phase": st["phase"], "done": st["done"],
                    "total": st["total"], "error": st["error"],
                    "ready": bool(c.get("ranked") is not None and c.get("as_of") and c.get("sector_schema") == SECTOR_SCHEMA),
                    "generated": c.get("generated"), "universe_ready": bool(c.get("universe")),
                    "nav_date": universe_nav_date(c["universe"]) if c.get("universe") else None, "ranking_as_of": c.get("as_of"),
                    "expected_nav_date": expected_nav_date().isoformat()})


@rebalancer_bp.route("/api/top")
def api_top():
    if not access_check():
        return jsonify({"error": "Payment required."}), 402
    ensure_fresh()
    c = _load_cache()
    if not c or c.get("ranked") is None or c.get("sector_schema") != SECTOR_SCHEMA:
        st = get_state()
        return jsonify({"ready": False, "running": st["running"], "phase": st["phase"], "done": st["done"],
                        "total": st["total"], "error": st["error"]}), 202
    by = {s: [r for r in c["ranked"] if r["sector"] == s] for s in SECTOR_ORDER}
    return jsonify({"ready": True, "as_of": c["as_of"], "window": c["window"], "benchmark": c["benchmark"],
                    "risk_free": c["risk_free"], "generated": c["generated"], "nav_date": universe_nav_date(c["universe"]) if c.get("universe") else c.get("nav_date"),
                    "top": c["ranked"][:TOP_N],
                    "by_sector": by, "sector_order": SECTOR_ORDER, "insufficient": c["insufficient"], "counts": c["counts"]})


@rebalancer_bp.route("/api/search")
def api_search():
    ensure_fresh()
    c = _load_cache()
    uni = (c or {}).get("universe")
    if not uni:
        return jsonify({"results": [], "ready": False}), 202
    toks = [t for t in re.split(r"\s+", request.args.get("q", "").lower().strip()) if t][:6]
    if not toks or sum(len(t) for t in toks) < 3:
        return jsonify({"results": [], "ready": True})
    hits = []
    for code, s in uni.items():
        n = s["name"].lower()
        if all(t in n for t in toks):
            hits.append((0 if s["g"] else 1, len(n), code))
    hits.sort()
    return jsonify({"ready": True, "results": [
        {"code": code, "name": uni[code]["name"], "sector": uni[code]["s"], "nav": uni[code]["nav"],
         "nav_date": uni[code]["date"]} for _, _, code in hits[:15]]})


@rebalancer_bp.route("/api/rebalance", methods=["POST"])
def api_rebalance():
    if not access_check():
        return jsonify({"error": "Payment required."}), 402
    ensure_fresh()
    c = _load_cache()
    uni = (c or {}).get("universe")
    if not uni:
        return jsonify({"error": "Scheme data is still loading. Try again in a minute."}), 503
    j = request.get_json(silent=True) or {}
    try:
        hold, tgt = {}, {}
        hl, tl = j.get("holdings") or [], j.get("targets") or []
        if not isinstance(hl, list) or not isinstance(tl, list):
            raise ValueError("holdings and targets must be lists.")
        if not 1 <= len(hl) <= MAX_HOLDINGS:
            raise ValueError(f"List between 1 and {MAX_HOLDINGS} holdings.")
        if len(tl) > MAX_TARGETS:
            raise ValueError(f"At most {MAX_TARGETS} target funds.")
        for h in hl:
            code = str(h.get("code", ""))
            if code not in uni:
                raise ValueError(f"Unknown scheme code {code!r}.")
            if code in hold:
                raise ValueError(f"{uni[code]['name']} is listed twice.")
            hold[code] = _num(h.get("value"), 0.0, 1e11, "Holding value")
        for t in tl:
            code = str(t.get("code", ""))
            if code not in uni:
                raise ValueError(f"Unknown scheme code {code!r}.")
            if code in tgt:
                raise ValueError(f"{uni[code]['name']} has two target rows.")
            tgt[code] = _num(t.get("weight"), 0.0, 100.0, "Target weight")
        res = compute_rebalance(hold, tgt, uni,
                                new_cash=_num(j.get("new_cash", 0), 0.0, 1e11, "New cash"),
                                min_trade=_num(j.get("min_trade", 500), 0.0, 1e9, "Minimum trade"),
                                band_pct=_num(j.get("band_pct", 0.5), 0.0, 100.0, "Drift band"))
    except ValueError as e:
        return jsonify({"error": str(e)}), 400
    return jsonify(res)


@rebalancer_bp.route("/api/refresh", methods=["POST"])
def api_refresh():
    import hmac
    if not ADMIN_TOKEN:
        return jsonify({"error": "Not found"}), 404
    if not hmac.compare_digest(request.args.get("token", ""), ADMIN_TOKEN):
        return jsonify({"error": "Forbidden"}), 403
    threading.Thread(target=refresh, daemon=True).start()
    return jsonify({"started": True})


if __name__ == "__main__":
    if sys.argv[1:] == ["refresh"]:
        ran = refresh()
        print("skipped (another build is running)" if not ran else
              ("error: " + _STATE["error"] if _STATE["error"] else "ok " + CACHE_PATH))
    else:
        print("usage: python rebalancer.py refresh")
