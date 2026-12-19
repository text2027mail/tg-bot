#!/usr/bin/env python3
"""
Automatic BFilmy Box Office -> Telegram Channel Bot.
Fetches https://bfilmyapi.pages.dev/daily/data/YYYYMMDD/finalsummary.json,
merges languages, formats, punctuation variants, and single/double typos,
tracks hourly snapshots in logs/YYYYMMDD.json, and posts or edits Telegram updates.

Run locally:
    python bot.py --dry-run
    python bot.py --date 20261219 --dry-run
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import sys
import time
import unicodedata
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

import requests

ROOT = Path(__file__).resolve().parent
CONFIG_PATH = ROOT / "config.json"
LOGS_DIR = ROOT / "logs"
STATE_DIR = ROOT / "state"
MESSAGE_STATE_PATH = STATE_DIR / "message_ids.json"

IST = timezone(timedelta(hours=5, minutes=30))

MONTHS = [
    "January", "February", "March", "April", "May", "June",
    "July", "August", "September", "October", "November", "December",
]

LANGUAGE_NORMALIZATION = {
    "chattisgarhi": "Chhattisgarhi",
    "bhojpuri": "Bhojpuri",
    "bengali": "Bengali",
    "gujarati": "Gujarati",
    "hindi": "Hindi",
    "kannada": "Kannada",
    "malayalam": "Malayalam",
    "marathi": "Marathi",
    "odia": "Odia",
    "oriya": "Odia",
    "punjabi": "Punjabi",
    "tamil": "Tamil",
    "telugu": "Telugu",
    "english": "English",
    "tulu": "Tulu",
    "assamese": "Assamese",
}

DEFAULT_CONFIG: dict[str, Any] = {
    "source_url_template": "https://bfilmyapi.pages.dev/daily/data/{date}/finalsummary.json",
    "timezone": "Asia/Kolkata",
    "top_n_movies": 20,
    "min_gross_inr": 0,
    "merge_sensitivity": "balanced",
    "post_mode": "edit",
    "message_layout": "per_movie",
    "include_languages_line": True,
    "include_shows_unit": True,
    "include_zero_delta_text": True,
    "header_emoji": "",
    "use_bold_header": True,
    "skip_unchanged_updates": True,
    "only_languages": [],
    "ignored_titles": [],
    "manual_aliases": {},
}


def load_config() -> dict[str, Any]:
    config = dict(DEFAULT_CONFIG)
    if CONFIG_PATH.exists():
        loaded = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        config.update(loaded)
    return config


def make_slug(title: str) -> str:
    normalized = unicodedata.normalize("NFKD", title.lower())
    ascii_only = "".join(ch for ch in normalized if not unicodedata.combining(ch))
    return re.sub(r"[^a-z0-9]", "", ascii_only)


def levenshtein(a: str, b: str) -> int:
    if a == b:
        return 0
    if not a:
        return len(b)
    if not b:
        return len(a)
    prev = list(range(len(b) + 1))
    for i, ch_a in enumerate(a, start=1):
        curr = [i]
        for j, ch_b in enumerate(b, start=1):
            cost = 0 if ch_a == ch_b else 1
            curr.append(min(prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + cost))
        prev = curr
    return prev[-1]


def should_fuzzy_merge(slug_a: str, slug_b: str, sensitivity: str) -> bool:
    if slug_a == slug_b:
        return True
    if sensitivity == "strict":
        return False
    dist = levenshtein(slug_a, slug_b)
    min_len = min(len(slug_a), len(slug_b))
    max_len = max(len(slug_a), len(slug_b))
    similarity = 1.0 if max_len == 0 else (max_len - dist) / max_len

    if sensitivity == "balanced":
        if min_len >= 7 and dist <= 1:
            return True
        if min_len >= 14 and dist <= 2 and similarity >= 0.88:
            return True
        return False

    # aggressive
    if min_len >= 5 and dist <= 1:
        return True
    if min_len >= 10 and dist <= 2 and similarity >= 0.82:
        return True
    return False


def format_hour_12(hour_24: int) -> str:
    h = hour_24 % 24
    if h == 0:
        return "12 AM"
    if h < 12:
        return f"{h} AM"
    if h == 12:
        return "12 PM"
    return f"{h - 12} PM"


def format_display_date(date_key: str) -> str:
    if not re.fullmatch(r"\d{8}", date_key):
        return date_key
    year = int(date_key[0:4])
    month_idx = int(date_key[4:6]) - 1
    day = int(date_key[6:8])
    month_name = MONTHS[month_idx] if 0 <= month_idx < 12 else ""
    return f"{day} {month_name} {year}"


def parse_and_round_time(last_updated: str, fallback_date: str) -> dict[str, Any]:
    raw = (last_updated or "").strip()

    # Format: "2026-12-19 11:19 IST"
    m24 = re.search(r"(\d{4})-(\d{2})-(\d{2})[ T](\d{1,2})[:.](\d{2})", raw)
    if m24:
        date_key = f"{m24.group(1)}{m24.group(2)}{m24.group(3)}"
        hour = int(m24.group(4))
        minute = int(m24.group(5))
        rounded_hour = (hour + (1 if minute >= 30 else 0)) % 24
        return {
            "date_key": date_key,
            "display_date": format_display_date(date_key),
            "hour_24": rounded_hour,
            "hour_label": format_hour_12(rounded_hour),
            "raw": raw,
        }

    # Format: "12.29pm" / "12:31 PM"
    m12 = re.search(r"(\d{1,2})[:.](\d{2})\s*(am|pm)", raw, flags=re.IGNORECASE)
    if m12:
        hour = int(m12.group(1))
        minute = int(m12.group(2))
        mer = m12.group(3).lower()
        if mer == "pm" and hour < 12:
            hour += 12
        if mer == "am" and hour == 12:
            hour = 0
        rounded_hour = (hour + (1 if minute >= 30 else 0)) % 24
        return {
            "date_key": fallback_date,
            "display_date": format_display_date(fallback_date),
            "hour_24": rounded_hour,
            "hour_label": format_hour_12(rounded_hour),
            "raw": raw,
        }

    now_ist = datetime.now(IST)
    rounded_hour = (now_ist.hour + (1 if now_ist.minute >= 30 else 0)) % 24
    return {
        "date_key": fallback_date,
        "display_date": format_display_date(fallback_date),
        "hour_24": rounded_hour,
        "hour_label": format_hour_12(rounded_hour),
        "raw": raw,
    }


def parse_movie_key(key: str) -> tuple[str, str, str]:
    match = re.match(r"^(.*?)\s*\[([^\]]*)\]\s*$", key)
    if not match:
        return key.strip(), "Unknown", "Unknown"
    base_title = match.group(1).strip()
    parts = [p.strip() for p in match.group(2).split("|")]
    fmt = parts[0] if len(parts) > 0 and parts[0] else "2D"
    raw_lang = parts[1] if len(parts) > 1 and parts[1] else "Unknown"
    lang = LANGUAGE_NORMALIZATION.get(raw_lang.lower(), raw_lang)
    return base_title, fmt, lang


def merge_movies(
    raw_movies: dict[str, dict[str, Any]],
    sensitivity: str,
    manual_aliases: dict[str, str],
) -> list[dict[str, Any]]:
    alias_map = {
        make_slug(k): v.strip()
        for k, v in (manual_aliases or {}).items()
        if make_slug(k) and v.strip()
    }

    entries = []
    for key, stats in raw_movies.items():
        base_title, fmt, lang = parse_movie_key(key)
        entries.append({
            "key": key,
            "base_title": base_title,
            "slug": make_slug(base_title),
            "format": fmt,
            "language": lang,
            "gross": float(stats.get("gross") or 0),
            "sold": int(stats.get("sold") or 0),
            "shows": int(stats.get("shows") or 0),
            "total_seats": int(stats.get("totalSeats") or 0),
            "venues": int(stats.get("venues") or 0),
        })

    # Anchor each cluster on its highest-grossing title variant.
    entries.sort(key=lambda e: e["gross"], reverse=True)

    clusters: list[dict[str, Any]] = []
    by_slug: dict[str, dict[str, Any]] = {}

    for entry in entries:
        manual_target = alias_map.get(entry["slug"])
        eff_slug = make_slug(manual_target) if manual_target else entry["slug"]
        if not eff_slug:
            continue

        cluster = by_slug.get(eff_slug)
        if cluster is None and not manual_target and sensitivity != "strict":
            for existing in clusters:
                if should_fuzzy_merge(eff_slug, existing["id"], sensitivity):
                    cluster = existing
                    break

        if cluster is None:
            cluster = {
                "id": eff_slug,
                "manual_canonical": manual_target,
                "titles_gross": {},
                "gross": 0.0,
                "sold": 0,
                "shows": 0,
                "total_seats": 0,
                "venues": 0,
                "languages": set(),
                "formats": set(),
            }
            clusters.append(cluster)

        by_slug[eff_slug] = cluster
        if manual_target:
            cluster["manual_canonical"] = manual_target
        cluster["titles_gross"][entry["base_title"]] = (
            cluster["titles_gross"].get(entry["base_title"], 0.0) + entry["gross"]
        )
        cluster["gross"] += entry["gross"]
        cluster["sold"] += entry["sold"]
        cluster["shows"] += entry["shows"]
        cluster["total_seats"] += entry["total_seats"]
        cluster["venues"] = max(cluster["venues"], entry["venues"])
        if entry["language"] != "Unknown":
            cluster["languages"].add(entry["language"])
        if entry["format"] != "Unknown":
            cluster["formats"].add(entry["format"])

    result = []
    for c in clusters:
        if c["manual_canonical"]:
            display_name = c["manual_canonical"]
        else:
            display_name = sorted(
                c["titles_gross"].items(),
                key=lambda item: (-item[1], len(item[0])),
            )[0][0]
        result.append({
            "id": c["id"],
            "name": display_name,
            "gross": round(c["gross"], 2),
            "sold": c["sold"],
            "shows": c["shows"],
            "venues": c["venues"],
            "occupancy": round((c["sold"] / c["total_seats"]) * 100, 2) if c["total_seats"] > 0 else 0.0,
            "languages": sorted(c["languages"]),
            "formats": sorted(c["formats"]),
        })

    result.sort(key=lambda m: m["gross"], reverse=True)
    return result


def format_gross(amount: float, prefer_crores: bool = False) -> str:
    abs_val = abs(amount)
    sign = "-" if amount < 0 else ""
    if abs_val >= 1e7 or (prefer_crores and abs_val >= 1e4):
        return f"{sign}₹{abs_val / 1e7:.2f}CR"
    if abs_val >= 1e5:
        return f"{sign}₹{abs_val / 1e5:.2f}L"
    if abs_val >= 1e3:
        return f"{sign}₹{abs_val / 1e3:.1f}K"
    return f"{sign}₹{round(abs_val)}"


def format_tickets(sold: int) -> str:
    if sold >= 1e5:
        return f"{sold / 1e5:.2f}L Tix"
    if sold >= 1e3:
        return f"{sold / 1e3:.2f}K Tix"
    return f"{sold} Tix"


def load_daily_log(date_key: str) -> dict[str, Any]:
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    path = LOGS_DIR / f"{date_key}.json"
    if path.exists():
        return json.loads(path.read_text(encoding="utf-8"))
    return {"date": date_key, "snapshots": []}


def save_daily_log(date_key: str, log_data: dict[str, Any]) -> None:
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    path = LOGS_DIR / f"{date_key}.json"
    path.write_text(json.dumps(log_data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def snapshot_fingerprint(movies_map: dict[str, Any]) -> dict[str, list[Any]]:
    """Build a comparable fingerprint ignoring timestamps and formatting."""
    return {
        mid: [round(float(m.get("gross", 0)), 2), int(m.get("sold", 0)), int(m.get("shows", 0))]
        for mid, m in sorted(movies_map.items())
    }


def is_duplicate_snapshot(
    log_data: dict[str, Any],
    time_info: dict[str, Any],
    merged_movies: list[dict[str, Any]],
) -> tuple[bool, str]:
    snapshots: list[dict[str, Any]] = log_data.get("snapshots", [])
    if not snapshots:
        return False, ""

    raw_ts = (time_info.get("raw") or "").strip()
    if raw_ts and any((s.get("last_updated") or "").strip() == raw_ts for s in snapshots):
        return True, f"Feed timestamp '{raw_ts}' was already processed."

    latest = snapshots[-1]
    latest_fp = snapshot_fingerprint(latest.get("movies") or {})
    current_map = {
        m["id"]: {"gross": m["gross"], "sold": m["sold"], "shows": m["shows"]}
        for m in merged_movies
    }
    current_fp = snapshot_fingerprint(current_map)
    if current_fp == latest_fp:
        return True, f"All movie gross/tickets/shows are identical to the {latest.get('hour_label', 'previous')} log."

    return False, ""


def update_daily_log(
    log_data: dict[str, Any],
    time_info: dict[str, Any],
    merged_movies: list[dict[str, Any]],
) -> None:
    snapshot_movies = {
        m["id"]: {
            "name": m["name"],
            "gross": m["gross"],
            "sold": m["sold"],
            "shows": m["shows"],
            "languages": m["languages"],
        }
        for m in merged_movies
    }
    entry = {
        "hour_24": time_info["hour_24"],
        "hour_label": time_info["hour_label"],
        "last_updated": time_info["raw"],
        "movies": snapshot_movies,
    }

    snapshots: list[dict[str, Any]] = log_data.setdefault("snapshots", [])
    existing_idx = next(
        (i for i, s in enumerate(snapshots) if s.get("hour_24") == time_info["hour_24"]),
        None,
    )
    if existing_idx is not None:
        snapshots[existing_idx] = entry
    else:
        snapshots.append(entry)
    snapshots.sort(key=lambda s: int(s.get("hour_24", 0)))


def load_message_state() -> dict[str, Any]:
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    if MESSAGE_STATE_PATH.exists():
        return json.loads(MESSAGE_STATE_PATH.read_text(encoding="utf-8"))
    return {}


def save_message_state(state: dict[str, Any]) -> None:
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    MESSAGE_STATE_PATH.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")


def format_movie_message(
    movie: dict[str, Any],
    log_data: dict[str, Any],
    time_info: dict[str, Any],
    config: dict[str, Any],
) -> str:
    emoji = f"{config['header_emoji']} " if config.get("header_emoji") else ""
    header_plain = f"{emoji}{movie['name']} — {time_info['hour_label']} | {time_info['display_date']}"
    header = f"<b>{html.escape(header_plain)}</b>" if config.get("use_bold_header", True) else html.escape(header_plain)

    lines = [header]
    if config.get("include_languages_line", True) and movie["languages"]:
        lines.append(html.escape(" · ".join(movie["languages"])))
    lines.append("")

    prefer_crores = movie["gross"] >= 1e7
    prev_gross: float | None = None
    for snap in log_data.get("snapshots", []):
        m_snap = snap.get("movies", {}).get(movie["id"])
        if not m_snap:
            continue
        gross = float(m_snap["gross"])
        sold = int(m_snap["sold"])
        shows = int(m_snap["shows"])
        if prev_gross is None:
            delta_text = "+0 Gross" if config.get("include_zero_delta_text", True) else "+0"
        else:
            diff = gross - prev_gross
            if abs(diff) < 1:
                delta_text = "+0 Gross" if config.get("include_zero_delta_text", True) else "+0"
            elif diff > 0:
                delta_text = f"+{format_gross(diff, prefer_crores=prefer_crores)}"
            else:
                delta_text = format_gross(diff, prefer_crores=prefer_crores)

        shows_text = f"{shows} Shows" if config.get("include_shows_unit", True) else str(shows)
        line = f"{snap['hour_label']} — {format_gross(gross)} | {format_tickets(sold)} | {shows_text} | {delta_text}"
        lines.append(html.escape(line))
        prev_gross = gross

    return "\n".join(lines)[:4090]


def format_digest_message(
    movies: list[dict[str, Any]],
    time_info: dict[str, Any],
    config: dict[str, Any],
) -> str:
    emoji = f"{config['header_emoji']} " if config.get("header_emoji") else ""
    header_plain = f"{emoji}Box Office Update — {time_info['hour_label']} | {time_info['display_date']}"
    header = f"<b>{html.escape(header_plain)}</b>" if config.get("use_bold_header", True) else html.escape(header_plain)
    lines = [header, ""]
    for idx, movie in enumerate(movies, start=1):
        langs = f" ({'/'.join(movie['languages'])})" if config.get("include_languages_line", True) and movie["languages"] else ""
        lines.append(html.escape(f"{idx}. {movie['name']}{langs}"))
        lines.append(html.escape(f"   {format_gross(movie['gross'])} | {format_tickets(movie['sold'])} | {movie['shows']} Shows"))
    return "\n".join(lines)[:4090]


def telegram_request(token: str, method: str, payload: dict[str, Any]) -> dict[str, Any]:
    url = f"https://api.telegram.org/bot{token}/{method}"
    for attempt in range(3):
        resp = requests.post(url, json=payload, timeout=20)
        data = resp.json()
        if data.get("ok"):
            return data
        params = data.get("parameters") or {}
        if resp.status_code == 429 and params.get("retry_after"):
            wait_s = int(params["retry_after"]) + 1
            print(f"Rate limited by Telegram. Waiting {wait_s}s...")
            time.sleep(wait_s)
            continue
        desc = data.get("description", "Unknown Telegram API error")
        raise RuntimeError(f"Telegram {method} failed ({resp.status_code}): {desc}")
    raise RuntimeError(f"Telegram {method} failed after retries.")


def get_state_entry(state: dict[str, Any], state_key: str) -> dict[str, Any]:
    raw = state.get(state_key)
    if isinstance(raw, dict):
        return raw
    if isinstance(raw, int):
        return {"message_id": raw}
    return {}


def text_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def send_or_edit_message(
    token: str,
    chat_id: str,
    text: str,
    state_key: str,
    state: dict[str, Any],
    post_mode: str,
    stats_sig: list[Any],
    skip_unchanged: bool,
    force: bool,
) -> bool:
    prev = get_state_entry(state, state_key)
    msg_id = prev.get("message_id")
    digest = text_sha256(text)

    if skip_unchanged and not force and prev:
        if prev.get("stats_sig") == stats_sig:
            print(f"Skipped {state_key}: gross/tickets/shows unchanged since last post.")
            return False
        if prev.get("text_hash") == digest:
            print(f"Skipped {state_key}: formatted message is identical to last post.")
            return False

    if post_mode == "edit" and msg_id:
        try:
            telegram_request(token, "editMessageText", {
                "chat_id": chat_id,
                "message_id": msg_id,
                "text": text,
                "parse_mode": "HTML",
                "disable_web_page_preview": True,
            })
            state[state_key] = {
                "message_id": msg_id,
                "text_hash": digest,
                "stats_sig": stats_sig,
            }
            print(f"Edited message {msg_id} for {state_key}")
            return True
        except RuntimeError as err:
            if "message is not modified" in str(err).lower():
                state[state_key] = {
                    "message_id": msg_id,
                    "text_hash": digest,
                    "stats_sig": stats_sig,
                }
                print(f"Unchanged message {msg_id} for {state_key}, skipping.")
                return True
            print(f"Edit failed for {state_key} ({err}); posting a new message.")

    res = telegram_request(token, "sendMessage", {
        "chat_id": chat_id,
        "text": text,
        "parse_mode": "HTML",
        "disable_web_page_preview": True,
    })
    new_id = res.get("result", {}).get("message_id")
    if new_id:
        state[state_key] = {
            "message_id": new_id,
            "text_hash": digest,
            "stats_sig": stats_sig,
        }
    print(f"Sent new message {new_id} for {state_key}")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="BFilmy Box Office Telegram Bot")
    parser.add_argument("--date", default="", help="Date in YYYYMMDD format (defaults to today IST)")
    parser.add_argument("--dry-run", action="store_true", help="Print messages without sending to Telegram")
    parser.add_argument("--force", action="store_true", help="Send even if this rounded hour was already posted")
    args = parser.parse_args()

    config = load_config()
    date_key = args.date.strip() or datetime.now(IST).strftime("%Y%m%d")
    if not re.fullmatch(r"\d{8}", date_key):
        print(f"ERROR: Invalid date '{date_key}'. Expected YYYYMMDD.", file=sys.stderr)
        return 1

    url = config["source_url_template"].format(date=date_key)
    print(f"Fetching {url}")
    resp = requests.get(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (compatible; BFilmyTelegramBot/1.0)",
            "Accept": "application/json",
        },
        timeout=25,
    )
    if resp.status_code == 404:
        print(f"No data published yet for {date_key} (HTTP 404). Skipping.")
        return 0
    resp.raise_for_status()
    feed = resp.json()

    raw_movies = feed.get("movies") or {}
    if not raw_movies:
        print("Feed contains 0 movies. Skipping.")
        return 0

    time_info = parse_and_round_time(feed.get("last_updated", ""), date_key)
    print(f"last_updated='{time_info['raw']}' -> rounded to '{time_info['hour_label']}' | {time_info['display_date']}")

    merged = merge_movies(
        raw_movies=raw_movies,
        sensitivity=config.get("merge_sensitivity", "balanced"),
        manual_aliases=config.get("manual_aliases") or {},
    )
    print(f"Merged {len(raw_movies)} raw entries into {len(merged)} unique movies.")

    skip_unchanged = bool(config.get("skip_unchanged_updates", True))
    log_data = load_daily_log(date_key)

    if skip_unchanged and not args.force:
        is_dup, reason = is_duplicate_snapshot(log_data, time_info, merged)
        if is_dup:
            print(f"No new update: {reason} Skipping JSON save and Telegram post.")
            return 0

    update_daily_log(log_data, time_info, merged)

    min_gross = float(config.get("min_gross_inr", 0))
    ignored = {make_slug(t) for t in config.get("ignored_titles", []) if make_slug(t)}
    allowed_langs = {l.lower() for l in config.get("only_languages", [])}

    selected = []
    for m in merged:
        if m["id"] in ignored:
            continue
        if m["gross"] < min_gross:
            continue
        if allowed_langs and not any(l.lower() in allowed_langs for l in m["languages"]):
            continue
        selected.append(m)
        if len(selected) >= int(config.get("top_n_movies", 10)):
            break

    if not selected:
        print("No movies matched your filter criteria (min_gross_inr / only_languages).")
        return 0

    if args.dry_run:
        print("\n--- DRY RUN OUTPUT (no logs saved, nothing posted) ---")
        if config.get("message_layout") == "single_digest":
            print(format_digest_message(selected, time_info, config))
        else:
            for movie in selected:
                print(format_movie_message(movie, log_data, time_info, config))
                print("-" * 40)
        return 0

    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat_id = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat_id:
        print("ERROR: TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID must be set in GitHub Secrets.", file=sys.stderr)
        return 1

    save_daily_log(date_key, log_data)

    state = load_message_state()
    post_mode = config.get("post_mode", "edit")
    state_changed = False

    # Prune old date keys older than 7 days to keep state file small.
    cutoff = (datetime.now(IST) - timedelta(days=7)).strftime("%Y%m%d")
    pruned_state = {k: v for k, v in state.items() if k[:8] >= cutoff or not k[:8].isdigit()}
    if len(pruned_state) != len(state):
        state = pruned_state
        state_changed = True

    if config.get("message_layout") == "single_digest":
        text = format_digest_message(selected, time_info, config)
        state_key = f"{date_key}:digest"
        digest_sig = [[m["id"], round(m["gross"], 2), m["sold"], m["shows"]] for m in selected]
        if send_or_edit_message(token, chat_id, text, state_key, state, post_mode, digest_sig, skip_unchanged, args.force):
            state_changed = True
    else:
        selected_ids = {m["id"] for m in selected}
        movies_to_update = list(selected)

        # In edit mode, also keep any movie already posted earlier today updated
        # even if it slips slightly outside the Top N later in the day.
        if post_mode == "edit":
            prefix = f"{date_key}:"
            already_posted_ids = {
                k[len(prefix):]
                for k in state
                if k.startswith(prefix) and k[len(prefix):] != "digest"
            }
            for m in merged:
                if m["id"] in already_posted_ids and m["id"] not in selected_ids and m["id"] not in ignored:
                    movies_to_update.append(m)

        for movie in movies_to_update:
            text = format_movie_message(movie, log_data, time_info, config)
            state_key = f"{date_key}:{movie['id']}"
            movie_sig = [round(movie["gross"], 2), movie["sold"], movie["shows"]]
            sent = send_or_edit_message(token, chat_id, text, state_key, state, post_mode, movie_sig, skip_unchanged, args.force)
            if sent:
                state_changed = True
                time.sleep(1.1)

    if state_changed:
        save_message_state(state)
    print("Done!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
