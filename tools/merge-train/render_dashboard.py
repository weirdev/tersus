#!/usr/bin/env python3
"""Render a graphical, live Astryx-themed HTML dashboard for the Tersus Two-Track Merge Train."""

from __future__ import annotations

import html
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from zoneinfo import ZoneInfo

TRAIN_DIR = Path(os.environ.get("TERSUS_TRAIN_DIR", str(Path.home() / ".tersus-merge-train")))
SESSION_URL_TEMPLATE = os.environ.get("TERSUS_SESSION_URL_TEMPLATE", "").strip()
REPO = os.environ.get("TERSUS_GITHUB_REPO", "weirdev/tersus")
STATE_FILE = TRAIN_DIR / "state.json"
EVENTS_FILE = TRAIN_DIR / "events.jsonl"
DASHBOARD_HTML = TRAIN_DIR / "dashboard.html"
ET = ZoneInfo("America/New_York")


def parse_iso(ts: str | None) -> datetime | None:
    if not ts:
        return None
    try:
        return datetime.fromisoformat(ts.replace("Z", "+00:00"))
    except ValueError:
        return None


def _parse_deps(raw: Any) -> list[str]:
    if not raw:
        return []
    out: list[str] = []
    items = raw if isinstance(raw, (list, tuple, set)) else [raw]
    for entry in items:
        if entry is None:
            continue
        for part in re.split(r"[,\s]+", str(entry).strip()):
            part = part.strip()
            if part and part not in out:
                out.append(part)
    return out


def _pending_deps(item: dict[str, Any], merged_ids: set[str]) -> list[str]:
    return [d for d in _parse_deps(item.get("depends_on")) if d not in merged_ids]


def _fmt_deps_compact(deps: list[str], max_show: int = 2) -> str:
    if not deps:
        return ""
    if len(deps) <= max_show:
        return ", ".join(deps)
    return f"{', '.join(deps[:max_show])} +{len(deps) - max_show}"


def fmt_et(ts: str | None) -> str:
    dt = parse_iso(ts)
    if not dt:
        return "—"
    return dt.astimezone(ET).strftime("%b %d, %I:%M %p ET")


def fmt_age(ts: str | None, now: datetime) -> str:
    dt = parse_iso(ts)
    if not dt:
        return ""
    secs = max(0, int((now - dt).total_seconds()))
    if secs < 60:
        return f"{secs}s"
    mins = secs // 60
    if mins < 60:
        return f"{mins}m"
    hrs, rem = divmod(mins, 60)
    return f"{hrs}h {rem}m"


def fmt_dur_mins(start_ts: str | None, end_ts: str | None) -> float | None:
    s = parse_iso(start_ts)
    e = parse_iso(end_ts)
    if not s or not e or e < s:
        return None
    return (e - s).total_seconds() / 60.0


def esc(v: Any) -> str:
    return html.escape("" if v is None else str(v), quote=True)


def session_link(sid: str, label_html: str) -> str:
    """Wrap label_html in an anchor if TERSUS_SESSION_URL_TEMPLATE is configured."""
    if SESSION_URL_TEMPLATE and sid:
        url = SESSION_URL_TEMPLATE.format(session_id=sid)
        return f'<a href="{esc(url)}" target="_blank" rel="noopener">{label_html}</a>'
    return label_html


def load_events() -> list[dict[str, Any]]:
    if not EVENTS_FILE.exists():
        return []
    out = []
    for line in EVENTS_FILE.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            out.append(json.loads(line))
        except json.JSONDecodeError:
            pass
    return out


def fetch_active_poll(state: dict[str, Any], poll_json: dict[str, Any] | None = None) -> dict[str, Any] | None:
    if poll_json is not None:
        return poll_json
    if not state.get("active_item_id"):
        return None
    try:
        res = subprocess.run(
            [str(TRAIN_DIR / "train.py"), "poll-active", "--no-logs", "--no-trigger-codex"],
            check=True,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        return json.loads(res.stdout)
    except Exception:
        return None


THROUGHPUT_WINDOW = 10


def _overlap_seconds(
    start_ts: datetime,
    end_ts: datetime,
    downtime_spans: list[dict[str, Any]] | None,
) -> float:
    """Compute total merged overlap (in seconds) of downtime_spans with [start_ts, end_ts]."""
    if not downtime_spans or end_ts <= start_ts:
        return 0.0
    intervals: list[tuple[datetime, datetime]] = []
    for sp in downtime_spans:
        a = parse_iso(sp.get("start"))
        b = parse_iso(sp.get("end"))
        if not a or not b or b <= a:
            continue
        lo = max(a, start_ts)
        hi = min(b, end_ts)
        if hi > lo:
            intervals.append((lo, hi))
    if not intervals:
        return 0.0
    intervals.sort(key=lambda t: t[0])
    total = 0.0
    cur_lo, cur_hi = intervals[0]
    for lo, hi in intervals[1:]:
        if lo <= cur_hi:
            if hi > cur_hi:
                cur_hi = hi
        else:
            total += (cur_hi - cur_lo).total_seconds()
            cur_lo, cur_hi = lo, hi
    total += (cur_hi - cur_lo).total_seconds()
    return total


def compute_throughput(
    completed: list[dict[str, Any]],
    events: list[dict[str, Any]],
    downtime_spans: list[dict[str, Any]] | None = None,
    window: int = THROUGHPUT_WINDOW,
) -> dict[str, Any]:
    merged = [it for it in completed if it.get("status") == "merged" and parse_iso(it.get("merged_at"))]
    merged.sort(key=lambda it: parse_iso(it.get("merged_at")) or datetime.min.replace(tzinfo=timezone.utc))
    recent = merged[-window:] if window > 0 else merged

    ci_mins: list[float] = []
    for it in recent:
        pub_dt = parse_iso(it.get("published_at"))
        m_dt = parse_iso(it.get("merged_at"))
        if pub_dt and m_dt and m_dt >= pub_dt:
            excl_ci_s = _overlap_seconds(pub_dt, m_dt, downtime_spans)
            ci_mins.append(max(0.0, (m_dt - pub_dt).total_seconds() - excl_ci_s) / 60.0)

    rate_str = "—"
    downtime_mins = 0.0
    if len(recent) >= 2:
        end_ts = parse_iso(recent[-1].get("merged_at"))
        if len(merged) > len(recent):
            # Rolling window of the last `window` merges starts at the merge immediately preceding them.
            start_ts = parse_iso(merged[-len(recent) - 1].get("merged_at"))
        else:
            pub_times = [parse_iso(ev["ts"]) for ev in events if ev.get("kind") == "published" and parse_iso(ev["ts"])]
            start_ts = min(pub_times) if pub_times else parse_iso(recent[0].get("published_at"))
        if start_ts and end_ts:
            excluded_s = _overlap_seconds(start_ts, end_ts, downtime_spans)
            downtime_mins = excluded_s / 60.0
            active_h = max(0.0, (end_ts - start_ts).total_seconds() - excluded_s) / 3600.0
            if active_h > 0.05:
                rate_str = f"{len(recent) / active_h:.2f}/hr"

    avg_ci = f"{sum(ci_mins) / len(ci_mins):.0f}m" if ci_mins else "—"
    logical_merged = sum(int(it.get("logical_pr_count") or 1) for it in merged)
    logical_recent = sum(int(it.get("logical_pr_count") or 1) for it in recent)
    equiv_rate_str = rate_str
    if len(recent) >= 2 and start_ts and end_ts:
        excluded_s = _overlap_seconds(start_ts, end_ts, downtime_spans)
        active_h = max(0.0, (end_ts - start_ts).total_seconds() - excluded_s) / 3600.0
        if active_h > 0.05:
            equiv_rate_str = f"{logical_recent / active_h:.2f}/hr"
    return {
        "merged_count": len(merged),
        "logical_merged_count": logical_merged,
        "window_count": len(recent),
        "rate": rate_str,
        "equiv_rate": equiv_rate_str,
        "avg_ci": avg_ci,
        "downtime_mins": downtime_mins,
    }


def short_check_label(name: str) -> str:
    if name.startswith("Native tests ("):
        return "T" + name.split("(", 1)[1].split("/", 1)[0]
    if "integration" in name.lower():
        return "Int"
    if "compiler C1" in name:
        return "C1"
    if "frontend F1" in name:
        return "F1"
    if "emitter E1" in name:
        return "E1"
    if "fixpoint" in name.lower():
        return "Fix"
    if name == "CI":
        return "CI"
    return name[:5]


def check_sort_key(name: str) -> tuple[int, str]:
    if name.startswith("Native tests ("):
        num = int(name.split("(", 1)[1].split("/", 1)[0])
        return (0, f"{num:02d}")
    if "integration" in name.lower():
        return (1, name)
    if "compiler C1" in name:
        return (2, name)
    if "emitter E1" in name:
        return (3, name)
    if "frontend F1" in name:
        return (4, name)
    if "fixpoint" in name.lower():
        return (5, name)
    if name == "CI":
        return (6, name)
    return (9, name)


def compute_track1_slot_stats(
    item: dict[str, Any],
    completed: list[dict[str, Any]],
    events: list[dict[str, Any]],
) -> dict[str, int]:
    """Return how many times a Track 1 PR was sent back from CI and how many Track 1 merges occurred since it entered Track 1."""
    item_id = item.get("id")
    sent_back = sum(
        1
        for ev in events
        if ev.get("kind") == "yielded_active_gate" and ev.get("item_id") == item_id
    )
    promoted_dt = parse_iso(item.get("promoted_at"))
    merges_since = 0
    if promoted_dt is not None:
        for m in completed:
            if m.get("status") != "merged" or m.get("id") == item_id:
                continue
            mdt = parse_iso(m.get("merged_at"))
            if mdt is not None and mdt > promoted_dt:
                merges_since += 1
    return {"sent_back": sent_back, "merges_since": merges_since}


def _item_review_count(it: dict[str, Any]) -> int:
    revs_list = it.get("reviews")
    if isinstance(revs_list, list):
        return len(revs_list)
    if it.get("review_status") == "passed" and (it.get("review_summary") or "").strip():
        return 1
    return 0


def build_session_title_map(state: dict[str, Any]) -> dict[str, str]:
    """Resolve canonical human-readable title per session_id across state['session_titles'] and all items."""
    titles: dict[str, str] = {}
    latest_ts: dict[str, str] = {}
    for bucket in ("completed", "track2", "track1"):
        for it in state.get(bucket) or []:
            sid = (it.get("session_id") or "").strip()
            title = (it.get("session_title") or "").strip()
            ts = it.get("submitted_at") or ""
            if sid and title and (sid not in titles or ts >= latest_ts.get(sid, "")):
                titles[sid] = title
                latest_ts[sid] = ts
    # Canonical session_titles map takes precedence when populated.
    for sid, title in (state.get("session_titles") or {}).items():
        t = (title or "").strip()
        if sid and t:
            titles[sid] = t
    return titles


def compute_session_queues(state: dict[str, Any]) -> list[dict[str, Any]]:
    """Aggregate queued PRs (Track 1 + Track 2) per implementing session, sorted busiest first."""
    track1 = state.get("track1") or []
    track2 = state.get("track2") or []
    completed = state.get("completed") or []
    active_id = state.get("active_item_id")
    title_map = build_session_title_map(state)

    merged_by_sess: dict[str, int] = {}
    for it in completed:
        if it.get("status") == "merged" and it.get("session_id"):
            sid = it["session_id"]
            merged_by_sess[sid] = merged_by_sess.get(sid, 0) + 1

    groups: dict[str, dict[str, Any]] = {}

    def ensure(sid: str) -> dict[str, Any]:
        g = groups.get(sid)
        if g is None:
            g = {
                "session_id": sid,
                "session_title": title_map.get(sid, ""),
                "_latest_ts": "",
                "track1": [],
                "track2_ready": [],
                "track2_pending": [],
                "merged_count": merged_by_sess.get(sid, 0),
            }
            groups[sid] = g
        return g

    def maybe_title(g: dict[str, Any], it: dict[str, Any]) -> None:
        if g["session_title"]:
            return
        title = (it.get("session_title") or "").strip()
        ts = it.get("submitted_at") or ""
        if title and (not g["session_title"] or ts >= g["_latest_ts"]):
            g["session_title"] = title
            g["_latest_ts"] = ts

    for slot_idx, it in enumerate(track1, start=1):
        sid = it.get("session_id") or "unknown"
        g = ensure(sid)
        maybe_title(g, it)
        g["track1"].append(
            {
                "id": it["id"],
                "branch": it.get("branch") or "",
                "slot": slot_idx,
                "is_active": it["id"] == active_id,
                "status": it.get("status") or "",
                "pr_number": it.get("pr_number"),
            }
        )

    for pos, it in enumerate(track2, start=1):
        sid = it.get("session_id") or "unknown"
        g = ensure(sid)
        maybe_title(g, it)
        rev = it.get("review_status", "passed")
        rc = _item_review_count(it)
        held = bool(it.get("hold_merge"))
        entry = {
            "id": it["id"],
            "branch": it.get("branch") or "",
            "pos": pos,
            "depends_on": it.get("depends_on"),
            "review_status": rev,
            "review_count": rc,
            "hold_merge": held,
        }
        if rev == "passed" and rc >= 2 and not held:
            g["track2_ready"].append(entry)
        else:
            g["track2_pending"].append(entry)

    rows: list[dict[str, Any]] = []
    for g in groups.values():
        t1_n = len(g["track1"])
        t2_r = len(g["track2_ready"])
        t2_p = len(g["track2_pending"])
        total = t1_n + t2_r + t2_p
        rows.append(
            {
                "session_id": g["session_id"],
                "session_title": g["session_title"] or g["session_id"][:8],
                "track1": g["track1"],
                "track2_ready": g["track2_ready"],
                "track2_pending": g["track2_pending"],
                "track1_count": t1_n,
                "track2_ready_count": t2_r,
                "track2_pending_count": t2_p,
                "track2_count": t2_r + t2_p,
                "total_queued": total,
                "merged_count": g["merged_count"],
            }
        )

    rows.sort(
        key=lambda r: (
            -r["total_queued"],
            -r["track1_count"],
            -r["track2_ready_count"],
            -r["merged_count"],
            r["session_id"],
        )
    )
    return rows


def render_session_queues_html(state: dict[str, Any]) -> str:
    """Render a graphical per-session breakdown of queued PRs (Track 1 + Track 2)."""
    rows = compute_session_queues(state)
    if not rows:
        return '<p class="muted small">No PRs currently queued across implementing sessions.</p>'

    max_total = max(r["total_queued"] for r in rows) or 1
    out: list[str] = [
        '<div class="sess-legend">'
        '<span><i class="sess-dot sess-seg-t1"></i>Track 1</span>'
        '<span><i class="sess-dot sess-seg-t2r"></i>Track 2 (2/2 reviewed)</span>'
        '<span><i class="sess-dot sess-seg-t2p"></i>Track 2 (pending / held)</span>'
        '</div>',
        '<div class="sess-list">',
    ]
    for r in rows:
        sid = r["session_id"]
        t1_pct = (r["track1_count"] / max_total) * 100.0
        t2r_pct = (r["track2_ready_count"] / max_total) * 100.0
        t2p_pct = (r["track2_pending_count"] / max_total) * 100.0

        segs: list[str] = []
        if r["track1_count"]:
            segs.append(
                f'<span class="sess-seg sess-seg-t1" style="width:{t1_pct:.2f}%" '
                f'title="Track 1: {r["track1_count"]}"></span>'
            )
        if r["track2_ready_count"]:
            segs.append(
                f'<span class="sess-seg sess-seg-t2r" style="width:{t2r_pct:.2f}%" '
                f'title="Track 2 reviewed (2/2): {r["track2_ready_count"]}"></span>'
            )
        if r["track2_pending_count"]:
            segs.append(
                f'<span class="sess-seg sess-seg-t2p" style="width:{t2p_pct:.2f}%" '
                f'title="Track 2 pending/held: {r["track2_pending_count"]}"></span>'
            )

        chips: list[str] = []
        for it in r["track1"]:
            pr_s = f" #{it['pr_number']}" if it.get("pr_number") else ""
            cls = "sess-chip sess-chip-t1-act" if it["is_active"] else "sess-chip sess-chip-t1"
            chips.append(
                f'<span class="{cls}" title="Track 1 Slot {it["slot"]} · {esc(it["status"])}">'
                f'S{it["slot"]} {esc(it["id"])}{esc(pr_s)} · {esc(it["branch"])}</span>'
            )
        for it in r["track2_ready"]:
            deps = _parse_deps(it.get("depends_on"))
            dep_s = f" ⛓{','.join(deps)}" if deps else ""
            chips.append(
                f'<span class="sess-chip sess-chip-t2r" title="Track 2 #{it["pos"]} · 2/2 reviewed">'
                f'#{it["pos"]} {esc(it["id"])} · {esc(it["branch"])}{esc(dep_s)}</span>'
            )
        for it in r["track2_pending"]:
            deps = _parse_deps(it.get("depends_on"))
            dep_s = f" ⛓{','.join(deps)}" if deps else ""
            if it.get("hold_merge"):
                chips.append(
                    f'<span class="sess-chip sess-chip-t2p" title="Track 2 #{it["pos"]} · held from Track 1 (hold_merge)">'
                    f'#{it["pos"]} {esc(it["id"])} · {esc(it["branch"])} (HOLD){esc(dep_s)}</span>'
                )
            else:
                chips.append(
                    f'<span class="sess-chip sess-chip-t2p" title="Track 2 #{it["pos"]} · reviews {it["review_count"]}/2 ({esc(it["review_status"])})">'
                    f'#{it["pos"]} {esc(it["id"])} · {esc(it["branch"])} ({it["review_count"]}/2){esc(dep_s)}</span>'
                )

        counts_parts = []
        if r["track1_count"]:
            counts_parts.append(f'{r["track1_count"]} T1')
        if r["track2_ready_count"]:
            counts_parts.append(f'{r["track2_ready_count"]} T2')
        if r["track2_pending_count"]:
            counts_parts.append(f'{r["track2_pending_count"]} pend')
        counts_sub = " · ".join(counts_parts)
        landed_html = f'<span class="muted small">· {r["merged_count"]} landed</span>' if r["merged_count"] else ""
        sid_short = sid[:8]
        code_html = f'<code>{esc(sid_short)}</code>' if r["session_title"] != sid_short else ""

        out.append(
            f"""
            <div class="sess-row">
              <div class="sess-head">
                <div class="sess-name">
                  {session_link(sid, f"<strong>{esc(r['session_title'])}</strong>")}
                  {code_html}
                  {landed_html}
                </div>
                <div class="sess-total">
                  <strong>{r['total_queued']} queued</strong>
                  <span class="muted small">({esc(counts_sub)})</span>
                </div>
              </div>
              <div class="sess-bar-track">{''.join(segs)}</div>
              <div class="sess-chips">{''.join(chips)}</div>
            </div>
            """
        )
    out.append("</div>")
    return "\n".join(out)


def render_train_svg(
    state: dict[str, Any],
    active_poll: dict[str, Any] | None,
    now: datetime,
    events: list[dict[str, Any]] | None = None,
) -> str:
    """Build a crisp, responsive vector railway schematic of Track 2 -> Track 1 (3 lanes + spec arcs) -> CI Gate -> master."""
    track1 = state.get("track1") or []
    track2 = state.get("track2") or []
    completed = [it for it in (state.get("completed") or []) if it.get("status") == "merged"]
    events = events or []
    active_id = state.get("active_item_id")
    active_idx = next((i for i, it in enumerate(track1) if it["id"] == active_id), None)

    n_slots = max(5, len(track1))
    slot_step = 94
    slot_h = 84
    lane_ys = [94 + i * slot_step for i in range(n_slots)]
    W = 1160
    H = max(368, lane_ys[-1] + 62)

    parts: list[str] = [
        f'<svg class="train-svg" viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="Tersus Two-Track Merge Train Diagram">',
        """
        <defs>
          <marker id="arr-muted" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-muted" />
          </marker>
          <marker id="arr-accent" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-accent" />
          </marker>
          <marker id="arr-spec" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-spec" />
          </marker>
          <marker id="arr-ok" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-ok" />
          </marker>
        </defs>
        """,
        # Zone headers
        '<text x="16" y="24" class="svg-zone-title">TRACK 2 · FIFO YARD + TRACK 1.5</text>',
        f'<text x="16" y="40" class="svg-zone-sub">{len(track2)} waiting (unbounded)</text>',
        f'<text x="315" y="24" class="svg-zone-title">TRACK 1 · {n_slots} SESSION-DIVERSE SLOTS</text>',
        '<text x="315" y="40" class="svg-zone-sub">1 active CI · 2-deep spec pipeline · Codex precheck · master hedge</text>',
        '<text x="742" y="24" class="svg-zone-title">GITHUB CI GATE (1/1)</text>',
        '<text x="742" y="40" class="svg-zone-sub">Solo runner pool + Codex</text>',
        '<text x="995" y="24" class="svg-zone-title">MASTER</text>',
        f'<text x="995" y="40" class="svg-zone-sub">{esc((state.get("master_sha") or "—")[:12])}</text>',
        # Zone dividers
        f'<line x1="292" y1="14" x2="292" y2="{H - 14}" class="svg-divider" />',
        f'<line x1="720" y1="14" x2="720" y2="{H - 14}" class="svg-divider" />',
        f'<line x1="974" y1="14" x2="974" y2="{H - 14}" class="svg-divider" />',
    ]

    # --- Track 2 FIFO visual stack (show top 6 cars + overflow pill) ---
    merged_ids = {c["id"] for c in state.get("completed", []) if c.get("status") == "merged"}
    shown_t2 = track2[:6]
    parts.append('<line x1="26" y1="62" x2="26" y2="318" class="svg-rail-muted" />')
    for idx, it in enumerate(shown_t2):
        y = 58 + idx * 43
        pdeps = _pending_deps(it, merged_ids)
        car_cls = "svg-car-dep" if pdeps else "svg-car-ready"
        parts.append(f'<circle cx="26" cy="{y + 17}" r="4.5" class="svg-node-muted" />')
        parts.append(f'<line x1="30" y1="{y + 17}" x2="42" y2="{y + 17}" class="svg-rail-muted" />')
        parts.append(f'<rect x="42" y="{y}" width="232" height="34" rx="7" class="{car_cls}" />')
        parts.append(f'<text x="52" y="{y + 14}" class="svg-car-id">#{idx + 1} {esc(it["id"])}</text>')
        branch_lbl = it["branch"][:21] + ("…" if len(it["branch"]) > 21 else "")
        parts.append(f'<text x="112" y="{y + 14}" class="svg-car-branch">{esc(branch_lbl)}</text>')
        sub_lbl = f"waits on {_fmt_deps_compact(pdeps, max_show=2)}" if pdeps else (f"PR #{it['pr_number']}" if it.get("pr_number") else "ready to pop")
        sub_cls = "svg-car-dep-txt" if pdeps else "svg-car-sub"
        parts.append(f'<text x="52" y="{y + 28}" class="{sub_cls}">{esc(sub_lbl)}</text>')
        age = fmt_age(it.get("submitted_at"), now)
        if age:
            parts.append(f'<text x="266" y="{y + 28}" text-anchor="end" class="svg-car-sub">{esc(age)}</text>')

    if len(track2) > 6:
        parts.append(
            f'<rect x="42" y="316" width="232" height="20" rx="10" class="svg-pill-bg" />'
            f'<text x="158" y="330" text-anchor="middle" class="svg-car-sub">+{len(track2) - 6} more in Track 2 FIFO</text>'
        )

    # Track 2 -> Track 1 feeder curves
    for ly in lane_ys:
        parts.append(
            f'<path d="M 274 75 C 296 75, 294 {ly}, 314 {ly}" fill="none" class="svg-rail-muted" marker-end="url(#arr-muted)" />'
        )

    # --- Track 1: Express Lanes ---
    slot_x, slot_w = 316, 300
    for idx in range(n_slots):
        cy = lane_ys[idx]
        y = cy - slot_h // 2
        if idx < len(track1):
            it = track1[idx]
            is_act = it["id"] == active_id
            st = it.get("status") or ""
            spec_st = it.get("spec_status")
            pre_st = it.get("codex_precheck_status") if it.get("codex_precheck_sha") == it.get("head_sha") else None
            spec_hop = int(it.get("spec_hop") or 1)
            t1_stats = compute_track1_slot_stats(it, completed, events)
            sent_back = t1_stats["sent_back"]
            merges_since = t1_stats["merges_since"]
            if is_act:
                box_cls = "svg-slot-active"
                pill_cls, pill_txt = "svg-pill-accent", "ACTIVE CI"
            elif spec_st == "validated":
                box_cls = "svg-slot-ok"
                pill_cls, pill_txt = "svg-pill-ok", (f"HOP{spec_hop} READY" if spec_hop > 1 else "SPEC READY")
            elif spec_st == "rebasing":
                box_cls = "svg-slot-spec"
                pill_cls, pill_txt = "svg-pill-info", (f"HOP{spec_hop} SPEC" if spec_hop > 1 else "SPEC REBASING")
            elif st == "validated" and pre_st in ("clean", "waived_limit"):
                box_cls = "svg-slot-ok"
                pill_cls, pill_txt = "svg-pill-ok", "CODEX CLEAN"
            elif st == "validated" and pre_st == "pending":
                box_cls = "svg-slot-spec"
                pill_cls, pill_txt = "svg-pill-info", "CODEX PRECHK"
            elif st == "validated":
                box_cls = "svg-slot-ok"
                pill_cls, pill_txt = "svg-pill-ok", "VALIDATED"
            elif st == "needs_fix":
                box_cls = "svg-slot-err"
                pill_cls, pill_txt = "svg-pill-err", "NEEDS FIX"
            else:
                box_cls = "svg-slot-info"
                pill_cls, pill_txt = "svg-pill-info", st.upper().replace("_", " ")

            parts.append(f'<rect x="{slot_x}" y="{y}" width="{slot_w}" height="{slot_h}" rx="10" class="{box_cls}" />')
            # Slot label + status badge
            pr_s = f" · PR #{it['pr_number']}" if it.get("pr_number") else ""
            parts.append(f'<text x="{slot_x + 12}" y="{y + 19}" class="svg-slot-title">S{idx + 1}: {esc(it["id"])}{esc(pr_s)}</text>')
            parts.append(f'<rect x="{slot_x + slot_w - 104}" y="{y + 6}" width="94" height="18" rx="9" class="{pill_cls}" />')
            parts.append(f'<text x="{slot_x + slot_w - 57}" y="{y + 18}" text-anchor="middle" class="svg-pill-txt">{esc(pill_txt)}</text>')

            br = it["branch"][:34] + ("…" if len(it["branch"]) > 34 else "")
            parts.append(f'<text x="{slot_x + 12}" y="{y + 37}" class="svg-slot-branch">{esc(br)}</text>')

            base_s = (it.get("base_sha") or "—")[:8]
            head_s = (it.get("head_sha") or "—")[:8]
            extra = ""
            if spec_st:
                extra = f" · spec→{(it.get('spec_target_sha') or '')[:8]}"
            if it.get("master_backup"):
                extra += " · m-bkp"
            parts.append(f'<text x="{slot_x + 12}" y="{y + 53}" class="svg-slot-meta">base {esc(base_s)} · head {esc(head_s)}{esc(extra)}</text>')

            # Line 4: sent-back count & merges-since-Track-1 chips
            sb_cls = "svg-chip-err" if sent_back >= 3 else ("svg-chip-warn" if sent_back >= 1 else "svg-chip-muted")
            sb_txt_cls = "svg-chip-txt-err" if sent_back >= 3 else ("svg-chip-txt-warn" if sent_back >= 1 else "svg-chip-txt-muted")
            ms_cls = "svg-chip-warn" if merges_since >= 3 else "svg-chip-muted"
            ms_txt_cls = "svg-chip-txt-warn" if merges_since >= 3 else "svg-chip-txt-muted"
            ms_word = "merge" if merges_since == 1 else "merges"
            parts.append(f'<rect x="{slot_x + 12}" y="{y + 61}" width="118" height="17" rx="8.5" class="{sb_cls}" />')
            parts.append(f'<text x="{slot_x + 71}" y="{y + 73}" text-anchor="middle" class="{sb_txt_cls}">↩ {sent_back} sent back</text>')
            parts.append(f'<rect x="{slot_x + 136}" y="{y + 61}" width="152" height="17" rx="8.5" class="{ms_cls}" />')
            parts.append(f'<text x="{slot_x + 212}" y="{y + 73}" text-anchor="middle" class="{ms_txt_cls}">⤴ {merges_since} {ms_word} since T1</text>')

            # Rail out toward CI gate
            if is_act:
                parts.append(
                    f'<path d="M {slot_x + slot_w} {cy} C 670 {cy}, 675 194, 738 194" fill="none" class="svg-rail-active" marker-end="url(#arr-accent)" />'
                )
            elif active_idx is not None and spec_st in ("rebasing", "validated", "needs_rebase"):
                # Speculative curved arc pointing into the active slot!
                ay = lane_ys[active_idx]
                ctrl_x = slot_x + slot_w + (54 if abs(cy - ay) > 100 else 36)
                parts.append(
                    f'<path d="M {slot_x + slot_w} {cy} C {ctrl_x} {cy}, {ctrl_x} {ay}, {slot_x + slot_w + 4} {ay}" fill="none" class="svg-rail-spec" marker-end="url(#arr-spec)" />'
                )
                mid_y = (cy + ay) // 2
                parts.append(f'<text x="{ctrl_x + 4}" y="{mid_y + 3}" class="svg-spec-lbl">spec</text>')
            else:
                parts.append(
                    f'<path d="M {slot_x + slot_w} {cy} C 670 {cy}, 675 194, 738 194" fill="none" class="svg-rail-muted" stroke-dasharray="4 4" />'
                )
        else:
            parts.append(f'<rect x="{slot_x}" y="{y}" width="{slot_w}" height="{slot_h}" rx="10" class="svg-slot-empty" />')
            parts.append(f'<text x="{slot_x + 150}" y="{cy + 4}" text-anchor="middle" class="svg-car-sub">Slot {idx + 1} · Open</text>')

    # --- GitHub CI Gate Box (x=740..958, y=56..320) ---
    gx, gy, gw, gh = 740, 56, 218, 264
    parts.append(f'<rect x="{gx}" y="{gy}" width="{gw}" height="{gh}" rx="12" class="svg-gate-box" />')
    if active_id:
        act_item = track1[active_idx]
        ci_st = (active_poll or {}).get("ci_state") or act_item.get("last_ci_status") or "pending"
        cx_st = (active_poll or {}).get("codex_state") or act_item.get("last_codex_status") or "pending"
        counts = (active_poll or {}).get("ci_counts") or {}
        ok_n = counts.get("ok", 0)
        tot_n = counts.get("total", 0) or 12
        checks = sorted((active_poll or {}).get("checks") or [], key=lambda c: check_sort_key(c.get("name") or ""))

        parts.append(f'<text x="{gx + 14}" y="{gy + 24}" class="svg-slot-title">{esc(act_item["id"])} · PR #{esc(act_item.get("pr_number"))}</text>')
        parts.append(f'<text x="{gx + 14}" y="{gy + 41}" class="svg-car-sub">CI {ok_n}/{tot_n} ok · {esc(fmt_age(act_item.get("published_at"), now))} elapsed</text>')

        # Visual tile grid: 5 cols x 5 rows (supports up to 25 checks, e.g. 16 corpus shards + Int/C1/E1/F1/Fix/CI)
        if not checks:
            placeholder_names = [f"T{i}" for i in range(1, 9)] + ["Int", "C1", "E1", "F1"]
            checks = [{"name": n, "status": "QUEUED", "conclusion": ""} for n in placeholder_names]
        use_5col = len(checks) > 16
        cols = 5 if use_5col else 4
        max_tiles = 25 if use_5col else 16
        for ci_i, ck in enumerate(checks[:max_tiles]):
            col = ci_i % cols
            row = ci_i // cols
            if use_5col:
                tx = gx + 12 + col * 39
                ty = gy + 52 + row * 31
                tw, th, ty_txt = 35, 25, 16
            else:
                tx = gx + 14 + col * 49
                ty = gy + 54 + row * 34
                tw, th, ty_txt = 43, 26, 17
            concl = ck.get("conclusion") or ""
            st_c = ck.get("status") or ""
            if concl == "SUCCESS":
                tcls = "svg-tile-ok"
            elif concl in ("FAILURE", "TIMED_OUT", "ACTION_REQUIRED", "STARTUP_FAILURE"):
                tcls = "svg-tile-err"
            elif st_c == "IN_PROGRESS":
                tcls = "svg-tile-run"
            else:
                tcls = "svg-tile-pend"
            lbl = short_check_label(ck.get("name") or "?")
            parts.append(f'<rect x="{tx}" y="{ty}" width="{tw}" height="{th}" rx="5" class="{tcls}" />')
            parts.append(f'<text x="{tx + tw / 2}" y="{ty + ty_txt}" text-anchor="middle" class="svg-tile-txt">{esc(lbl)}</text>')

        # Codex gate bar at bottom of CI Gate
        cy_bar = gy + gh - 42
        cx_cls = "svg-pill-ok" if cx_st in ("clean", "waived_limit") else ("svg-pill-err" if cx_st == "findings" else "svg-pill-info")
        cx_txt = f"Codex Review: {cx_st.upper()}"
        parts.append(f'<rect x="{gx + 14}" y="{cy_bar}" width="{gw - 28}" height="28" rx="7" class="{cx_cls}" />')
        parts.append(f'<text x="{gx + gw // 2}" y="{cy_bar + 18}" text-anchor="middle" class="svg-pill-txt">{esc(cx_txt)}</text>')

        # Arrow to master
        arr_cls = "svg-rail-ok" if ci_st == "green" and cx_st in ("clean", "waived_limit") else "svg-rail-muted"
        arr_m = "url(#arr-ok)" if ci_st == "green" and cx_st in ("clean", "waived_limit") else "url(#arr-muted)"
        parts.append(f'<line x1="{gx + gw}" y1="194" x2="994" y2="194" class="{arr_cls}" marker-end="{arr_m}" />')
    else:
        parts.append(f'<text x="{gx + gw // 2}" y="168" text-anchor="middle" class="svg-slot-title">CI Gate Open</text>')
        parts.append(f'<text x="{gx + gw // 2}" y="188" text-anchor="middle" class="svg-car-sub">0/1 active · ready to publish</text>')

    # --- Master Mainline Commit Rail (x=996..1150) ---
    mx = 1012
    parts.append(f'<line x1="{mx}" y1="68" x2="{mx}" y2="314" class="svg-rail-ok" />')
    # Incoming slot at top
    if active_id:
        parts.append(f'<circle cx="{mx}" cy="84" r="8" class="svg-node-incoming" />')
        parts.append(f'<text x="{mx + 16}" y="82" class="svg-slot-meta">next: {esc(active_id)}</text>')
        parts.append(f'<text x="{mx + 16}" y="96" class="svg-car-sub">rebase-merge</text>')
    # Recent merged commits going downward
    recent_m = list(reversed(completed[-4:]))
    start_y = 136 if active_id else 92
    for mi, mit in enumerate(recent_m):
        my = start_y + mi * 54
        msha = (mit.get("merge_commit_sha") or "")[:8]
        is_head = mi == 0
        parts.append(f'<circle cx="{mx}" cy="{my}" r="{9 if is_head else 6.5}" class="{"svg-node-head" if is_head else "svg-node-ok"}" />')
        parts.append(f'<text x="{mx + 16}" y="{my - 3}" class="{"svg-slot-title" if is_head else "svg-car-id"}">{esc(msha)}</text>')
        parts.append(f'<text x="{mx + 16}" y="{my + 12}" class="svg-car-sub">#{esc(mit.get("pr_number"))} {esc(mit["id"])}</text>')
        if is_head:
            parts.append(f'<text x="{mx + 16}" y="{my + 25}" class="svg-head-tag">HEAD</text>')

    parts.append("</svg>")
    return "\n".join(parts)


def render_train_svg_mobile(
    state: dict[str, Any],
    active_poll: dict[str, Any] | None,
    now: datetime,
    events: list[dict[str, Any]] | None = None,
) -> str:
    """Vertical portrait SVG railway schematic for mobile screens (<=720px), zero horizontal scroll."""
    track1 = state.get("track1") or []
    track2 = state.get("track2") or []
    completed = [it for it in (state.get("completed") or []) if it.get("status") == "merged"]
    events = events or []
    active_id = state.get("active_item_id")
    active_idx = next((i for i, it in enumerate(track1) if it["id"] == active_id), None)

    W = 360
    y = 14
    parts: list[str] = [
        """
        <defs>
          <marker id="m-arr-ok" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-ok" />
          </marker>
          <marker id="m-arr-accent" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-accent" />
          </marker>
          <marker id="m-arr-spec" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-spec" />
          </marker>
          <marker id="m-arr-muted" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M 0 1 L 10 5 L 0 9 z" class="svg-arrow-muted" />
          </marker>
        </defs>
        """,
    ]

    # 1. MASTER MAINLINE (horizontal top bar showing last 3 merged commits -> HEAD)
    parts.append(f'<text x="12" y="{y + 10}" class="svg-zone-title">MASTER MAINLINE</text>')
    parts.append(f'<text x="348" y="{y + 10}" text-anchor="end" class="svg-zone-sub">{esc((state.get("master_sha") or "—")[:12])}</text>')
    y += 22
    parts.append(f'<rect x="10" y="{y}" width="340" height="54" rx="10" class="svg-gate-box" />')
    recent_m = completed[-3:]
    rail_y = y + 22
    parts.append(f'<line x1="34" y1="{rail_y}" x2="326" y2="{rail_y}" class="svg-rail-ok" />')
    if recent_m:
        xs = [54, 152, 250] if len(recent_m) == 3 else ([90, 230] if len(recent_m) == 2 else [180])
        for mi, mit in enumerate(recent_m):
            cx = xs[mi]
            is_head = mi == len(recent_m) - 1
            parts.append(f'<circle cx="{cx}" cy="{rail_y}" r="{8 if is_head else 6}" class="{"svg-node-head" if is_head else "svg-node-ok"}" />')
            parts.append(f'<text x="{cx}" y="{rail_y + 22}" text-anchor="middle" class="svg-car-sub">#{esc(mit.get("pr_number"))} {esc((mit.get("merge_commit_sha") or "")[:7])}</text>')
        if active_id:
            parts.append(f'<circle cx="322" cy="{rail_y}" r="7" class="svg-node-incoming" />')
            parts.append(f'<text x="322" y="{rail_y + 22}" text-anchor="middle" class="svg-car-sub">next</text>')
    y += 54

    # Up arrow from CI Gate -> Master
    parts.append(f'<line x1="180" y1="{y + 24}" x2="180" y2="{y + 4}" class="svg-rail-ok" marker-end="url(#m-arr-ok)" />')
    parts.append(f'<text x="190" y="{y + 18}" class="svg-car-sub">rebase-merge</text>')
    y += 28

    # 2. GITHUB CI GATE (1/1)
    parts.append(f'<text x="12" y="{y + 10}" class="svg-zone-title">GITHUB CI GATE (1/1)</text>')
    y += 18
    if active_id is not None and active_idx is not None:
        act_item = track1[active_idx]
        cx_st = (active_poll or {}).get("codex_state") or act_item.get("last_codex_status") or "pending"
        counts = (active_poll or {}).get("ci_counts") or {}
        ok_n = counts.get("ok", 0)
        tot_n = counts.get("total", 0) or 12
        checks = sorted((active_poll or {}).get("checks") or [], key=lambda c: check_sort_key(c.get("name") or ""))
        if not checks:
            checks = [{"name": n, "status": "QUEUED", "conclusion": ""} for n in ([f"T{i}" for i in range(1, 9)] + ["Int", "C1", "E1", "F1"])]
        rows_c = (min(len(checks), 24) + 5) // 6
        gh = 54 + rows_c * 32 + 38
        parts.append(f'<rect x="10" y="{y}" width="340" height="{gh}" rx="12" class="svg-slot-active" />')
        parts.append(f'<text x="22" y="{y + 22}" class="svg-slot-title">{esc(act_item["id"])} · PR #{esc(act_item.get("pr_number"))} ({ok_n}/{tot_n} ok)</text>')
        parts.append(f'<text x="338" y="{y + 22}" text-anchor="end" class="svg-car-sub">{esc(fmt_age(act_item.get("published_at"), now))}</text>')
        parts.append(f'<text x="22" y="{y + 39}" class="svg-slot-branch">{esc(act_item["branch"][:38])}</text>')
        # 6-col compact LED check tiles
        for ci_i, ck in enumerate(checks[:24]):
            col = ci_i % 6
            row = ci_i // 6
            tx = 20 + col * 54
            ty = y + 50 + row * 32
            concl = ck.get("conclusion") or ""
            st_c = ck.get("status") or ""
            if concl == "SUCCESS":
                tcls = "svg-tile-ok"
            elif concl in ("FAILURE", "TIMED_OUT", "ACTION_REQUIRED", "STARTUP_FAILURE"):
                tcls = "svg-tile-err"
            elif st_c == "IN_PROGRESS":
                tcls = "svg-tile-run"
            else:
                tcls = "svg-tile-pend"
            parts.append(f'<rect x="{tx}" y="{ty}" width="48" height="25" rx="5" class="{tcls}" />')
            parts.append(f'<text x="{tx + 24}" y="{ty + 16}" text-anchor="middle" class="svg-tile-txt">{esc(short_check_label(ck.get("name") or "?"))}</text>')
        cx_y = y + gh - 34
        cx_cls = "svg-pill-ok" if cx_st in ("clean", "waived_limit") else ("svg-pill-err" if cx_st == "findings" else "svg-pill-info")
        parts.append(f'<rect x="20" y="{cx_y}" width="320" height="24" rx="7" class="{cx_cls}" />')
        parts.append(f'<text x="180" y="{cx_y + 16}" text-anchor="middle" class="svg-pill-txt">Codex Review: {esc(cx_st.upper())}</text>')
        y += gh
    else:
        parts.append(f'<rect x="10" y="{y}" width="340" height="48" rx="12" class="svg-gate-box" />')
        parts.append(f'<text x="180" y="{y + 29}" text-anchor="middle" class="svg-slot-title">CI Gate Open (0/1)</text>')
        y += 48

    # Up arrow from Track 1 -> CI Gate
    parts.append(f'<line x1="180" y1="{y + 24}" x2="180" y2="{y + 4}" class="svg-rail-active" marker-end="url(#m-arr-accent)" />')
    parts.append(f'<text x="190" y="{y + 18}" class="svg-car-sub">first validated publishes</text>')
    y += 28

    # 3. TRACK 1 — EXPRESS SLOTS (with speculative arcs on right margin)
    m_slots = max(5, len(track1))
    parts.append(f'<text x="12" y="{y + 10}" class="svg-zone-title">TRACK 1 · {m_slots} SLOTS</text>')
    parts.append(f'<text x="348" y="{y + 10}" text-anchor="end" class="svg-spec-lbl">dashed = spec rebase</text>')
    y += 18
    slot_ys = [y + i * 92 for i in range(m_slots)]
    for idx in range(m_slots):
        sy = slot_ys[idx]
        if idx < len(track1):
            it = track1[idx]
            is_act = it["id"] == active_id
            st = it.get("status") or ""
            spec_st = it.get("spec_status")
            t1_stats = compute_track1_slot_stats(it, completed, events)
            sent_back = t1_stats["sent_back"]
            merges_since = t1_stats["merges_since"]
            if is_act:
                box_cls, pill_cls, pill_txt = "svg-slot-active", "svg-pill-accent", "ACTIVE CI"
            elif spec_st == "validated":
                box_cls, pill_cls, pill_txt = "svg-slot-ok", "svg-pill-ok", "SPEC READY"
            elif spec_st == "rebasing":
                box_cls, pill_cls, pill_txt = "svg-slot-spec", "svg-pill-info", "SPEC REBASE"
            elif st == "validated":
                box_cls, pill_cls, pill_txt = "svg-slot-ok", "svg-pill-ok", "VALIDATED"
            elif st == "needs_fix":
                box_cls, pill_cls, pill_txt = "svg-slot-err", "svg-pill-err", "NEEDS FIX"
            else:
                box_cls, pill_cls, pill_txt = "svg-slot-info", "svg-pill-info", st.upper().replace("_", " ")

            parts.append(f'<rect x="10" y="{sy}" width="314" height="82" rx="10" class="{box_cls}" />')
            pr_s = f" · #{it['pr_number']}" if it.get("pr_number") else ""
            parts.append(f'<text x="22" y="{sy + 19}" class="svg-slot-title">S{idx + 1}: {esc(it["id"])}{esc(pr_s)}</text>')
            parts.append(f'<rect x="226" y="{sy + 6}" width="88" height="18" rx="9" class="{pill_cls}" />')
            parts.append(f'<text x="270" y="{sy + 18}" text-anchor="middle" class="svg-pill-txt">{esc(pill_txt)}</text>')
            br = it["branch"][:34] + ("…" if len(it["branch"]) > 34 else "")
            parts.append(f'<text x="22" y="{sy + 36}" class="svg-slot-branch">{esc(br)}</text>')
            extra = f" · spec→{(it.get('spec_target_sha') or '')[:7]}" if spec_st else ""
            if it.get("master_backup"):
                extra += " · m-bkp"
            parts.append(f'<text x="22" y="{sy + 52}" class="svg-slot-meta">base {(it.get("base_sha") or "—")[:7]} · head {(it.get("head_sha") or "—")[:7]}{esc(extra)}</text>')

            sb_cls = "svg-chip-err" if sent_back >= 3 else ("svg-chip-warn" if sent_back >= 1 else "svg-chip-muted")
            sb_txt_cls = "svg-chip-txt-err" if sent_back >= 3 else ("svg-chip-txt-warn" if sent_back >= 1 else "svg-chip-txt-muted")
            ms_cls = "svg-chip-warn" if merges_since >= 3 else "svg-chip-muted"
            ms_txt_cls = "svg-chip-txt-warn" if merges_since >= 3 else "svg-chip-txt-muted"
            ms_word = "merge" if merges_since == 1 else "merges"
            parts.append(f'<rect x="22" y="{sy + 59}" width="122" height="17" rx="8.5" class="{sb_cls}" />')
            parts.append(f'<text x="83" y="{sy + 71}" text-anchor="middle" class="{sb_txt_cls}">↩ {sent_back} sent back</text>')
            parts.append(f'<rect x="150" y="{sy + 59}" width="162" height="17" rx="8.5" class="{ms_cls}" />')
            parts.append(f'<text x="231" y="{sy + 71}" text-anchor="middle" class="{ms_txt_cls}">⤴ {merges_since} {ms_word} since T1</text>')

            if not is_act and active_idx is not None and spec_st in ("rebasing", "validated", "needs_rebase"):
                ay = slot_ys[active_idx] + 41
                cy = sy + 41
                ctrl = 354 if abs(cy - ay) > 100 else 344
                parts.append(
                    f'<path d="M 324 {cy} C {ctrl} {cy}, {ctrl} {ay}, 326 {ay}" fill="none" class="svg-rail-spec" marker-end="url(#m-arr-spec)" />'
                )
        else:
            parts.append(f'<rect x="10" y="{sy}" width="314" height="82" rx="10" class="svg-slot-empty" />')
            parts.append(f'<text x="167" y="{sy + 45}" text-anchor="middle" class="svg-car-sub">Slot {idx + 1} · Open</text>')
    y = slot_ys[-1] + 82

    # Up arrow from Track 2 -> Track 1
    parts.append(f'<line x1="180" y1="{y + 24}" x2="180" y2="{y + 4}" class="svg-rail-muted" marker-end="url(#m-arr-muted)" />')
    parts.append(f'<text x="190" y="{y + 18}" class="svg-car-sub">FIFO pop ({len(track2)} waiting)</text>')
    y += 28

    # 4. TRACK 2 — TOP 4 CARS PREVIEW
    merged_ids = {c["id"] for c in state.get("completed", []) if c.get("status") == "merged"}
    parts.append(f'<text x="12" y="{y + 10}" class="svg-zone-title">TRACK 2 · FIFO QUEUE (TOP 4)</text>')
    y += 18
    for idx, it in enumerate(track2[:4]):
        pdeps = _pending_deps(it, merged_ids)
        car_cls = "svg-car-dep" if pdeps else "svg-car-ready"
        parts.append(f'<rect x="10" y="{y}" width="340" height="32" rx="7" class="{car_cls}" />')
        parts.append(f'<text x="20" y="{y + 20}" class="svg-car-id">#{idx + 1} {esc(it["id"])}</text>')
        br = it["branch"][:22] + ("…" if len(it["branch"]) > 22 else "")
        parts.append(f'<text x="86" y="{y + 20}" class="svg-car-branch">{esc(br)}</text>')
        badge = f"wait {pdeps[0]}" + (f"+{len(pdeps) - 1}" if len(pdeps) > 1 else "") if pdeps else "ready"
        bcls = "svg-car-dep-txt" if pdeps else "svg-car-sub"
        parts.append(f'<text x="340" y="{y + 20}" text-anchor="end" class="{bcls}">{esc(badge)}</text>')
        y += 38
    if len(track2) > 4:
        parts.append(f'<text x="180" y="{y + 10}" text-anchor="middle" class="svg-car-sub">+{len(track2) - 4} more in Track 2 table below</text>')
        y += 22

    H = y + 8
    header = f'<svg class="train-svg-mobile" viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="Tersus Two-Track Merge Train Mobile Diagram">'
    return "\n".join([header] + parts + ["</svg>"])


def render_cycle_chart_svg(
    state: dict[str, Any],
    events: list[dict[str, Any]],
    now: datetime,
) -> str:
    """Horizontal stacked waterfall chart of Rebase/Wait vs GitHub CI time per PR."""
    completed = [it for it in (state.get("completed") or []) if it.get("status") == "merged"]
    active_id = state.get("active_item_id")
    active_item = next((it for it in (state.get("track1") or []) if it["id"] == active_id), None)

    # Find master_advanced times so we can measure wait-before-publish vs CI wall time
    adv_times = [parse_iso(e["ts"]) for e in events if e.get("kind") == "master_advanced" and parse_iso(e["ts"])]

    bars: list[dict[str, Any]] = []
    prev_merge_dt = None
    for it in completed[-8:]:
        pub_dt = parse_iso(it.get("published_at"))
        mrg_dt = parse_iso(it.get("merged_at"))
        if not pub_dt or not mrg_dt:
            continue
        ci_m = max(1.0, (mrg_dt - pub_dt).total_seconds() / 60.0)
        wait_m = 0.0
        if prev_merge_dt and pub_dt > prev_merge_dt:
            wait_m = (pub_dt - prev_merge_dt).total_seconds() / 60.0
        bars.append(
            {
                "label": f"{it['id']} · #{it.get('pr_number')}",
                "branch": it["branch"],
                "wait_m": wait_m,
                "ci_m": ci_m,
                "in_progress": False,
            }
        )
        prev_merge_dt = mrg_dt

    if active_item and active_item.get("published_at"):
        pub_dt = parse_iso(active_item["published_at"])
        if pub_dt:
            ci_m = max(1.0, (now - pub_dt).total_seconds() / 60.0)
            wait_m = 0.0
            if prev_merge_dt and pub_dt > prev_merge_dt:
                wait_m = (pub_dt - prev_merge_dt).total_seconds() / 60.0
            bars.append(
                {
                    "label": f"{active_item['id']} · #{active_item.get('pr_number')} (live)",
                    "branch": active_item["branch"],
                    "wait_m": wait_m,
                    "ci_m": ci_m,
                    "in_progress": True,
                }
            )

    if not bars:
        return '<p class="muted small">Cycle timing chart will appear after the first PR publishes.</p>'

    max_total = max(60.0, max(b["wait_m"] + b["ci_m"] for b in bars) * 1.12)
    row_h = 34
    W = 640
    left_pad = 148
    right_pad = 72
    plot_w = W - left_pad - right_pad
    H = 38 + len(bars) * row_h + 24

    svg = [
        f'<svg class="chart-svg" viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg">',
        # Legend
        f'<rect x="{left_pad}" y="6" width="12" height="10" rx="2" class="svg-bar-wait" />',
        f'<text x="{left_pad + 17}" y="15" class="svg-car-sub">Rebase / Gap before CI</text>',
        f'<rect x="{left_pad + 165}" y="6" width="12" height="10" rx="2" class="svg-bar-ci" />',
        f'<text x="{left_pad + 182}" y="15" class="svg-car-sub">GitHub CI Wall Time</text>',
        f'<rect x="{left_pad + 318}" y="6" width="12" height="10" rx="2" class="svg-bar-live" />',
        f'<text x="{left_pad + 335}" y="15" class="svg-car-sub">In Progress</text>',
    ]

    # Grid lines every 20m
    step = 20 if max_total <= 120 else 30
    t = 0
    while t <= max_total:
        gx = left_pad + (t / max_total) * plot_w
        svg.append(f'<line x1="{gx:.1f}" y1="28" x2="{gx:.1f}" y2="{H - 18}" class="svg-grid" />')
        svg.append(f'<text x="{gx:.1f}" y="{H - 5}" text-anchor="middle" class="svg-car-sub">{t}m</text>')
        t += step

    for idx, b in enumerate(bars):
        y = 34 + idx * row_h
        w_wait = (b["wait_m"] / max_total) * plot_w
        w_ci = (b["ci_m"] / max_total) * plot_w
        svg.append(f'<text x="{left_pad - 10}" y="{y + 15}" text-anchor="end" class="svg-car-id">{esc(b["label"])}</text>')
        if w_wait > 1.0:
            svg.append(f'<rect x="{left_pad}" y="{y + 2}" width="{w_wait:.1f}" height="18" rx="3" class="svg-bar-wait" />')
        ci_cls = "svg-bar-live" if b["in_progress"] else "svg-bar-ci"
        svg.append(f'<rect x="{left_pad + w_wait:.1f}" y="{y + 2}" width="{max(3.0, w_ci):.1f}" height="18" rx="3" class="{ci_cls}" />')
        tot = b["wait_m"] + b["ci_m"]
        txt = f"{b['wait_m']:.0f}m + {b['ci_m']:.0f}m" if b["wait_m"] >= 1 else f"{b['ci_m']:.0f}m"
        svg.append(f'<text x="{left_pad + w_wait + max(3.0, w_ci) + 6:.1f}" y="{y + 15}" class="svg-car-sub">{esc(txt)}</text>')

    svg.append("</svg>")
    return "\n".join(svg)


def render_html(state: dict[str, Any], events: list[dict[str, Any]], active_poll: dict[str, Any] | None) -> str:
    now = datetime.now(timezone.utc)
    now_et = now.astimezone(ET).strftime("%b %d, %Y %I:%M:%S %p ET")
    now_utc = now.strftime("%H:%M:%S UTC")

    master_sha = state.get("master_sha") or ""
    master_short = master_sha[:12] if master_sha else "—"
    ts_pin = (state.get("master_tersus_pin") or "")[:12] or "—"
    rt_pin = (state.get("master_runtime_pin") or "")[:12] or "—"

    track1 = state.get("track1") or []
    track2 = state.get("track2") or []
    completed = state.get("completed") or []
    merged_items = [it for it in completed if it.get("status") == "merged"]
    active_id = state.get("active_item_id")
    active_item = next((it for it in track1 if it["id"] == active_id), None)
    stats = compute_throughput(completed, events, state.get("downtime_spans"))

    train_svg = render_train_svg(state, active_poll, now, events)
    train_svg_mobile = render_train_svg_mobile(state, active_poll, now, events)
    cycle_svg = render_cycle_chart_svg(state, events, now)
    session_queues = compute_session_queues(state)
    session_queues_html = render_session_queues_html(state)
    total_queued_all = len(track1) + len(track2)
    logical_queued_all = sum(int(it.get("logical_pr_count") or 1) for it in track1 + track2)
    folded_car_count = sum(1 for it in track1 + track2 if int(it.get("logical_pr_count") or 1) > 1)
    t1_slot_cap = max(5, len(track1))
    landed_headline = (
        f"{stats['logical_merged_count']} PRs landed"
        if stats["logical_merged_count"] > stats["merged_count"]
        else f"{stats['merged_count']} landed"
    )
    rate_detail = (
        f"{esc(stats['equiv_rate'])} pre-fold ({esc(stats['rate'])} merges)"
        if stats["equiv_rate"] != stats["rate"]
        else f"{esc(stats['equiv_rate'])} pre-fold"
    )
    merges_suffix = (
        f" · {stats['merged_count']} merges"
        if stats["logical_merged_count"] > stats["merged_count"]
        else ""
    )
    queue_sub = (
        f"Track 1 · Track 2 ({logical_queued_all} pre-fold PRs, {folded_car_count} folded cars)"
        if logical_queued_all > total_queued_all
        else "Track 1 slots · Track 2 FIFO"
    )

    # Interactive clickable check pills for active PR
    check_pills_html = ""
    if active_item and active_poll and active_poll.get("checks"):
        checks = sorted(active_poll["checks"], key=lambda c: check_sort_key(c.get("name") or ""))
        pills = []
        for ck in checks:
            concl = ck.get("conclusion") or ""
            st_c = ck.get("status") or ""
            if concl == "SUCCESS":
                cls = "ck-ok"
                icon = "✓"
            elif concl in ("FAILURE", "TIMED_OUT", "ACTION_REQUIRED", "STARTUP_FAILURE"):
                cls = "ck-err"
                icon = "✕"
            elif st_c == "IN_PROGRESS":
                cls = "ck-run"
                icon = "●"
            else:
                cls = "ck-pend"
                icon = "○"
            url = ck.get("url") or "#"
            pills.append(
                f'<a class="ck-pill {cls}" href="{esc(url)}" target="_blank" rel="noopener" title="{esc(ck.get("name"))}">{icon} {esc(short_check_label(ck.get("name") or ""))}</a>'
            )
        check_pills_html = f'<div class="ck-strip"><span class="muted small">Live checks (PR #{active_item.get("pr_number")}):</span> {"".join(pills)}</div>'

    # Track 2 table rows
    title_map = build_session_title_map(state)
    merged_ids = {c["id"] for c in state.get("completed", []) if c.get("status") == "merged"}
    t2_rows: list[str] = []
    for pos, it in enumerate(track2, start=1):
        pdeps = _pending_deps(it, merged_ids)
        dep_html = (
            f'<span class="badge badge-warn">waits on {esc(", ".join(pdeps))}</span>'
            if pdeps
            else '<span class="badge badge-ok">dep ready</span>'
        )
        rev = it.get("review_status", "passed")
        revs_list = it.get("reviews")
        if isinstance(revs_list, list):
            rc = len(revs_list)
        else:
            rc = 1 if (rev == "passed" and (it.get("review_summary") or "").strip()) else 0
        req_revs = 2
        if rev == "passed" and rc >= req_revs:
            rev_cls = "badge-ok"
            rev_lbl = f"{rc}/{req_revs} reviewed"
        elif rev == "in_progress":
            rev_cls = "badge-cyan"
            rev_lbl = f"reviewing ({rc}/{req_revs})"
        elif rev == "needs_edits":
            rev_cls = "badge-bad"
            rev_lbl = f"review edits ({rc}/{req_revs})"
        else:
            rev_cls = "badge-warn"
            rev_lbl = f"reviews {rc}/{req_revs}"
        hold_html = ' <span class="badge badge-warn">HOLD</span>' if it.get("hold_merge") else ""
        car_n = int(it.get("logical_pr_count") or 1)
        car_html = f' <span class="badge badge-cyan">{car_n} PRs</span>' if car_n > 1 else ""
        t15_html = ""
        if it.get("precheck_conflict"):
            t15_html = ' <span class="badge badge-bad">conflict</span>'
        elif (it.get("precheck_merges_behind") or 0) >= 12:
            t15_html = f' <span class="badge badge-warn">-{it["precheck_merges_behind"]}m</span>'
        gate_html = f'{dep_html} <span class="badge {rev_cls}">{rev_lbl}</span>{car_html}{t15_html}{hold_html}'
        pr_n = it.get("pr_number")
        pr_html = f'<a href="https://github.com/{REPO}/pull/{pr_n}" target="_blank" rel="noopener">#{pr_n}</a>' if pr_n else "—"
        t2_rows.append(
            f"""
            <tr>
              <td class="num" data-label="Pos">#{pos}</td>
              <td data-label="ID"><strong>{esc(it['id'])}</strong></td>
              <td data-label="Branch"><code>{esc(it['branch'])}</code></td>
              <td data-label="PR">{pr_html}</td>
              <td data-label="Gate">{gate_html}</td>
              <td class="title-col" data-label="Title">
                <div>{esc(it.get('title', ''))}</div>
                {f'<div class="muted small">{esc((it.get("validated_summary") or "")[:140])}</div>' if it.get('validated_summary') else ''}
              </td>
              <td data-label="Session">{session_link(it['session_id'], esc(title_map.get(it['session_id']) or it.get('session_title') or it['session_id'][:8]))}</td>
              <td class="nowrap muted small" data-label="Queued">{esc(fmt_age(it.get('submitted_at'), now))} ago</td>
              <td class="agent-only" data-label="Action">
                <button type="button" class="chip-btn" data-prompt="Move {esc(it['id'])} to the head of the track 2 queue" title="Inserts 'Move {esc(it['id'])} to the head of the track 2 queue' into chat composer (press Send to run)">Prioritize #1</button>
              </td>
            </tr>
            """
        )
    if not t2_rows:
        t2_rows.append('<tr><td colspan="9" class="muted center">Track 2 queue is empty.</td></tr>')

    # Recent events
    interesting_kinds = {
        "merged", "published", "yielded_active_gate", "speculative_cache_ready",
        "speculative_reparented", "spec_validated", "validated", "promoted",
        "enqueued", "prioritized", "master_advanced", "review_updated",
    }
    recent_ev = [e for e in events if e.get("kind") in interesting_kinds][-12:]
    ev_rows: list[str] = []
    for ev in reversed(recent_ev):
        kind = ev.get("kind", "")
        iid = ev.get("item_id") or ev.get("active_item_id") or ""
        detail = ""
        if kind == "merged":
            detail = f"PR #{ev.get('pr_number')} ({ev.get('branch')}) → {(ev.get('merge_commit_sha') or '')[:12]}"
        elif kind == "published":
            detail = f"PR #{ev.get('pr_number')} ({ev.get('branch')}) @ {(ev.get('head_sha') or '')[:8]}"
        elif kind == "yielded_active_gate":
            detail = f"PR #{ev.get('pr_number')} yielded ({ev.get('reason')})"
        elif kind == "speculative_cache_ready":
            detail = f"head {(ev.get('head_sha') or '')[:8]} armed {ev.get('armed')}"
        elif kind == "speculative_reparented":
            detail = f"{ev.get('branch')} reparented {(ev.get('old_base') or '')[:8]} → {(ev.get('new_master') or '')[:8]}"
        elif kind == "master_advanced":
            detail = f"{(ev.get('prev_sha') or 'init')[:8]} → {(ev.get('new_sha') or '')[:8]}"
        elif kind == "validated":
            detail = f"base {(ev.get('base_sha') or '')[:8]} head {(ev.get('head_sha') or '')[:8]}"
        elif kind == "spec_validated":
            detail = f"onto {(ev.get('onto') or '')[:8]} head {(ev.get('spec_head') or '')[:8]}"
        elif kind == "promoted":
            detail = f"{ev.get('branch')} → Slot {ev.get('slot')}"
        elif kind == "review_updated":
            detail = f"{ev.get('branch')} review={ev.get('review_status')}"
        elif kind == "enqueued":
            detail = f"{ev.get('branch')} → Track 2"
        elif kind == "prioritized":
            detail = f"#{ev.get('prev_pos')} → #1 in Track 2"
        ev_rows.append(
            f'<li><span class="ev-time">{esc(fmt_et(ev.get("ts")))}</span>'
            f'<span class="badge badge-muted">{esc(kind)}</span> '
            f'{f"<strong>{esc(iid)}</strong> " if iid else ""}'
            f'<span>{esc(detail)}</span></li>'
        )

    return f"""<!DOCTYPE html>
<html lang="en" data-astryx-theme="neutral">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>Tersus Two-Track Merge Train</title>
  <style>
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      padding: 18px 22px 36px;
      background: var(--color-background-body);
      color: var(--color-text-primary);
      font-family: var(--font-family-body);
      font-size: 13.5px;
      line-height: 1.45;
    }}
    a {{ color: var(--color-text-accent); text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    code {{
      font-family: var(--font-family-code);
      font-size: 0.88em;
      padding: 1px 5px;
      border-radius: var(--radius-xs);
      border: 1px solid var(--color-border);
      background: var(--color-background-body);
    }}
    .wrap {{ max-width: 1260px; margin: 0 auto; display: flex; flex-direction: column; gap: 16px; }}
    .topbar {{
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: baseline; gap: 10px;
      border-bottom: 1px solid var(--color-border); padding-bottom: 10px;
    }}
    .topbar h1 {{ margin: 0; font-size: 20px; font-weight: 650; letter-spacing: -0.015em; }}
    .topbar-meta {{ color: var(--color-text-secondary); font-size: 12px; display: flex; gap: 12px; flex-wrap: wrap; align-items: center; }}
    .card {{
      background: var(--color-background-card);
      border: 1px solid var(--color-border);
      border-radius: var(--radius-md);
      padding: 14px 16px;
    }}
    .kpis {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(175px, 1fr)); gap: 10px; }}
    .kpi-label {{ font-size: 11px; text-transform: uppercase; letter-spacing: 0.05em; color: var(--color-text-secondary); font-weight: 600; }}
    .kpi-val {{ font-size: 21px; font-weight: 650; margin-top: 2px; }}
    .kpi-sub {{ font-size: 11.5px; color: var(--color-text-secondary); margin-top: 2px; }}
    .section-title {{
      margin: 0 0 10px; font-size: 13.5px; font-weight: 650;
      display: flex; justify-content: space-between; align-items: center;
    }}
    .diagram-card {{ padding: 14px 14px 10px; overflow-x: auto; }}
    .train-svg {{ width: 100%; min-width: 820px; height: auto; display: block; }}
    .train-svg-mobile {{ display: none; width: 100%; height: auto; }}
    .chart-svg {{ width: 100%; height: auto; display: block; }}

    @media (max-width: 720px) {{
      body {{ padding: 12px 10px 28px; font-size: 13px; }}
      .wrap {{ gap: 12px; }}
      .topbar h1 {{ font-size: 17px; }}
      .card {{ padding: 12px; }}
      .diagram-card {{ padding: 10px 8px; overflow-x: visible; }}
      .kpis {{ grid-template-columns: repeat(2, 1fr); gap: 8px; }}
      .kpi-val {{ font-size: 17px; }}
      .train-svg {{ display: none; }}
      .train-svg-mobile {{ display: block; }}
      .section-title {{ flex-direction: column; align-items: flex-start; gap: 3px; }}
      .ev-time {{ min-width: 0; }}
      .t2-table thead {{ display: none; }}
      .t2-table, .t2-table tbody, .t2-table tr, .t2-table td {{ display: block; width: 100%; }}
      .t2-table tr {{
        border: 1px solid var(--color-border);
        border-radius: var(--radius-sm);
        padding: 8px 10px;
        margin-bottom: 8px;
        background: var(--color-background-body);
      }}
      .t2-table td {{
        border-bottom: none;
        padding: 2px 0;
        display: flex;
        justify-content: space-between;
        gap: 8px;
        text-align: right;
      }}
      .t2-table td::before {{
        content: attr(data-label);
        font-size: 11px;
        font-weight: 600;
        color: var(--color-text-secondary);
        text-transform: uppercase;
        flex-shrink: 0;
      }}
      .t2-table td.title-col {{
        display: block;
        text-align: left;
        max-width: none;
        margin-top: 4px;
        padding-top: 4px;
        border-top: 1px dashed var(--color-border);
      }}
      .t2-table td.title-col::before {{ display: none; }}
      .t2-table td.num {{ width: auto; }}
      body.has-agent .t2-table td.agent-only {{ display: flex; margin-top: 6px; }}
    }}

    /* SVG palette keyed on light/dark theme */
    .svg-zone-title {{ font-size: 11px; font-weight: 700; letter-spacing: 0.06em; fill: var(--color-text-secondary); }}
    .svg-zone-sub {{ font-size: 11px; fill: var(--color-text-secondary); opacity: 0.85; }}
    .svg-divider {{ stroke: var(--color-border); stroke-width: 1; stroke-dasharray: 3 4; }}
    .svg-rail-muted {{ stroke: var(--color-border); stroke-width: 2; }}
    .svg-rail-active {{ stroke: var(--color-text-accent); stroke-width: 3; }}
    .svg-arrow-muted {{ fill: var(--color-border); }}
    .svg-arrow-accent {{ fill: var(--color-text-accent); }}
    .svg-node-muted {{ fill: var(--color-border); }}
    .svg-car-id {{ font-size: 11.5px; font-weight: 650; fill: var(--color-text-primary); }}
    .svg-car-branch {{ font-size: 11px; font-family: var(--font-family-code); fill: var(--color-text-secondary); }}
    .svg-car-sub {{ font-size: 10.5px; fill: var(--color-text-secondary); }}
    .svg-slot-title {{ font-size: 12.5px; font-weight: 700; fill: var(--color-text-primary); }}
    .svg-slot-branch {{ font-size: 11.5px; font-family: var(--font-family-code); fill: var(--color-text-primary); opacity: 0.9; }}
    .svg-slot-meta {{ font-size: 10.5px; font-family: var(--font-family-code); fill: var(--color-text-secondary); }}
    .svg-pill-txt {{ font-size: 9.5px; font-weight: 700; letter-spacing: 0.03em; }}
    .svg-tile-txt {{ font-size: 10px; font-weight: 700; font-family: var(--font-family-code); }}
    .svg-gate-box {{ fill: var(--color-background-body); stroke: var(--color-border); stroke-width: 1.5; }}
    .svg-slot-empty {{ fill: var(--color-background-body); stroke: var(--color-border); stroke-width: 1.5; stroke-dasharray: 5 5; }}
    .svg-pill-bg {{ fill: var(--color-background-body); stroke: var(--color-border); stroke-width: 1; }}
    .svg-grid {{ stroke: var(--color-border); stroke-width: 1; stroke-dasharray: 2 3; }}

    [data-theme="light"] .svg-car-ready {{ fill: #f6f8fa; stroke: #8cc8a0; stroke-width: 1.2; }}
    [data-theme="dark"] .svg-car-ready {{ fill: #161d24; stroke: #2c6e46; stroke-width: 1.2; }}
    [data-theme="light"] .svg-car-dep {{ fill: #fffaf0; stroke: #dfb75c; stroke-width: 1.2; }}
    [data-theme="dark"] .svg-car-dep {{ fill: #251e10; stroke: #7b5a1b; stroke-width: 1.2; }}
    [data-theme="light"] .svg-car-dep-txt {{ font-size: 10.5px; fill: #8a5300; font-weight: 600; }}
    [data-theme="dark"] .svg-car-dep-txt {{ font-size: 10.5px; fill: #f6c967; font-weight: 600; }}

    [data-theme="light"] .svg-slot-active {{ fill: #eef5ff; stroke: #1a66d2; stroke-width: 2.2; }}
    [data-theme="dark"] .svg-slot-active {{ fill: #10243d; stroke: #58a6ff; stroke-width: 2.2; }}
    [data-theme="light"] .svg-slot-ok {{ fill: #eefaf2; stroke: #2da44e; stroke-width: 1.8; }}
    [data-theme="dark"] .svg-slot-ok {{ fill: #10291b; stroke: #3fb950; stroke-width: 1.8; }}
    [data-theme="light"] .svg-slot-spec {{ fill: #f4f0ff; stroke: #8250df; stroke-width: 1.8; }}
    [data-theme="dark"] .svg-slot-spec {{ fill: #211836; stroke: #a371f7; stroke-width: 1.8; }}
    [data-theme="light"] .svg-slot-info {{ fill: #f5f8fc; stroke: #5c8ed6; stroke-width: 1.5; }}
    [data-theme="dark"] .svg-slot-info {{ fill: #141f2e; stroke: #3b6ea5; stroke-width: 1.5; }}
    [data-theme="light"] .svg-slot-err {{ fill: #fff1f0; stroke: #cf222e; stroke-width: 1.8; }}
    [data-theme="dark"] .svg-slot-err {{ fill: #331417; stroke: #f85149; stroke-width: 1.8; }}

    [data-theme="light"] .svg-rail-spec {{ stroke: #8250df; stroke-width: 2; stroke-dasharray: 5 3; }}
    [data-theme="dark"] .svg-rail-spec {{ stroke: #a371f7; stroke-width: 2; stroke-dasharray: 5 3; }}
    [data-theme="light"] .svg-arrow-spec {{ fill: #8250df; }}
    [data-theme="dark"] .svg-arrow-spec {{ fill: #a371f7; }}
    [data-theme="light"] .svg-spec-lbl {{ font-size: 9.5px; font-weight: 700; fill: #8250df; }}
    [data-theme="dark"] .svg-spec-lbl {{ font-size: 9.5px; font-weight: 700; fill: #c297ff; }}

    [data-theme="light"] .svg-rail-ok {{ stroke: #2da44e; stroke-width: 3; }}
    [data-theme="dark"] .svg-rail-ok {{ stroke: #3fb950; stroke-width: 3; }}
    [data-theme="light"] .svg-arrow-ok {{ fill: #2da44e; }}
    [data-theme="dark"] .svg-arrow-ok {{ fill: #3fb950; }}
    [data-theme="light"] .svg-node-ok {{ fill: #2da44e; stroke: #ffffff; stroke-width: 2; }}
    [data-theme="dark"] .svg-node-ok {{ fill: #3fb950; stroke: #0d1117; stroke-width: 2; }}
    [data-theme="light"] .svg-node-head {{ fill: #1a7f37; stroke: #bbf7d0; stroke-width: 3; }}
    [data-theme="dark"] .svg-node-head {{ fill: #56d364; stroke: #122b1c; stroke-width: 3; }}
    [data-theme="light"] .svg-node-incoming {{ fill: #ffffff; stroke: #1a66d2; stroke-width: 2.5; stroke-dasharray: 3 2; }}
    [data-theme="dark"] .svg-node-incoming {{ fill: #0d1117; stroke: #58a6ff; stroke-width: 2.5; stroke-dasharray: 3 2; }}
    [data-theme="light"] .svg-head-tag {{ font-size: 9px; font-weight: 800; fill: #1a7f37; letter-spacing: 0.05em; }}
    [data-theme="dark"] .svg-head-tag {{ font-size: 9px; font-weight: 800; fill: #56d364; letter-spacing: 0.05em; }}

    [data-theme="light"] .svg-pill-accent {{ fill: #1a66d2; }}
    [data-theme="dark"] .svg-pill-accent {{ fill: #388bfd; }}
    [data-theme="light"] .svg-pill-ok {{ fill: #1f883d; }}
    [data-theme="dark"] .svg-pill-ok {{ fill: #2ea043; }}
    [data-theme="light"] .svg-pill-info {{ fill: #8250df; }}
    [data-theme="dark"] .svg-pill-info {{ fill: #8957e5; }}
    [data-theme="light"] .svg-pill-err {{ fill: #cf222e; }}
    [data-theme="dark"] .svg-pill-err {{ fill: #da3633; }}

    [data-theme="light"] .svg-chip-muted {{ fill: #eaeef2; stroke: #d0d7de; stroke-width: 1; }}
    [data-theme="dark"] .svg-chip-muted {{ fill: #21262d; stroke: #30363d; stroke-width: 1; }}
    [data-theme="light"] .svg-chip-warn {{ fill: #fff8c5; stroke: #d4a72c; stroke-width: 1; }}
    [data-theme="dark"] .svg-chip-warn {{ fill: #3b2e0d; stroke: #9e6a03; stroke-width: 1; }}
    [data-theme="light"] .svg-chip-err {{ fill: #ffebe9; stroke: #ff8182; stroke-width: 1; }}
    [data-theme="dark"] .svg-chip-err {{ fill: #491a1e; stroke: #f85149; stroke-width: 1; }}
    [data-theme="light"] .svg-chip-txt-muted {{ font-size: 9.5px; font-weight: 600; fill: #57606a; }}
    [data-theme="dark"] .svg-chip-txt-muted {{ font-size: 9.5px; font-weight: 600; fill: #8b949e; }}
    [data-theme="light"] .svg-chip-txt-warn {{ font-size: 9.5px; font-weight: 700; fill: #9a6700; }}
    [data-theme="dark"] .svg-chip-txt-warn {{ font-size: 9.5px; font-weight: 700; fill: #e3b341; }}
    [data-theme="light"] .svg-chip-txt-err {{ font-size: 9.5px; font-weight: 700; fill: #cf222e; }}
    [data-theme="dark"] .svg-chip-txt-err {{ font-size: 9.5px; font-weight: 700; fill: #ff7b72; }}
    .svg-pill-txt {{ fill: #ffffff; }}

    [data-theme="light"] .svg-tile-ok {{ fill: #1f883d; }}
    [data-theme="dark"] .svg-tile-ok {{ fill: #2ea043; }}
    [data-theme="light"] .svg-tile-run {{ fill: #0969da; }}
    [data-theme="dark"] .svg-tile-run {{ fill: #388bfd; }}
    [data-theme="light"] .svg-tile-pend {{ fill: #d0d7de; }}
    [data-theme="dark"] .svg-tile-pend {{ fill: #30363d; }}
    [data-theme="light"] .svg-tile-err {{ fill: #cf222e; }}
    [data-theme="dark"] .svg-tile-err {{ fill: #f85149; }}
    .svg-tile-txt {{ fill: #ffffff; }}
    [data-theme="light"] .svg-tile-pend + .svg-tile-txt {{ fill: #24292f; }}
    [data-theme="dark"] .svg-tile-pend + .svg-tile-txt {{ fill: #c9d1d9; }}

    [data-theme="light"] .svg-bar-wait {{ fill: #bf8700; opacity: 0.78; }}
    [data-theme="dark"] .svg-bar-wait {{ fill: #d29922; opacity: 0.82; }}
    [data-theme="light"] .svg-bar-ci {{ fill: #1f883d; }}
    [data-theme="dark"] .svg-bar-ci {{ fill: #3fb950; }}
    [data-theme="light"] .svg-bar-live {{ fill: #0969da; }}
    [data-theme="dark"] .svg-bar-live {{ fill: #58a6ff; }}

    /* Live check pills strip */
    .ck-strip {{ display: flex; flex-wrap: wrap; gap: 6px; align-items: center; padding-top: 10px; border-top: 1px solid var(--color-border); margin-top: 10px; }}
    .ck-pill {{
      font-family: var(--font-family-code); font-size: 11px; font-weight: 600;
      padding: 2px 7px; border-radius: 6px; border: 1px solid transparent; display: inline-flex; gap: 4px; align-items: center;
    }}
    [data-theme="light"] .ck-ok {{ background: #e6f6ec; color: #116329; border-color: #9dd6b0; }}
    [data-theme="dark"] .ck-ok {{ background: #122b1c; color: #6ee79c; border-color: #245c39; }}
    [data-theme="light"] .ck-run {{ background: #e8f1ff; color: #1558b0; border-color: #a9c8f7; }}
    [data-theme="dark"] .ck-run {{ background: #132540; color: #8ab8ff; border-color: #284b7d; }}
    [data-theme="light"] .ck-pend {{ background: #f3f4f6; color: #57606a; border-color: #d0d7de; }}
    [data-theme="dark"] .ck-pend {{ background: #21262d; color: #8b949e; border-color: #30363d; }}
    [data-theme="light"] .ck-err {{ background: #ffe8e6; color: #a4161a; border-color: #f1a7a1; }}
    [data-theme="dark"] .ck-err {{ background: #381517; color: #ff8e8a; border-color: #782b2e; }}

    .badge {{
      display: inline-block; padding: 2px 8px; border-radius: 999px;
      font-size: 11px; font-weight: 600; border: 1px solid var(--color-border);
    }}
    .badge-muted {{ color: var(--color-text-secondary); }}
    [data-theme="light"] .badge-ok {{ background: #e6f6ec; color: #116329; border-color: #9dd6b0; }}
    [data-theme="dark"] .badge-ok {{ background: #122b1c; color: #6ee79c; border-color: #245c39; }}
    [data-theme="light"] .badge-warn {{ background: #fff4d8; color: #8a5300; border-color: #e8c775; }}
    [data-theme="dark"] .badge-warn {{ background: #33260c; color: #f6c967; border-color: #6b4e16; }}

    .two-col {{ display: grid; grid-template-columns: 1.15fr 1fr; gap: 14px; }}
    @media (max-width: 960px) {{ .two-col {{ grid-template-columns: 1fr; }} }}
    table {{ width: 100%; border-collapse: collapse; font-size: 12.5px; }}
    th, td {{ text-align: left; padding: 7px 9px; border-bottom: 1px solid var(--color-border); vertical-align: top; }}
    th {{ font-size: 11px; text-transform: uppercase; letter-spacing: 0.04em; color: var(--color-text-secondary); font-weight: 650; }}
    tr:last-child td {{ border-bottom: none; }}
    .num {{ width: 38px; font-weight: 650; color: var(--color-text-secondary); }}
    .title-col {{ max-width: 440px; }}
    .nowrap {{ white-space: nowrap; }}
    .muted {{ color: var(--color-text-secondary); }}
    .small {{ font-size: 11.5px; }}
    .center {{ text-align: center; padding: 16px; }}
    .ev-list {{ list-style: none; margin: 0; padding: 0; display: flex; flex-direction: column; gap: 6px; font-size: 12px; }}
    .ev-list li {{ display: flex; flex-wrap: wrap; gap: 6px; align-items: baseline; }}
    .ev-time {{ color: var(--color-text-secondary); font-family: var(--font-family-code); font-size: 11px; min-width: 124px; }}
    .agent-only {{ display: none; }}
    body.has-agent .agent-only {{ display: table-cell; }}
    .chip-btn {{
      background: var(--color-background-body); color: var(--color-text-primary);
      border: 1px solid var(--color-border); border-radius: var(--radius-sm);
      padding: 3px 8px; font-size: 11.5px; cursor: pointer; font-family: var(--font-family-body);
    }}
    .chip-btn:hover {{ border-color: var(--color-text-accent); color: var(--color-text-accent); }}

    /* Queued PRs per implementing session */
    .sess-legend {{
      display: flex; flex-wrap: wrap; gap: 14px; align-items: center;
      font-size: 11.5px; color: var(--color-text-secondary); margin-bottom: 10px;
    }}
    .sess-dot {{
      display: inline-block; width: 10px; height: 10px; border-radius: 3px;
      margin-right: 5px; vertical-align: -1px;
    }}
    .sess-list {{ display: flex; flex-direction: column; gap: 10px; }}
    .sess-row {{
      padding: 10px 12px; border: 1px solid var(--color-border);
      border-radius: var(--radius-sm); background: var(--color-background-body);
      display: flex; flex-direction: column; gap: 7px;
    }}
    .sess-head {{
      display: flex; flex-wrap: wrap; justify-content: space-between;
      align-items: baseline; gap: 6px 12px;
    }}
    .sess-name {{ display: flex; flex-wrap: wrap; align-items: baseline; gap: 6px; }}
    .sess-total {{ white-space: nowrap; font-size: 12.5px; }}
    .sess-bar-track {{
      display: flex; height: 9px; border-radius: 999px; overflow: hidden;
      background: var(--color-border); gap: 1px;
    }}
    .sess-seg {{ display: block; height: 100%; min-width: 6px; }}
    [data-theme="light"] .sess-seg-t1 {{ background: #1a66d2; }}
    [data-theme="dark"] .sess-seg-t1 {{ background: #388bfd; }}
    [data-theme="light"] .sess-seg-t2r {{ background: #1f883d; }}
    [data-theme="dark"] .sess-seg-t2r {{ background: #2ea043; }}
    [data-theme="light"] .sess-seg-t2p {{ background: #bf8700; }}
    [data-theme="dark"] .sess-seg-t2p {{ background: #d29922; }}
    .sess-chips {{ display: flex; flex-wrap: wrap; gap: 5px; }}
    .sess-chip {{
      font-family: var(--font-family-code); font-size: 11px; font-weight: 550;
      padding: 2px 7px; border-radius: 6px; border: 1px solid transparent;
      max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
    }}
    [data-theme="light"] .sess-chip-t1-act {{ background: #1a66d2; color: #ffffff; border-color: #1a66d2; }}
    [data-theme="dark"] .sess-chip-t1-act {{ background: #388bfd; color: #0d1117; border-color: #58a6ff; }}
    [data-theme="light"] .sess-chip-t1 {{ background: #e8f1ff; color: #1558b0; border-color: #a9c8f7; }}
    [data-theme="dark"] .sess-chip-t1 {{ background: #132540; color: #8ab8ff; border-color: #284b7d; }}
    [data-theme="light"] .sess-chip-t2r {{ background: #e6f6ec; color: #116329; border-color: #9dd6b0; }}
    [data-theme="dark"] .sess-chip-t2r {{ background: #122b1c; color: #6ee79c; border-color: #245c39; }}
    [data-theme="light"] .sess-chip-t2p {{ background: #fff4d8; color: #8a5300; border-color: #e8c775; }}
    [data-theme="dark"] .sess-chip-t2p {{ background: #33260c; color: #f6c967; border-color: #6b4e16; }}
  </style>
</head>
<body>
  <div class="wrap">
    <header class="topbar">
      <h1>Tersus Two-Track Merge Train</h1>
      <div class="topbar-meta">
        <span>Updated <strong>{esc(now_et)}</strong> ({esc(now_utc)})</span>
        <span>Coordinator {session_link(state.get('coordinator_session_id') or '', f"<code>{esc((state.get('coordinator_session_id') or '')[:12])}</code>")}</span>
        <button class="chip-btn agent-only" style="display:none" id="refresh-chip" data-prompt="Refresh the merge train dashboard now">Refresh</button>
      </div>
    </header>

    <div class="kpis">
      <div class="card">
        <div class="kpi-label">Master HEAD</div>
        <div class="kpi-val"><a href="https://github.com/{REPO}/commit/{esc(master_sha)}" target="_blank" rel="noopener"><code>{esc(master_short)}</code></a></div>
        <div class="kpi-sub">T0 <code>{esc(ts_pin)}</code> · R0 <code>{esc(rt_pin)}</code></div>
      </div>
      <div class="card">
        <div class="kpi-label">Active GitHub CI</div>
        <div class="kpi-val">{f'PR #{active_item.get("pr_number")}' if active_item else 'Open'}</div>
        <div class="kpi-sub">{f'{(active_poll or {}).get("ci_counts", {}).get("ok", 0)}/{(active_poll or {}).get("ci_counts", {}).get("total", 12)} green · Codex {((active_poll or {}).get("codex_state") or "pending").upper()}' if active_item else '0/1 running'}</div>
      </div>
      <div class="card">
        <div class="kpi-label">Queue Depth</div>
        <div class="kpi-val">{len(track1)}/{t1_slot_cap} + {len(track2)}</div>
        <div class="kpi-sub">{queue_sub}</div>
      </div>
      <div class="card">
        <div class="kpi-label">Throughput (last {THROUGHPUT_WINDOW})</div>
        <div class="kpi-val">{landed_headline}</div>
        <div class="kpi-sub">Rate {rate_detail}{merges_suffix} · Avg CI {esc(stats['avg_ci'])}{f" · excl. {stats['downtime_mins']:.0f}m paused" if stats.get('downtime_mins', 0) >= 1 else ""}</div>
      </div>
    </div>

    <section class="card diagram-card">
      <div class="section-title">
        <span>Live Railway Map</span>
        <span class="muted small">Dashed purple arcs = speculative rebase onto active PR head</span>
      </div>
      {train_svg}
      {train_svg_mobile}
      {check_pills_html}
    </section>

    <section class="card">
      <h2 class="section-title">
        <span>Queued PRs by Implementing Session</span>
        <span class="muted small">{total_queued_all} queued across {len(session_queues)} {"session" if len(session_queues) == 1 else "sessions"} ({len(track1)} Track 1 · {len(track2)} Track 2)</span>
      </h2>
      {session_queues_html}
    </section>

    <div class="two-col">
      <section class="card">
        <h2 class="section-title">Cycle Time Waterfall <span class="muted small">Local rebase gap vs GitHub CI</span></h2>
        {cycle_svg}
      </section>

      <section class="card">
        <h2 class="section-title">Recent Train Events</h2>
        <ul class="ev-list">
          {''.join(ev_rows)}
        </ul>
      </section>
    </div>

    <section class="card">
      <h2 class="section-title">Track 2 — Unbounded FIFO Queue <span class="muted small">{len(track2)} waiting</span></h2>
      <div style="overflow-x:auto">
        <table class="t2-table">
          <thead>
            <tr>
              <th>Pos</th><th>ID</th><th>Branch</th><th>PR</th><th>Gate</th><th>Title / Local Verification</th><th>Session</th><th>Queued</th><th class="agent-only">Action</th>
            </tr>
          </thead>
          <tbody>
            {''.join(t2_rows)}
          </tbody>
        </table>
      </div>
    </section>
  </div>

  <script>
    (function() {{
      function copyText(text) {{
        if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {{
          navigator.clipboard.writeText(text).catch(function() {{}});
          return true;
        }}
        const ta = document.createElement('textarea');
        ta.value = text;
        ta.style.position = 'fixed';
        ta.style.opacity = '0';
        document.body.appendChild(ta);
        ta.focus();
        ta.select();
        let ok = false;
        try {{ ok = document.execCommand('copy'); }} catch (_) {{}}
        document.body.removeChild(ta);
        return ok;
      }}
      function flashButton(btn, label) {{
        const orig = btn.getAttribute('data-orig-label') || btn.textContent;
        btn.setAttribute('data-orig-label', orig);
        btn.textContent = label;
        setTimeout(function() {{ btn.textContent = orig; }}, 2200);
      }}
      document.addEventListener('click', function(e) {{
        const btn = e.target.closest('.chip-btn');
        if (!btn) return;
        const prompt = btn.getAttribute('data-prompt');
        if (!prompt) return;
        const ok = copyText(prompt);
        flashButton(btn, ok ? 'Copied command' : 'Paste in chat');
      }});
    }})();
  </script>
</body>
</html>
"""


def main() -> None:
    poll_json = None
    if "--poll-json" in sys.argv:
        idx = sys.argv.index("--poll-json")
        poll_json = json.loads(Path(sys.argv[idx + 1]).read_text(encoding="utf-8"))
    state = json.loads(STATE_FILE.read_text(encoding="utf-8"))
    events = load_events()
    poll = fetch_active_poll(state, poll_json)
    out = render_html(state, events, poll)
    tmp = DASHBOARD_HTML.with_suffix(".html.tmp")
    tmp.write_text(out, encoding="utf-8")
    os.replace(tmp, DASHBOARD_HTML)
    print(str(DASHBOARD_HTML))


if __name__ == "__main__":
    main()
