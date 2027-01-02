#!/usr/bin/env python3
"""
Import a tersus-merge-train-handoff-v1 file into the merge train state file.
============================================================================
Usage:
    python3 import_handoff.py HANDOFF_STATE.json [--merged-ids MT-1,MT-2] [--dry-run]

The handoff is validated strictly (exact schema, exact field sets, known statuses,
resolvable depends_on). On success the state is built from train.default_state() and
written with train.save_state() under train.state_lock(), so TERSUS_TRAIN_DIR is
honoured. Nothing here runs git, gh or the network; the tool's own `init` syncs master.
Imported completed merges are also pre-marked in sent_notifications so the first `tick`
does not re-announce old merges.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

import train

SCHEMA = "tersus-merge-train-handoff-v1"

TOP_LEVEL_KEYS = {
    "schema",
    "generated_at",
    "repo",
    "master_sha",
    "master_tersus_pin",
    "master_runtime_pin",
    "active_item_id",
    "next_seq",
    "completed_merges_count",
    "track1",
    "track2",
    "recent_completed",
    "remote_handoff_branches",
}

ITEM_KEYS = {
    "id",
    "session_short",
    "session_topic",
    "branch",
    "title",
    "status",
    "depends_on",
    "hold_merge",
    "fast_track",
    "logical_pr_count",
    "folded_items",
    "review_status",
    "review_count",
    "base_sha",
    "head_sha",
    "pr_number",
    "pr_url",
    "codex_precheck_status",
    "handoff_branch",
    "handoff_sha",
    "notes",
}

COMPLETED_KEYS = {"id", "branch", "pr_number", "merge_commit_sha", "merged_at", "logical_pr_count"}

TRACK1_STATUSES = ("needs_fix", "needs_rebase")
TRACK2_STATUS = "queued"
REVIEW_STATUSES = ("passed", "pending")
MASTER_KEYS = ("master_sha", "master_tersus_pin", "master_runtime_pin", "master_synced_at")

REVIEW_NOTE = (
    "Carried over from the merge-train handoff (review {n} of {total}); "
    "the original review text is not in the handoff file."
)
ASSERTED_NOTE = "Asserted merged at import via --merged-ids; not verified against GitHub."


class HandoffError(Exception):
    """Raised for any handoff or import problem; the message is shown to the user."""


# --------------------------------------------------------------------------
# Field helpers
# --------------------------------------------------------------------------


def _fail(where: str, message: str) -> None:
    raise HandoffError(f"{where}: {message}")


def _check_keys(obj: Any, expected: set[str], where: str) -> None:
    if not isinstance(obj, dict):
        _fail(where, "expected a JSON object")
    missing = sorted(expected - set(obj))
    extra = sorted(set(obj) - expected)
    if missing:
        _fail(where, f"missing field(s): {', '.join(missing)}")
    if extra:
        _fail(where, f"unexpected field(s): {', '.join(extra)}")


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _req_str(obj: dict[str, Any], key: str, where: str) -> str:
    value = obj[key]
    if not isinstance(value, str) or not value.strip():
        _fail(where, f"{key} must be a non-empty string, got {value!r}")
    return value


def _req_bool(obj: dict[str, Any], key: str, where: str) -> bool:
    value = obj[key]
    if not isinstance(value, bool):
        _fail(where, f"{key} must be true or false, got {value!r}")
    return value


def _req_count(obj: dict[str, Any], key: str, where: str, minimum: int) -> int:
    value = obj[key]
    if not _is_int(value) or value < minimum:
        _fail(where, f"{key} must be an integer >= {minimum}, got {value!r}")
    return value


def _depends_on_raw(value: Any, where: str) -> Any:
    """Accept only None, a string, or a list of strings (the shapes train.py itself writes)."""
    if value is None or isinstance(value, str):
        return value
    if isinstance(value, list) and all(isinstance(v, str) for v in value):
        return value
    _fail(where, f"depends_on must be null, a string, or a list of strings, got {value!r}")
    return None


# --------------------------------------------------------------------------
# Conversion of handoff rows into train.py item shapes
# --------------------------------------------------------------------------


def convert_active(raw: Any, bucket: str, index: int) -> dict[str, Any]:
    where = f"{bucket}[{index}]"
    _check_keys(raw, ITEM_KEYS, where)
    item_id = _req_str(raw, "id", where)
    where = f"{bucket}[{index}] {item_id}"

    status = raw["status"]
    if bucket == "track1":
        if status not in TRACK1_STATUSES:
            _fail(where, f"track1 status must be one of {list(TRACK1_STATUSES)}, got {status!r}")
    elif status != TRACK2_STATUS:
        _fail(where, f"track2 status must be {TRACK2_STATUS!r}, got {status!r}")

    branch = _req_str(raw, "branch", where)
    title = _req_str(raw, "title", where)
    session_short = _req_str(raw, "session_short", where)
    session_topic = _req_str(raw, "session_topic", where)
    handoff_branch = _req_str(raw, "handoff_branch", where)
    base_sha = _req_str(raw, "base_sha", where)
    head_sha = _req_str(raw, "head_sha", where)
    handoff_sha = _req_str(raw, "handoff_sha", where)
    if head_sha != handoff_sha:
        _fail(where, f"head_sha {head_sha} differs from handoff_sha {handoff_sha}")

    if not isinstance(raw["notes"], str):
        _fail(where, f"notes must be a string, got {raw['notes']!r}")

    pr_number = raw["pr_number"]
    pr_url = raw["pr_url"]
    if pr_number is not None and not _is_int(pr_number):
        _fail(where, f"pr_number must be an integer or null, got {pr_number!r}")
    if pr_url is not None and not (isinstance(pr_url, str) and pr_url.strip()):
        _fail(where, f"pr_url must be a non-empty string or null, got {pr_url!r}")
    if (pr_number is None) != (pr_url is None):
        _fail(where, "pr_number and pr_url must both be set or both be null")

    folded_items = raw["folded_items"]
    if folded_items is not None and not isinstance(folded_items, list):
        _fail(where, f"folded_items must be a list or null, got {folded_items!r}")

    codex_status = raw["codex_precheck_status"]
    if codex_status is not None and not isinstance(codex_status, str):
        _fail(where, f"codex_precheck_status must be a string or null, got {codex_status!r}")

    review_status = raw["review_status"]
    if review_status not in REVIEW_STATUSES:
        _fail(where, f"review_status must be one of {list(REVIEW_STATUSES)}, got {review_status!r}")
    review_count = _req_count(raw, "review_count", where, minimum=0)

    reviews = [
        {"summary": REVIEW_NOTE.format(n=n, total=review_count), "reviewed_at": None}
        for n in range(1, review_count + 1)
    ]

    item: dict[str, Any] = {
        "id": item_id,
        "session_id": session_short,
        "session_title": session_topic,
        "branch": branch,
        "title": title,
        "body_file": None,
        "existing_pr": pr_number,
        "pr_number": pr_number,
        "pr_url": pr_url,
        "depends_on": train.normalize_depends_on(_depends_on_raw(raw["depends_on"], where)),
        "notes": raw["notes"],
        "submitted_at": None,
        "promoted_at": None,
        "status": status,
        "review_status": review_status,
        "reviews": reviews,
        "review_count": review_count,
        "review_summary": " | ".join(r["summary"] for r in reviews),
        "reviewed_at": None,
        "base_sha": base_sha,
        "head_sha": head_sha,
        "validated_at": None,
        "validated_summary": None,
        "published_at": None,
        "published_head_sha": None,
        "last_ci_status": None,
        "last_codex_status": None,
        "codex_triggered_for_sha": None,
        "merged_at": None,
        "merge_commit_sha": None,
        "hold_merge": _req_bool(raw, "hold_merge", where),
        "logical_pr_count": _req_count(raw, "logical_pr_count", where, minimum=1),
        "folded_items": folded_items,
        "handoff_branch": handoff_branch,
        "handoff_sha": handoff_sha,
    }
    if _req_bool(raw, "fast_track", where):
        item["priority_override"] = True
    if codex_status == "findings":
        item["had_codex_findings"] = True
    return item


def convert_completed(raw: Any, index: int) -> dict[str, Any]:
    where = f"recent_completed[{index}]"
    _check_keys(raw, COMPLETED_KEYS, where)
    item_id = _req_str(raw, "id", where)
    where = f"recent_completed[{index}] {item_id}"
    pr_number = raw["pr_number"]
    if not _is_int(pr_number):
        _fail(where, f"pr_number must be an integer, got {pr_number!r}")
    merged_at = raw["merged_at"]
    if not isinstance(merged_at, str) or train.parse_iso(merged_at) is None:
        _fail(where, f"merged_at must be an ISO-8601 timestamp, got {merged_at!r}")
    return {
        "id": item_id,
        "branch": _req_str(raw, "branch", where),
        "pr_number": pr_number,
        "merge_commit_sha": _req_str(raw, "merge_commit_sha", where),
        "merged_at": merged_at,
        "logical_pr_count": _req_count(raw, "logical_pr_count", where, minimum=1),
        "status": "merged",
        "session_id": None,  # not in the handoff; present so build_pending_messages never KeyErrors
    }


def asserted_completed(item_id: str) -> dict[str, Any]:
    return {
        "id": item_id,
        "branch": None,
        "pr_number": None,
        "merge_commit_sha": None,
        "merged_at": None,
        "logical_pr_count": 1,
        "status": "merged",
        "session_id": None,  # not in the handoff; present so build_pending_messages never KeyErrors
        "notes": ASSERTED_NOTE,
    }


def parse_merged_ids(raw: str | None) -> list[str]:
    ids: list[str] = []
    for part in (raw or "").split(","):
        item_id = part.strip()
        if not item_id:
            continue
        if item_id in ids:
            raise HandoffError(f"--merged-ids lists {item_id} more than once")
        ids.append(item_id)
    return ids


# --------------------------------------------------------------------------
# Whole-handoff build and validation
# --------------------------------------------------------------------------


def load_handoff(path: Path) -> dict[str, Any]:
    try:
        with path.open("r", encoding="utf-8") as f:
            data = json.load(f)
    except OSError as exc:
        raise HandoffError(f"cannot read handoff {path}: {exc}") from exc
    except json.JSONDecodeError as exc:
        raise HandoffError(f"handoff {path} is not valid JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise HandoffError(f"handoff {path} must contain a JSON object")
    if data.get("schema") != SCHEMA:
        raise HandoffError(f"unsupported schema {data.get('schema')!r}; expected exactly {SCHEMA!r}")
    _check_keys(data, TOP_LEVEL_KEYS, "handoff")
    return data


def load_existing_state() -> dict[str, Any]:
    try:
        return train.load_state()
    except json.JSONDecodeError as exc:
        raise HandoffError(f"existing state file {train.STATE_FILE} is not valid JSON: {exc}") from exc


def build_state(
    handoff: dict[str, Any],
    merged_ids: list[str],
    existing: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Return (new_state, summary). Raises HandoffError on any problem."""
    non_empty = [b for b in ("track1", "track2", "completed") if existing.get(b)]
    if existing.get("active_item_id"):
        non_empty.append("active_item_id")
    if non_empty:
        raise HandoffError(
            f"existing merge train state at {train.STATE_FILE} is not empty "
            f"({', '.join(non_empty)} set); refusing to import over it"
        )

    if handoff["active_item_id"] is not None:
        raise HandoffError(
            f"handoff has active_item_id {handoff['active_item_id']!r}; "
            "an active PR cannot be imported, so refusing"
        )

    next_seq = handoff["next_seq"]
    if not _is_int(next_seq) or next_seq < 1:
        raise HandoffError(f"next_seq must be an integer >= 1, got {next_seq!r}")

    for key in ("track1", "track2", "recent_completed"):
        if not isinstance(handoff[key], list):
            raise HandoffError(f"{key} must be a list, got {type(handoff[key]).__name__}")

    track1 = [convert_active(raw, "track1", i) for i, raw in enumerate(handoff["track1"])]
    track2 = [convert_active(raw, "track2", i) for i, raw in enumerate(handoff["track2"])]
    completed = [convert_completed(raw, i) for i, raw in enumerate(handoff["recent_completed"])]

    active_ids = [it["id"] for it in track1 + track2]
    completed_ids = [it["id"] for it in completed]
    seen: set[str] = set()
    for item_id in active_ids + completed_ids:
        if item_id in seen:
            raise HandoffError(f"duplicate item id {item_id} in handoff")
        seen.add(item_id)

    branches = [it["branch"] for it in track1 + track2]
    for branch in branches:
        if branches.count(branch) > 1:
            raise HandoffError(f"branch {branch!r} appears more than once among active items")

    for item_id in merged_ids:
        if item_id in active_ids:
            raise HandoffError(f"--merged-ids {item_id} is also queued in the handoff; refusing")
        if item_id in completed_ids:
            raise HandoffError(f"--merged-ids {item_id} is already in recent_completed")
    completed.extend(asserted_completed(item_id) for item_id in merged_ids)

    state = train.default_state()
    for key in MASTER_KEYS:
        if key in existing:
            state[key] = existing[key]
    state["next_seq"] = next_seq
    state["track1"] = track1
    state["track2"] = track2
    state["completed"] = completed

    # Every imported completed merge is marked as already announced. build_pending_messages
    # re-announces the last 10 merged completed items whose key is not in sent_notifications,
    # so without this the first tick would post "rebase-merged" messages for old PRs.
    sent = dict(existing.get("sent_notifications") or {})
    for it in completed:
        sent[f"merged:{it['id']}:{it.get('merge_commit_sha') or 'merged'}"] = train.utc_now()
    state["sent_notifications"] = sent

    known_done = {it["id"] for it in completed}
    known_active = set(active_ids)
    missing: list[str] = []
    for item in track1 + track2:
        for dep in train.item_dependencies(item):
            if dep == item["id"]:
                raise HandoffError(f"item {item['id']} depends on itself")
            if dep not in known_active and dep not in known_done:
                missing.append(f"{item['id']} depends on {dep}")
    if missing:
        raise HandoffError(
            "depends_on IDs are neither imported queued items nor completed items "
            "(pass --merged-ids for ones that were merged):\n  " + "\n  ".join(missing)
        )

    pending = {
        it["id"]: train.pending_dependencies(state, it)
        for it in track1 + track2
        if train.pending_dependencies(state, it)
    }
    not_ready = [it["id"] for it in track1 + track2 if not train.is_review_ready(it)]

    def counts(items: list[dict[str, Any]]) -> dict[str, int]:
        out: dict[str, int] = {}
        for it in items:
            out[it["status"]] = out.get(it["status"], 0) + 1
        return out

    summary = {
        "track1": counts(track1),
        "track2": counts(track2),
        "completed": counts(completed),
        "completed_total": len(completed),
        "asserted": list(merged_ids),
        "next_seq": next_seq,
        "pending_dependencies": pending,
        "missing_dependencies": [],
        "review_not_ready": not_ready,
    }
    return state, summary


def print_summary(summary: dict[str, Any]) -> None:
    def fmt(counts: dict[str, int]) -> str:
        return ", ".join(f"{k}={v}" for k, v in sorted(counts.items())) or "none"

    print("Handoff import summary")
    print(f"  track1: {sum(summary['track1'].values())} item(s) ({fmt(summary['track1'])})")
    print(f"  track2: {sum(summary['track2'].values())} item(s) ({fmt(summary['track2'])})")
    print(
        f"  completed: {summary['completed_total']} item(s) ({fmt(summary['completed'])}), "
        f"of which asserted via --merged-ids: {len(summary['asserted'])}"
    )
    print(f"  next_seq: {summary['next_seq']}")
    print(f"  not review-ready (fewer than {train.REQUIRED_REVIEWS} passed reviews): {len(summary['review_not_ready'])}")
    for item_id in summary["review_not_ready"]:
        print(f"    {item_id}")
    print(f"  items with pending dependencies: {len(summary['pending_dependencies'])}")
    for item_id, deps in summary["pending_dependencies"].items():
        print(f"    {item_id} waits on {', '.join(deps)}")
    print(f"  missing dependency IDs: {', '.join(summary['missing_dependencies']) or 'none'}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Import a merge-train handoff into an empty train state.")
    parser.add_argument("handoff", type=Path, help="path to a tersus-merge-train-handoff-v1 JSON file")
    parser.add_argument(
        "--merged-ids",
        default="",
        help="comma-separated item IDs already merged to master; added to completed (status merged)",
    )
    parser.add_argument("--dry-run", action="store_true", help="validate and summarize without writing")
    args = parser.parse_args(argv)

    try:
        handoff = load_handoff(args.handoff)
        merged_ids = parse_merged_ids(args.merged_ids)
        if args.dry_run:
            state, summary = build_state(handoff, merged_ids, load_existing_state())
        else:
            with train.state_lock():
                state, summary = build_state(handoff, merged_ids, load_existing_state())
                train.save_state(state)
    except HandoffError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    print_summary(summary)
    if args.dry_run:
        print("dry run: nothing written")
    else:
        print(f"wrote {train.STATE_FILE}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
