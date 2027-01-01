#!/usr/bin/env python3
"""
Tersus Local Two-Track Merge Train Orchestrator Script
======================================================
Runs on a coordinator host to serialize multiple concurrent coding-agent
sessions without splitting GitHub Actions CI runners across PRs.

Architecture:
  - Track 2: Unbounded FIFO queue of locally-tested to-be PRs.
  - Track 1: 3 fixed slots. Items pop FIFO from Track 2 into open slots.
             All Track 1 items rebase onto latest master whenever master
             updates (and when first promoted).
  - Publishing Gate (1 active PR on GitHub at a time):
             The first Track 1 item to validate local tests on current master
             is published to GitHub by the coordinator. When CI is green
             and Codex review feedback is addressed (0 unresolved threads),
             it is rebase-merged onto master. Master advances, the slot frees,
             Track 2 pops into Track 1, and all Track 1 items rebase onto the
             new master.

All actual coding, rebasing, local testing, and fixes happen in each diff's
originating agent session; this script manages state, git mirror/bundles,
seed caching/releases, GitHub PR lifecycle, CI/Codex polling, and emits
deduplicated message directives for the coordinator session to send.
"""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import types
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

TRAIN_DIR = Path(os.environ.get("TERSUS_TRAIN_DIR", str(Path.home() / ".tersus-merge-train")))
REPO = os.environ.get("TERSUS_GITHUB_REPO", "weirdev/tersus")
REMOTE_URL = f"https://github.com/{REPO}.git"
COORDINATOR_SESSION_ID = os.environ.get("TERSUS_COORDINATOR_SESSION_ID", "coordinator")
BRIDGE_HOST = os.environ.get("TERSUS_BRIDGE_HOST", "").strip()
SESSION_TITLES_CMD = os.environ.get("TERSUS_SESSION_TITLES_CMD", "").strip()
DASHBOARD_PUBLISH_CMD = os.environ.get("TERSUS_DASHBOARD_PUBLISH_CMD", "").strip()
TRACK1_SLOTS = int(os.environ.get("TERSUS_TRACK1_SLOTS", "5"))
TRACK1_MAX_TOTAL = int(os.environ.get("TERSUS_TRACK1_MAX_TOTAL", "12"))
MAX_TRACK1_PER_SESSION = int(os.environ.get("TERSUS_MAX_TRACK1_PER_SESSION", "1"))
SPEC_FANOUT = int(os.environ.get("TERSUS_SPEC_FANOUT", "5"))
TRACK15_DEPTH = int(os.environ.get("TERSUS_TRACK15_DEPTH", "8"))
TRACK15_CODEX_PRECHECK_DEPTH = int(os.environ.get("TERSUS_TRACK15_CODEX_PRECHECK_DEPTH", "6"))
TRACK15_CODEX_PRECHECK_OPENS_PER_TICK = int(os.environ.get("TERSUS_TRACK15_CODEX_PRECHECK_OPENS_PER_TICK", "3"))
PREWARM_BEHIND_THRESHOLD = int(os.environ.get("TERSUS_PREWARM_BEHIND_THRESHOLD", "12"))
CODEX_PRECHECK_LABEL = "codex-precheck"
REQUIRED_REVIEWS = int(os.environ.get("TERSUS_REQUIRED_REVIEWS", "2"))
MASTER_CACHE_KEEP = 5
SPEC_CACHE_KEEP = 8
CODEX_RETRIGGER_MINUTES = 10

MIRROR_DIR = TRAIN_DIR / "mirror.git"
MASTER_CACHE_DIR = TRAIN_DIR / "master-cache"
SPEC_CACHE_DIR = TRAIN_DIR / "speculative-cache"
STAGING_DIR = TRAIN_DIR / "staging"
STATE_FILE = TRAIN_DIR / "state.json"
LOCK_FILE = TRAIN_DIR / "state.lock"
EVENTS_FILE = TRAIN_DIR / "events.jsonl"
RENDER_DASHBOARD_SCRIPT = Path(__file__).resolve().parent / "render_dashboard.py"

CODEX_STATE_RE = re.compile(r"<!--\s*codex-review-state:v1\s+(\{.*?\})\s*-->", re.DOTALL)
CODEX_LIMIT_RE = re.compile(
    r"reached your codex usage limits for code reviews|codex usage limit",
    re.IGNORECASE,
)
FAIL_CONCLUSIONS = {"FAILURE", "TIMED_OUT", "ACTION_REQUIRED", "STARTUP_FAILURE"}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def parse_iso(ts: str | None) -> datetime | None:
    if not ts:
        return None
    try:
        return datetime.fromisoformat(ts.replace("Z", "+00:00"))
    except ValueError:
        return None


def run_cmd(
    args: list[str],
    *,
    cwd: Path | None = None,
    check: bool = True,
    capture: bool = True,
    input_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        args,
        cwd=str(cwd) if cwd else None,
        check=check,
        text=True,
        errors="replace",
        input=input_text,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.PIPE if capture else None,
    )


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def log_event(kind: str, data: dict[str, Any]) -> None:
    TRAIN_DIR.mkdir(parents=True, exist_ok=True)
    entry = {"ts": utc_now(), "kind": kind, **data}
    with EVENTS_FILE.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, sort_keys=True) + "\n")


def _host_location(prefix: str = "on") -> str:
    """Format optional bridge host display suffix (empty when running locally)."""
    return f" {prefix} `{BRIDGE_HOST}`" if BRIDGE_HOST else ""


def _is_temp_train_dir() -> bool:
    """True when TRAIN_DIR is inside the system temp directory (unit tests)."""
    try:
        tmp = Path(tempfile.gettempdir()).resolve()
        return tmp in TRAIN_DIR.resolve().parents or TRAIN_DIR.resolve() == tmp
    except Exception:
        return False


def fetch_session_titles(session_ids: list[str]) -> dict[str, str]:
    """Best-effort fetch of canonical session titles via optional TERSUS_SESSION_TITLES_CMD hook.

    When configured, the command is invoked via ``sh -c "<cmd> <csv_ids>"`` (or receives
    the comma-separated session IDs as ``$1``) and should print either a JSON object
    ``{"<session_id>": "<title>", ...}`` or a JSON list of ``{"session_id", "title"}`` objects.
    """
    if not SESSION_TITLES_CMD or _is_temp_train_dir():
        return {}
    clean_ids = sorted({sid.strip() for sid in session_ids if sid and sid.strip()})
    if not clean_ids:
        return {}
    out: dict[str, str] = {}
    for i in range(0, len(clean_ids), 40):
        chunk = clean_ids[i : i + 40]
        try:
            res = subprocess.run(
                ["sh", "-c", SESSION_TITLES_CMD, "_", ",".join(chunk)],
                check=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=20,
            )
            data = json.loads(res.stdout)
            if isinstance(data, dict):
                for sid, title in data.items():
                    if isinstance(sid, str) and isinstance(title, str) and sid.strip() and title.strip():
                        out[sid.strip()] = title.strip()
            elif isinstance(data, list):
                for row in data:
                    if not isinstance(row, dict):
                        continue
                    sid = (row.get("session_id") or "").strip()
                    title = (row.get("title") or "").strip()
                    if sid and title and row.get("found", True):
                        out[sid] = title
        except Exception:
            continue
    return out


def ensure_session_titles(
    state: dict[str, Any],
    extra_ids: list[str] | None = None,
    *,
    force: bool = False,
) -> bool:
    """Resolve and cache canonical session titles in state['session_titles'] and backfill items. Returns True if changed."""
    titles: dict[str, str] = dict(state.get("session_titles") or {})
    changed = "session_titles" not in state

    all_ids: set[str] = set()
    for bucket in ("track1", "track2", "completed"):
        for it in state.get(bucket) or []:
            sid = (it.get("session_id") or "").strip()
            if sid:
                all_ids.add(sid)
    for sid in extra_ids or []:
        if sid and sid.strip():
            all_ids.add(sid.strip())

    to_fetch = sorted(all_ids) if force else sorted(sid for sid in all_ids if not (titles.get(sid) or "").strip())
    if to_fetch:
        fetched = fetch_session_titles(to_fetch)
        for sid, title in fetched.items():
            if titles.get(sid) != title:
                titles[sid] = title
                changed = True

    # Fall back to any non-empty item title if offline or no title resolver is configured
    for bucket in ("completed", "track2", "track1"):
        for it in state.get(bucket) or []:
            sid = (it.get("session_id") or "").strip()
            t = (it.get("session_title") or "").strip()
            if sid and t and not (titles.get(sid) or "").strip():
                titles[sid] = t
                changed = True

    # Backfill empty item titles (or sync all items when force=True)
    for bucket in ("track1", "track2", "completed"):
        for it in state.get(bucket) or []:
            sid = (it.get("session_id") or "").strip()
            canon = (titles.get(sid) or "").strip()
            if not canon:
                continue
            cur = (it.get("session_title") or "").strip()
            if force:
                if cur != canon:
                    it["session_title"] = canon
                    changed = True
            elif not cur:
                it["session_title"] = canon
                changed = True

    if changed:
        state["session_titles"] = titles
    return changed


def refresh_dashboard(poll_res: dict[str, Any] | None = None, *, force: bool = False) -> bool:
    """Best-effort render dashboard.html and run optional TERSUS_DASHBOARD_PUBLISH_CMD hook."""
    if not RENDER_DASHBOARD_SCRIPT.exists():
        return False
    if not force and (os.environ.get("TERSUS_DISABLE_AUTO_DASHBOARD") == "1" or _is_temp_train_dir()):
        return False
    try:
        env = os.environ.copy()
        env["TERSUS_TRAIN_DIR"] = str(TRAIN_DIR)
        env["TERSUS_GITHUB_REPO"] = REPO
        cmd = [sys.executable, str(RENDER_DASHBOARD_SCRIPT)]
        if poll_res is not None:
            tmp_poll = TRAIN_DIR / ".last_poll.json"
            tmp_poll.write_text(json.dumps(poll_res), encoding="utf-8")
            cmd += ["--poll-json", str(tmp_poll)]
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=20, env=env)
        html_path = TRAIN_DIR / "dashboard.html"
        if html_path.exists():
            if DASHBOARD_PUBLISH_CMD:
                with html_path.open("rb") as fin:
                    subprocess.run(
                        ["sh", "-c", DASHBOARD_PUBLISH_CMD],
                        stdin=fin,
                        check=True,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        timeout=30,
                        env=env,
                    )
            return True
    except Exception:
        return False
    return False


@contextlib.contextmanager
def state_lock():
    TRAIN_DIR.mkdir(parents=True, exist_ok=True)
    with LOCK_FILE.open("a+", encoding="utf-8") as lockf:
        fcntl.flock(lockf.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lockf.fileno(), fcntl.LOCK_UN)


def default_state() -> dict[str, Any]:
    return {
        "version": 1,
        "coordinator_session_id": COORDINATOR_SESSION_ID,
        "master_sha": None,
        "master_tersus_pin": None,
        "master_runtime_pin": None,
        "master_synced_at": None,
        "next_seq": 1,
        "active_item_id": None,
        "track1": [],
        "track2": [],
        "completed": [],
        "sent_notifications": {},
        "merged_tree_map": {},
    }


def load_state() -> dict[str, Any]:
    if not STATE_FILE.exists():
        return default_state()
    with STATE_FILE.open("r", encoding="utf-8") as f:
        return json.load(f)


def save_state(state: dict[str, Any]) -> None:
    TRAIN_DIR.mkdir(parents=True, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".state.", suffix=".json", dir=str(TRAIN_DIR))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(state, f, indent=2, sort_keys=True)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_path, STATE_FILE)
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)


def all_active_items(state: dict[str, Any]) -> list[dict[str, Any]]:
    return list(state["track1"]) + list(state["track2"])


def find_item(state: dict[str, Any], item_id: str) -> tuple[str | None, int, dict[str, Any] | None]:
    for bucket in ("track1", "track2", "completed"):
        for idx, item in enumerate(state[bucket]):
            if item["id"] == item_id:
                return bucket, idx, item
    return None, -1, None


def find_by_branch(state: dict[str, Any], branch: str) -> tuple[str | None, dict[str, Any] | None]:
    for bucket in ("track1", "track2"):
        for item in state[bucket]:
            if item["branch"] == branch:
                return bucket, item
    return None, None


def is_merged_id(state: dict[str, Any], item_id: str) -> bool:
    return any(it["id"] == item_id and it.get("status") == "merged" for it in state["completed"])


def ensure_mirror() -> None:
    TRAIN_DIR.mkdir(parents=True, exist_ok=True)
    MASTER_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    SPEC_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    STAGING_DIR.mkdir(parents=True, exist_ok=True)
    if not MIRROR_DIR.exists():
        run_cmd(["git", "clone", "--bare", REMOTE_URL, str(MIRROR_DIR)])


def link_or_copy(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if src.resolve() == dst.resolve():
        return
    if dst.exists() or dst.is_symlink():
        dst.unlink()
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def git_tree_oid(ref: str) -> str:
    return run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", f"{ref}^{{tree}}"]).stdout.strip()


def clear_speculative_fields(item: dict[str, Any]) -> None:
    for k in (
        "spec_target_item_id",
        "spec_target_sha",
        "spec_hop",
        "spec_status",
        "spec_head_sha",
        "spec_validated_at",
        "spec_validated_summary",
    ):
        item.pop(k, None)


def backup_master_staging(item: dict[str, Any]) -> None:
    """Save a validated master-based staging dir before the item speculatively rebases onto an active PR."""
    src_dir = STAGING_DIR / item["id"]
    bkp_dir = src_dir / "master-backup"
    bkp_dir.mkdir(parents=True, exist_ok=True)
    for fname in ("pr.bundle", "tersus.ll", "runtime.ll", "body.md", "pending_replies.json"):
        src = src_dir / fname
        dst = bkp_dir / fname
        if src.exists():
            link_or_copy(src, dst)
        elif dst.exists():
            dst.unlink()
    item["master_backup"] = {
        "base_sha": item.get("base_sha"),
        "head_sha": item.get("head_sha"),
        "validated_at": item.get("validated_at"),
        "validated_summary": item.get("validated_summary", ""),
    }


def restore_master_backup(item: dict[str, Any], current_master_sha: str | None) -> bool:
    """Restore a saved master-validated bundle if the active PR yielded and master hasn't moved."""
    bkp = item.get("master_backup")
    if not bkp or not current_master_sha or bkp.get("base_sha") != current_master_sha:
        return False
    src_dir = STAGING_DIR / item["id"]
    bkp_dir = src_dir / "master-backup"
    if not (bkp_dir / "pr.bundle").exists():
        return False
    for fname in ("pr.bundle", "tersus.ll", "runtime.ll", "body.md", "pending_replies.json"):
        src = bkp_dir / fname
        dst = src_dir / fname
        if src.exists():
            link_or_copy(src, dst)
        elif fname in ("tersus.ll", "runtime.ll") and dst.exists():
            dst.unlink()
    item["base_sha"] = bkp["base_sha"]
    item["head_sha"] = bkp["head_sha"]
    item["validated_at"] = bkp.get("validated_at") or utc_now()
    item["validated_summary"] = bkp.get("validated_summary", "")
    item["status"] = "validated"
    return True


def prune_spec_cache(keep_sha: str) -> None:
    if not SPEC_CACHE_DIR.exists():
        return
    dirs = [
        p
        for p in SPEC_CACHE_DIR.iterdir()
        if p.is_dir() and not p.is_symlink() and p.name != keep_sha
    ]
    dirs.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    for old in dirs[max(0, SPEC_CACHE_KEEP - 1) :]:
        shutil.rmtree(old, ignore_errors=True)


def prepare_speculative_cache(
    state: dict[str, Any],
    active_item: dict[str, Any],
    active_ref: str,
    *,
    skip_seeds: bool = False,
) -> dict[str, Any]:
    """Snapshot the active PR's head + verified seeds so non-active Track 1 slots can speculatively rebase."""
    ensure_mirror()
    head_sha = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", active_ref]).stdout.strip()
    tree_sha = git_tree_oid(active_ref)
    tersus_pin = git_read_pin(active_ref, "tersus")
    runtime_pin = git_read_pin(active_ref, "runtime")

    cache_dir = SPEC_CACHE_DIR / head_sha
    cache_dir.mkdir(parents=True, exist_ok=True)
    # Create bundle under clean ref refs/heads/spec-base
    run_cmd(["git", "-C", str(MIRROR_DIR), "update-ref", "refs/heads/spec-base", head_sha])
    bundle_path = cache_dir / "speculative.bundle"
    tmp_bundle = cache_dir / ".speculative.bundle.tmp"
    if tmp_bundle.exists():
        tmp_bundle.unlink()
    run_cmd(["git", "-C", str(MIRROR_DIR), "bundle", "create", str(tmp_bundle), "refs/heads/spec-base"])
    os.replace(tmp_bundle, bundle_path)

    if not skip_seeds:
        active_stage = STAGING_DIR / active_item["id"]
        master_dir = MASTER_CACHE_DIR / (state.get("master_sha") or "")
        for name, pin in (("tersus", tersus_pin), ("runtime", runtime_pin)):
            dest = cache_dir / f"{name}.ll"
            pin_dest = cache_dir / f"{name}.sha256"
            if dest.exists() and pin_dest.exists() and pin_dest.read_text(encoding="utf-8").strip().split()[0] == pin and sha256_file(dest) == pin:
                continue
            cand = active_stage / f"{name}.ll"
            if cand.exists() and sha256_file(cand) == pin:
                link_or_copy(cand, dest)
                pin_dest.write_text(f"{pin}  {name}.ll\n", encoding="utf-8")
                continue
            mcand = master_dir / f"{name}.ll"
            if mcand.exists() and sha256_file(mcand) == pin:
                link_or_copy(mcand, dest)
                pin_dest.write_text(f"{pin}  {name}.ll\n", encoding="utf-8")
                continue
            ensure_master_seed(cache_dir, name, pin)

    meta = {
        "item_id": active_item["id"],
        "pr_number": active_item.get("pr_number"),
        "branch": active_item["branch"],
        "head_sha": head_sha,
        "tree_sha": tree_sha,
        "base_master_sha": state.get("master_sha"),
        "tersus_pin": tersus_pin,
        "runtime_pin": runtime_pin,
        "bundle": str(bundle_path),
        "tersus_ll": str(cache_dir / "tersus.ll"),
        "runtime_ll": str(cache_dir / "runtime.ll"),
        "cached_at": utc_now(),
    }
    (cache_dir / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")

    latest_link = SPEC_CACHE_DIR / "latest"
    tmp_link = SPEC_CACHE_DIR / ".latest.tmp"
    if tmp_link.is_symlink() or tmp_link.exists():
        tmp_link.unlink()
    os.symlink(head_sha, tmp_link)
    os.replace(tmp_link, latest_link)
    prune_spec_cache(head_sha)

    active_item["published_tree_sha"] = tree_sha
    active_item["published_tersus_pin"] = tersus_pin
    active_item["published_runtime_pin"] = runtime_pin

    # Split healthy (non-repair) non-active Track 1 slots into:
    #   - 1 Master-hedge lane (prefers an already-validated slot on master_sha -> instant publish on yield)
    #   - Up to SPEC_FANOUT (default 5) Speculative hop-1 lanes (rebase onto active PR head_sha -> <1s publish on merge)
    #   - Repair slots (`needs_fix` / `pinned_repair`) are excluded so stuck repairs never steal speculative slots!
    non_active = [
        it for it in state["track1"]
        if it["id"] != active_item["id"] and not _is_repair_slot(it)
    ]
    master_sha = state.get("master_sha")
    for it in non_active:
        if it.get("status") == "validated" and it.get("base_sha") == master_sha:
            backup_master_staging(it)

    hedge_id: str | None = None
    spec_pick_ids: set[str] = set()
    if len(non_active) == 1:
        spec_pick_ids.add(non_active[0]["id"])
    elif len(non_active) >= 2:
        validated_on_master = [
            it for it in non_active
            if it.get("status") == "validated" and it.get("base_sha") == master_sha
        ]
        # Prefer keeping one already-validated slot untouched as the instant master hedge.
        if validated_on_master:
            hedge_id = validated_on_master[0]["id"]
        else:
            # Keep the last healthy non-active slot as master hedge so earlier slots speculate first.
            hedge_id = non_active[-1]["id"]
        spec_candidates = [it for it in non_active if it["id"] != hedge_id]
        max_spec = 1 if len(non_active) == 2 else max(1, SPEC_FANOUT)
        for it in spec_candidates[:max_spec]:
            spec_pick_ids.add(it["id"])

    armed: list[str] = []
    hedged: list[str] = []
    for it in state["track1"]:
        if it["id"] == active_item["id"]:
            clear_speculative_fields(it)
            continue
        if it["id"] in spec_pick_ids:
            if it.get("spec_target_sha") != head_sha:
                it["spec_target_item_id"] = active_item["id"]
                it["spec_target_sha"] = head_sha
                it["spec_hop"] = 1
                it["spec_status"] = "needs_rebase"
                it["spec_head_sha"] = None
                it["spec_validated_at"] = None
                armed.append(it["id"])
        else:
            # Master-hedge (or hop-2 reserve) slot: clear speculative targeting so it stays/rebases on master_sha
            clear_speculative_fields(it)
            hedged.append(it["id"])

    log_event(
        "speculative_cache_ready",
        {
            "active_item_id": active_item["id"],
            "head_sha": head_sha,
            "tree_sha": tree_sha,
            "armed": armed,
            "master_hedge": hedged,
        },
    )
    return meta


def prepare_hop2_speculative_cache(
    state: dict[str, Any],
    hop1_item: dict[str, Any],
    hop1_ref: str,
    *,
    skip_seeds: bool = False,
) -> dict[str, Any] | None:
    """Snapshot a validated hop-1 speculative slot B so an idle Track 1 slot C can pipeline A -> B -> C."""
    active_id = state.get("active_item_id")
    if not active_id or hop1_item["id"] == active_id:
        return None
    master_sha = state.get("master_sha")
    # Find a non-active, non-hop1 slot that is NOT our sole validated master hedge and not already speculating
    non_active = [it for it in state["track1"] if it["id"] not in (active_id, hop1_item["id"])]
    validated_hedges = [
        it for it in non_active
        if it.get("status") == "validated" and it.get("base_sha") == master_sha and not it.get("spec_status")
    ]
    sole_hedge_id = validated_hedges[0]["id"] if len(validated_hedges) == 1 else None
    hop2_candidates = [
        it for it in non_active
        if it["id"] != sole_hedge_id and not it.get("spec_status")
    ]
    if not hop2_candidates:
        return None

    ensure_mirror()
    head_sha = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", hop1_ref]).stdout.strip()
    tree_sha = git_tree_oid(hop1_ref)
    tersus_pin = git_read_pin(hop1_ref, "tersus")
    runtime_pin = git_read_pin(hop1_ref, "runtime")

    cache_dir = SPEC_CACHE_DIR / head_sha
    cache_dir.mkdir(parents=True, exist_ok=True)
    run_cmd(["git", "-C", str(MIRROR_DIR), "update-ref", "refs/heads/spec-base", head_sha])
    bundle_path = cache_dir / "speculative.bundle"
    tmp_bundle = cache_dir / ".speculative.bundle.tmp"
    if tmp_bundle.exists():
        tmp_bundle.unlink()
    run_cmd(["git", "-C", str(MIRROR_DIR), "bundle", "create", str(tmp_bundle), "refs/heads/spec-base"])
    os.replace(tmp_bundle, bundle_path)

    if not skip_seeds:
        spec_stage = STAGING_DIR / hop1_item["id"] / "speculative"
        parent_cache = SPEC_CACHE_DIR / (hop1_item.get("spec_target_sha") or "")
        master_dir = MASTER_CACHE_DIR / (master_sha or "")
        for name, pin in (("tersus", tersus_pin), ("runtime", runtime_pin)):
            dest = cache_dir / f"{name}.ll"
            pin_dest = cache_dir / f"{name}.sha256"
            if dest.exists() and pin_dest.exists() and pin_dest.read_text(encoding="utf-8").strip().split()[0] == pin and sha256_file(dest) == pin:
                continue
            for cand in (spec_stage / f"{name}.ll", parent_cache / f"{name}.ll", master_dir / f"{name}.ll"):
                if cand.exists() and sha256_file(cand) == pin:
                    link_or_copy(cand, dest)
                    pin_dest.write_text(f"{pin}  {name}.ll\n", encoding="utf-8")
                    break
            else:
                ensure_master_seed(cache_dir, name, pin)

    target_slot = hop2_candidates[0]
    target_slot["spec_target_item_id"] = hop1_item["id"]
    target_slot["spec_target_sha"] = head_sha
    target_slot["spec_hop"] = 2
    target_slot["spec_status"] = "needs_rebase"
    target_slot["spec_head_sha"] = None
    target_slot["spec_validated_at"] = None

    meta = {
        "hop": 2,
        "item_id": hop1_item["id"],
        "head_sha": head_sha,
        "tree_sha": tree_sha,
        "armed_hop2": target_slot["id"],
        "bundle": str(bundle_path),
    }
    log_event("speculative_hop2_armed", meta)
    return meta


def reparent_speculative_onto_master(
    state: dict[str, Any],
    item: dict[str, Any],
    old_base_sha: str,
    new_master_sha: str,
) -> dict[str, Any]:
    """Mechanically reparent a speculatively-validated branch from old_base_sha onto new_master_sha when trees match."""
    ensure_mirror()
    old_tree = git_tree_oid(old_base_sha)
    new_tree = git_tree_oid(new_master_sha)
    if old_tree != new_tree:
        raise RuntimeError(
            f"Tree mismatch between speculative base {old_base_sha[:8]} ({old_tree[:8]}) "
            f"and merged master {new_master_sha[:8]} ({new_tree[:8]})"
        )

    item_id = item["id"]
    branch = item["branch"]
    spec_ref = f"refs/train-spec/{item_id}/{branch}"
    spec_head = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", spec_ref]).stdout.strip()
    spec_head_tree = git_tree_oid(spec_ref)

    commits = (
        run_cmd(["git", "-C", str(MIRROR_DIR), "rev-list", "--reverse", f"{old_base_sha}..{spec_ref}"])
        .stdout.strip()
        .splitlines()
    )
    if not commits:
        raise RuntimeError(f"Speculative branch {item_id} has 0 commits ahead of {old_base_sha[:8]}")

    parent = new_master_sha
    for c in commits:
        ctree = git_tree_oid(c)
        meta_raw = run_cmd(
            ["git", "-C", str(MIRROR_DIR), "show", "-s", "--date=raw", "--format=%an%x00%ae%x00%ad%x00%B", c]
        ).stdout
        an, ae, ad, msg = meta_raw.split("\x00", 3)
        env = os.environ.copy()
        env["GIT_AUTHOR_NAME"] = an
        env["GIT_AUTHOR_EMAIL"] = ae
        env["GIT_AUTHOR_DATE"] = ad
        env["GIT_COMMITTER_NAME"] = an
        env["GIT_COMMITTER_EMAIL"] = ae
        env["GIT_COMMITTER_DATE"] = ad
        res = subprocess.run(
            ["git", "-C", str(MIRROR_DIR), "commit-tree", ctree, "-p", parent],
            input=msg,
            text=True,
            check=True,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        parent = res.stdout.strip()

    new_head = parent
    if git_tree_oid(new_head) != spec_head_tree:
        raise RuntimeError("Reparented head tree does not match speculative head tree")

    train_ref = f"refs/train/{item_id}/{branch}"
    run_cmd(["git", "-C", str(MIRROR_DIR), "update-ref", train_ref, new_head])

    # Stage reparented bundle + speculative seeds into staging/<item_id>/
    stage_dir = STAGING_DIR / item_id
    spec_stage = stage_dir / "speculative"
    stage_dir.mkdir(parents=True, exist_ok=True)
    tmp_bundle = stage_dir / ".pr.bundle.tmp"
    if tmp_bundle.exists():
        tmp_bundle.unlink()
    run_cmd(
        ["git", "-C", str(MIRROR_DIR), "bundle", "create", str(tmp_bundle), f"{new_master_sha}..{train_ref}"]
    )
    os.replace(tmp_bundle, stage_dir / "pr.bundle")

    # Replace seeds from speculative staging (clear stale master-based seeds first)
    for seed_name in ("tersus.ll", "runtime.ll"):
        dst = stage_dir / seed_name
        if dst.exists():
            dst.unlink()
        src = spec_stage / seed_name
        if src.exists():
            link_or_copy(src, dst)
    body_src = spec_stage / "body.md"
    if body_src.exists():
        link_or_copy(body_src, stage_dir / "body.md")
        item["body_file"] = str(stage_dir / "body.md")
    replies_src = spec_stage / "pending_replies.json"
    replies_dst = stage_dir / "pending_replies.json"
    if replies_src.exists():
        txt = replies_src.read_text(encoding="utf-8")
        for n in (40, 12, 8):
            txt = txt.replace(spec_head[:n], new_head[:n])
        if replies_dst.exists():
            replies_dst.unlink()
        replies_dst.write_text(txt, encoding="utf-8")
    elif replies_dst.exists():
        replies_dst.unlink()

    item["base_sha"] = new_master_sha
    item["head_sha"] = new_head
    item["status"] = "validated"
    item["validated_at"] = item.get("spec_validated_at") or utc_now()
    item["validated_summary"] = (
        f"[speculative reparent from {old_base_sha[:8]}->{new_master_sha[:8]}] "
        + (item.get("spec_validated_summary") or "")
    ).strip()
    item.pop("master_backup", None)
    clear_speculative_fields(item)

    log_event(
        "speculative_reparented",
        {
            "item_id": item_id,
            "branch": branch,
            "old_base": old_base_sha,
            "new_master": new_master_sha,
            "old_spec_head": spec_head,
            "new_head": new_head,
            "tree_sha": spec_head_tree,
        },
    )
    return {
        "item_id": item_id,
        "old_spec_head": spec_head,
        "new_head": new_head,
        "new_master": new_master_sha,
        "tree_sha": spec_head_tree,
    }


def git_read_pin(ref: str, name: str) -> str:
    res = run_cmd(["git", "-C", str(MIRROR_DIR), "show", f"{ref}:tersus/bootstrap/{name}.sha256"])
    token = res.stdout.strip().split()[0]
    if len(token) != 64:
        raise RuntimeError(f"Unexpected sha256 pin for {name} at {ref}: {token!r}")
    return token


def find_cached_seed_locally(name: str, pin: str) -> Path | None:
    if not MASTER_CACHE_DIR.exists():
        return None
    for entry in MASTER_CACHE_DIR.iterdir():
        if not entry.is_dir() or entry.is_symlink():
            continue
        pin_file = entry / f"{name}.sha256"
        seed_file = entry / f"{name}.ll"
        if pin_file.exists() and seed_file.exists():
            if pin_file.read_text(encoding="utf-8").strip().split()[0] == pin:
                if sha256_file(seed_file) == pin:
                    return seed_file
    return None


def ensure_master_seed(cache_dir: Path, name: str, pin: str) -> Path:
    dest = cache_dir / f"{name}.ll"
    pin_dest = cache_dir / f"{name}.sha256"
    if dest.exists() and pin_dest.exists():
        if pin_dest.read_text(encoding="utf-8").strip().split()[0] == pin and sha256_file(dest) == pin:
            return dest

    existing = find_cached_seed_locally(name, pin)
    if existing and existing != dest:
        try:
            if dest.exists():
                dest.unlink()
            os.link(existing, dest)
        except OSError:
            shutil.copy2(existing, dest)
        pin_dest.write_text(f"{pin}  {name}.ll\n", encoding="utf-8")
        return dest

    tag = f"bootstrap-{pin[:12]}"
    tmp = cache_dir / f".{name}.ll.tmp"
    if tmp.exists():
        tmp.unlink()
    run_cmd(
        [
            "gh",
            "release",
            "download",
            tag,
            "-R",
            REPO,
            "-p",
            f"{name}.ll",
            "-O",
            str(tmp),
            "--clobber",
        ]
    )
    got = sha256_file(tmp)
    if got != pin:
        tmp.unlink(missing_ok=True)
        raise RuntimeError(f"Downloaded {name}.ll from {tag} had sha256 {got}, expected {pin}")
    os.replace(tmp, dest)
    pin_dest.write_text(f"{pin}  {name}.ll\n", encoding="utf-8")
    return dest


def prune_master_cache(keep_sha: str) -> None:
    dirs = [
        p
        for p in MASTER_CACHE_DIR.iterdir()
        if p.is_dir() and not p.is_symlink() and p.name != keep_sha
    ]
    dirs.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    for old in dirs[max(0, MASTER_CACHE_KEEP - 1) :]:
        shutil.rmtree(old, ignore_errors=True)


def sync_master(state: dict[str, Any], *, skip_seeds: bool = False) -> dict[str, Any]:
    ensure_mirror()
    run_cmd(["git", "-C", str(MIRROR_DIR), "fetch", "origin", "+refs/heads/master:refs/heads/master", "--prune"])
    sha = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", "refs/heads/master"]).stdout.strip()
    tersus_pin = git_read_pin("refs/heads/master", "tersus")
    runtime_pin = git_read_pin("refs/heads/master", "runtime")

    cache_dir = MASTER_CACHE_DIR / sha
    cache_dir.mkdir(parents=True, exist_ok=True)
    bundle_path = cache_dir / "master.bundle"
    if not bundle_path.exists():
        tmp_bundle = cache_dir / ".master.bundle.tmp"
        if tmp_bundle.exists():
            tmp_bundle.unlink()
        run_cmd(["git", "-C", str(MIRROR_DIR), "bundle", "create", str(tmp_bundle), "refs/heads/master"])
        os.replace(tmp_bundle, bundle_path)

    if not skip_seeds:
        ensure_master_seed(cache_dir, "tersus", tersus_pin)
        ensure_master_seed(cache_dir, "runtime", runtime_pin)

    meta = {
        "sha": sha,
        "tersus_pin": tersus_pin,
        "runtime_pin": runtime_pin,
        "bundle": str(bundle_path),
        "tersus_ll": str(cache_dir / "tersus.ll"),
        "runtime_ll": str(cache_dir / "runtime.ll"),
        "cached_at": utc_now(),
    }
    (cache_dir / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")

    latest_link = MASTER_CACHE_DIR / "latest"
    tmp_link = MASTER_CACHE_DIR / ".latest.tmp"
    if tmp_link.is_symlink() or tmp_link.exists():
        tmp_link.unlink()
    os.symlink(sha, tmp_link)
    os.replace(tmp_link, latest_link)

    prune_master_cache(sha)

    prev_sha = state.get("master_sha")
    changed = prev_sha != sha
    state["master_sha"] = sha
    state["master_tersus_pin"] = tersus_pin
    state["master_runtime_pin"] = runtime_pin
    state["master_synced_at"] = utc_now()

    invalidated: list[str] = []
    if changed:
        for item in state["track1"]:
            if item["id"] == state.get("active_item_id"):
                # Active PR is evaluated by poll_active (it might be cleanly mergeable
                # onto a docs-only commit or might need rebase if conflicting).
                continue
            if item.get("base_sha") != sha:
                item["status"] = "needs_rebase"
                item["validated_at"] = None
                invalidated.append(item["id"])
        log_event(
            "master_advanced",
            {"prev_sha": prev_sha, "new_sha": sha, "invalidated_track1": invalidated},
        )

    return {
        "changed": changed,
        "prev_sha": prev_sha,
        "master_sha": sha,
        "cache_dir": str(cache_dir),
        "tersus_pin": tersus_pin,
        "runtime_pin": runtime_pin,
        "invalidated_track1": invalidated,
    }


def item_reviews(item: dict[str, Any]) -> list[dict[str, Any]]:
    """Return the list of completed independent subagent reviews recorded on an item."""
    revs = item.get("reviews")
    if isinstance(revs, list):
        return revs
    # Legacy single-review items (before multi-review list existed): treat a
    # recorded passed review_summary as 1 independent review.
    summary = (item.get("review_summary") or "").strip()
    if item.get("review_status") == "passed" and summary:
        return [{"summary": summary, "reviewed_at": item.get("reviewed_at")}]
    return []


def item_review_count(item: dict[str, Any]) -> int:
    return len(item_reviews(item))


def is_review_ready(item: dict[str, Any]) -> bool:
    """True when the item has passed REQUIRED_REVIEWS independent subagent reviews (or predates the gate)."""
    if "reviews" not in item and "review_status" not in item:
        return True
    return item.get("review_status") == "passed" and item_review_count(item) >= REQUIRED_REVIEWS


def parse_depends_on(raw: Any) -> list[str]:
    """Parse depends_on from None, a single ID, comma/whitespace-separated string, or a list of IDs."""
    if not raw:
        return []
    tokens: list[str] = []
    items = raw if isinstance(raw, (list, tuple, set)) else [raw]
    for entry in items:
        if entry is None:
            continue
        for part in re.split(r"[,\s]+", str(entry).strip()):
            part = part.strip()
            if part and part not in tokens:
                tokens.append(part)
    return tokens


def normalize_depends_on(raw: Any) -> str | list[str] | None:
    """Canonical state representation: None for 0 deps, str for 1 dep, list[str] for >=2 deps."""
    deps = parse_depends_on(raw)
    if not deps:
        return None
    if len(deps) == 1:
        return deps[0]
    return deps


def item_dependencies(item: dict[str, Any]) -> list[str]:
    return parse_depends_on(item.get("depends_on"))


def pending_dependencies(state: dict[str, Any], item: dict[str, Any]) -> list[str]:
    return [d for d in item_dependencies(item) if not is_merged_id(state, d)]


def format_depends_on(raw: Any) -> str:
    return ",".join(parse_depends_on(raw))


def _is_repair_slot(item: dict[str, Any]) -> bool:
    """Return True for Track 1 items parked in repair (`needs_fix` or `pinned_repair`),
    which should not starve the TRACK1_SLOTS pool of actively racing PRs."""
    return item.get("status") == "needs_fix" or bool(item.get("pinned_repair"))


def _active_track1_count(state: dict[str, Any]) -> int:
    return sum(1 for it in state.get("track1", []) if not _is_repair_slot(it))


def _has_open_track1_slot(state: dict[str, Any]) -> bool:
    return _active_track1_count(state) < TRACK1_SLOTS and len(state.get("track1", [])) < TRACK1_MAX_TOTAL


def _track2_priority_key(
    state: dict[str, Any],
    item: dict[str, Any],
    fifo_idx: int,
    singletons_by_session: dict[str, int],
) -> tuple[int, int, int, int]:
    """Car-first + Codex-clean priority key for Track 2 promotion and Track 1.5 precheck.

    Lower tuple sorts first while preserving FIFO within each tier:
      Tier 0: explicit `priority_override` (e.g. fast-tracked CI-speed PRs).
      Tier 1: folded multi-PR Train Cars (`logical_pr_count > 1`), Codex-clean first, larger cars first.
      Tier 2: singletons, Codex-clean first, then FIFO.
    """
    pr_count = max(1, int(item.get("logical_pr_count") or 0), len(item.get("folded_items") or []))
    codex_clean = 0 if item.get("codex_precheck_status") in ("clean", "waived_limit") else 1
    if item.get("priority_override"):
        tier = 0
    elif pr_count > 1:
        tier = 1
    else:
        tier = 2
    return (tier, codex_clean, -pr_count, fifo_idx)


def _singletons_by_session(state: dict[str, Any]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for it in state.get("track2", []):
        if int(it.get("logical_pr_count") or 1) <= 1:
            sid = it.get("session_id") or ""
            if sid:
                counts[sid] = counts.get(sid, 0) + 1
    return counts


def promote_track2_to_track1(state: dict[str, Any]) -> list[str]:
    """Promote eligible Track 2 items into open Track 1 slots.

    Maintains up to TRACK1_SLOTS *healthy/active* Track 1 slots (exempting items
    parked in `needs_fix` or `pinned_repair`, capped at TRACK1_MAX_TOTAL total
    Track 1 items) so long repairs never starve active CI throughput.

    Orders candidates car-first & Codex-clean-first (`_track2_priority_key`) so
    folded multi-PR cars and already prechecked items promote ahead of foldable
    singletons from multi-PR sessions, while still enforcing session diversity
    in Pass 1 and falling back in Pass 2 so open slots never starve.
    """
    promoted: list[str] = []
    if not _has_open_track1_slot(state):
        return promoted

    def _is_eligible(it: dict[str, Any]) -> bool:
        return (
            not pending_dependencies(state, it)
            and is_review_ready(it)
            and not bool(it.get("hold_merge"))
        )

    def _do_promote(it: dict[str, Any]) -> None:
        it["promoted_at"] = utc_now()
        if it.get("base_sha") == state.get("master_sha") and it.get("status") == "validated":
            pass
        else:
            it["status"] = "needs_rebase"
            it["validated_at"] = None
        state["track1"].append(it)
        promoted.append(it["id"])
        log_event("promoted", {"item_id": it["id"], "branch": it["branch"], "slot": len(state["track1"])})

    sess_counts: dict[str, int] = {}
    for t1_item in state["track1"]:
        sid = t1_item.get("session_id") or ""
        if sid:
            sess_counts[sid] = sess_counts.get(sid, 0) + 1

    singles_map = _singletons_by_session(state)
    ranked_indices = sorted(
        range(len(state["track2"])),
        key=lambda idx: _track2_priority_key(state, state["track2"][idx], idx, singles_map),
    )
    promoted_indices: set[int] = set()

    # Pass 1: car-first + Codex-clean-first with session diversity
    for idx in ranked_indices:
        if not _has_open_track1_slot(state):
            break
        item = state["track2"][idx]
        if not _is_eligible(item):
            continue
        sid = item.get("session_id") or ""
        diverse_ok = (
            MAX_TRACK1_PER_SESSION <= 0
            or not sid
            or sess_counts.get(sid, 0) < MAX_TRACK1_PER_SESSION
            or bool(item.get("priority_override"))
        )
        if diverse_ok:
            _do_promote(item)
            promoted_indices.add(idx)
            if sid:
                sess_counts[sid] = sess_counts.get(sid, 0) + 1

    # Pass 2: priority-ordered fallback if open Track 1 slots remain
    if _has_open_track1_slot(state):
        for idx in ranked_indices:
            if idx in promoted_indices:
                continue
            if not _has_open_track1_slot(state):
                break
            item = state["track2"][idx]
            if _is_eligible(item):
                _do_promote(item)
                promoted_indices.add(idx)

    state["track2"] = [it for i, it in enumerate(state["track2"]) if i not in promoted_indices]
    return promoted


def github_release_has_asset(tag: str, asset_name: str) -> bool:
    res = run_cmd(
        ["gh", "release", "view", tag, "-R", REPO, "--json", "assets"],
        check=False,
    )
    if res.returncode != 0:
        return False
    try:
        data = json.loads(res.stdout)
    except json.JSONDecodeError:
        return False
    return any(a.get("name") == asset_name for a in data.get("assets", []))


def find_staged_seed(staging_dir: Path, name: str) -> Path | None:
    raw = staging_dir / f"{name}.ll"
    if raw.exists():
        return raw
    gz = staging_dir / f"{name}.ll.gz"
    if gz.exists():
        tmp = staging_dir / f".{name}.ll.gunzip"
        with gzip.open(gz, "rb") as fin, tmp.open("wb") as fout:
            shutil.copyfileobj(fin, fout)
        os.replace(tmp, raw)
        return raw
    return None


COMPILER_SEED_PREFIXES = (
    "tersus/compiler/",
    "tersus/lib/elaborate/",
    "tersus/lib/mir/",
    "tersus/lib/data/",
    "tersus/lib/parser/",
    "tersus/lib/std/",
)
STRUCTURAL_CLONE_DEF_RE = re.compile(r'^define\b[^@(]*@"?(?:[A-Za-z0-9]+_)?clone\.')


def git_read_file_optional(ref: str, rel_path: str) -> str | None:
    res = run_cmd(["git", "-C", str(MIRROR_DIR), "show", f"{ref}:{rel_path}"], check=False)
    return res.stdout if res.returncode == 0 else None


def compute_delta_tests(old_base: str | None, new_base: str) -> list[str]:
    """Return corpus/integration test files added or modified on master between old_base and new_base."""
    if not old_base or old_base == new_base:
        return []
    if not MIRROR_DIR.exists():
        return []
    res = run_cmd(
        [
            "git",
            "-C",
            str(MIRROR_DIR),
            "diff",
            "--name-only",
            "--diff-filter=AM",
            f"{old_base}..{new_base}",
            "--",
            "tersus/tests/corpus/",
            "tersus/tests/integration/",
        ],
        check=False,
    )
    if res.returncode != 0:
        return []
    return [line.strip() for line in res.stdout.splitlines() if line.strip()]


def verify_preflight_guards(
    base_sha: str,
    ref: str,
    seed_plan: list[dict[str, Any]],
    *,
    summary: str = "",
) -> dict[str, Any]:
    """Fast (<3s) mechanical pre-publish checks on bare mirror.git + staged tersus.ll.

    1. Static `perf_guard.py` lint over added `.tersus` lines in `base_sha..ref`.
    2. Staged `tersus.ll` IR size, `llvm.memcpy`, and zero-`clone.*` checks against `perf_budgets.json`.
    3. Stale `tersus.sha256` pin check when compiler/stdlib `.tersus` files changed (bypassable with
       `seed-unchanged` in commit message or validation summary for genuinely IR-neutral edits).
    """
    report: dict[str, Any] = {"lint": "skipped", "ir_preflight": "skipped", "pin_check": "ok"}

    # 1. Diff-scoped static perf_guard lint (using the branch's own perf_guard.py if present).
    pg_src = git_read_file_optional(ref, "tersus/scripts/perf_guard.py")
    if pg_src:
        pg_mod = types.ModuleType("_train_perf_guard")
        pg_mod.__file__ = "tersus/scripts/perf_guard.py"
        exec(compile(pg_src, "tersus/scripts/perf_guard.py", "exec"), pg_mod.__dict__)
        check_fn = getattr(pg_mod, "check_line_antipatterns", None)
        if callable(check_fn):
            diff = run_cmd(
                [
                    "git",
                    "-C",
                    str(MIRROR_DIR),
                    "diff",
                    "--unified=0",
                    f"{base_sha}..{ref}",
                    "--",
                    "tersus/lib",
                    "tersus/compiler",
                ]
            ).stdout
            cur_file = ""
            cur_line = 0
            issues: list[str] = []
            for line in diff.splitlines():
                if line.startswith("+++ b/"):
                    cur_file = line[6:]
                elif line.startswith("@@ "):
                    m = re.search(r"\+(\d+)", line)
                    if m:
                        cur_line = int(m.group(1))
                elif line.startswith("+") and not line.startswith("+++"):
                    if cur_file.endswith(".tersus"):
                        issues.extend(check_fn(cur_file, cur_line, line[1:]))
                    cur_line += 1
            if issues:
                sample = "\n  - ".join(issues[:10])
                raise RuntimeError(
                    f"Pre-publish perf_guard lint failed ({len(issues)} anti-pattern(s)):\n  - {sample}"
                )
            report["lint"] = "ok"

    # 2. Staged tersus.ll IR budget & zero-clone.* check before uploading 150 MB to GitHub.
    tersus_seed = next((s for s in seed_plan if s["name"] == "tersus"), None)
    if tersus_seed and tersus_seed.get("action") == "upload_needed" and tersus_seed.get("path"):
        budgets_raw = git_read_file_optional(ref, "tersus/bootstrap/perf_budgets.json")
        if budgets_raw:
            budgets = json.loads(budgets_raw)
            tb = budgets.get("ir_units", {}).get("tersus")
            if tb:
                ll_path = Path(tersus_seed["path"])
                sz = ll_path.stat().st_size
                mc = 0
                clones = 0
                with ll_path.open("rb") as f:
                    for raw_line in f:
                        mc += raw_line.count(b"llvm.memcpy")
                        if raw_line.startswith(b"define"):
                            if STRUCTURAL_CLONE_DEF_RE.match(raw_line.decode("utf-8", errors="replace")):
                                clones += 1
                ir_errors: list[str] = []
                if sz > tb["max_bytes"]:
                    ir_errors.append(f"tersus.ll size {sz:,} bytes > budget {tb['max_bytes']:,}")
                if mc > tb["max_memcpy"]:
                    ir_errors.append(f"tersus.ll llvm.memcpy {mc:,} > budget {tb['max_memcpy']:,}")
                if clones > 0:
                    ir_errors.append(f"tersus.ll defines {clones} retired structural clone.* helper(s)")
                if ir_errors:
                    raise RuntimeError(
                        "Pre-publish tersus.ll IR guard failed:\n  - " + "\n  - ".join(ir_errors)
                    )
                report["ir_preflight"] = {"bytes": sz, "memcpy": mc, "clones": clones}

    # 3. Stale tersus.sha256 pin check when compiler/stdlib .tersus sources changed.
    changed_files = [
        line.strip()
        for line in run_cmd(
            ["git", "-C", str(MIRROR_DIR), "diff", "--name-only", f"{base_sha}..{ref}"]
        ).stdout.splitlines()
        if line.strip()
    ]
    compiler_touched = [
        p for p in changed_files if p.endswith(".tersus") and p.startswith(COMPILER_SEED_PREFIXES)
    ]
    if (
        compiler_touched
        and tersus_seed
        and tersus_seed.get("action") in ("matches_master", "matches_spec_base")
    ):
        commit_msgs = run_cmd(
            ["git", "-C", str(MIRROR_DIR), "log", "--format=%B", f"{base_sha}..{ref}"]
        ).stdout
        combined = f"{commit_msgs}\n{summary}".lower()
        if "seed-unchanged" not in combined:
            sample = ", ".join(compiler_touched[:5])
            raise RuntimeError(
                f"Branch modifies compiler/stdlib sources ({sample}) without updating tersus/bootstrap/tersus.sha256. "
                f"Re-emit and pin T1==T2, or include `seed-unchanged` in the commit message / validation summary if IR is genuinely unchanged."
            )
        report["pin_check"] = "unchanged_acknowledged"

    # 4. One-way perf_budgets.json ratchet lock: refuse PRs that raise any max_* / bootstrap_max_rss_kb
    #    ceiling unless explicitly approved via `budget-increase-approved` in commit message / summary.
    if "tersus/bootstrap/perf_budgets.json" in changed_files:
        base_b_raw = git_read_file_optional(base_sha, "tersus/bootstrap/perf_budgets.json")
        head_b_raw = git_read_file_optional(ref, "tersus/bootstrap/perf_budgets.json")
        if base_b_raw and head_b_raw:
            base_b = json.loads(base_b_raw)
            head_b = json.loads(head_b_raw)
            raised: list[str] = []

            def _walk_ceilings(old_obj: Any, new_obj: Any, prefix: str = "") -> None:
                if isinstance(old_obj, dict) and isinstance(new_obj, dict):
                    for k, old_v in old_obj.items():
                        if k not in new_obj:
                            continue
                        new_v = new_obj[k]
                        path = f"{prefix}.{k}" if prefix else k
                        if isinstance(old_v, (int, float)) and isinstance(new_v, (int, float)) and not isinstance(old_v, bool):
                            is_ceiling = (
                                k.startswith("max_")
                                or prefix.startswith("bootstrap_max_rss_kb")
                                or prefix.startswith("bootstrap_max_val_run_s")
                                or prefix.startswith("bootstrap_max_val_encode_s")
                            )
                            if is_ceiling and new_v > old_v:
                                pct = ((new_v - old_v) / old_v * 100.0) if old_v else 100.0
                                raised.append(f"{path}: {old_v:,} -> {new_v:,} (+{pct:.1f}%)")
                        else:
                            _walk_ceilings(old_v, new_v, path)

            _walk_ceilings(base_b, head_b)
            if raised:
                commit_msgs = run_cmd(
                    ["git", "-C", str(MIRROR_DIR), "log", "--format=%B", f"{base_sha}..{ref}"]
                ).stdout
                combined = f"{commit_msgs}\n{summary}".lower()
                if "budget-increase-approved" not in combined:
                    sample = "\n  - ".join(raised[:12])
                    more = f"\n  (+{len(raised) - 12} more)" if len(raised) > 12 else ""
                    raise RuntimeError(
                        f"Pre-publish one-way perf_budgets.json lock failed ({len(raised)} ceiling(s) raised):\n  - {sample}{more}\n"
                        f"Fix the regression instead of raising perf_budgets.json, or include `budget-increase-approved` after explicit owner approval."
                    )
                report["budget_lock"] = f"increase_approved ({len(raised)})"
            else:
                report["budget_lock"] = "ratcheted_or_unchanged"

    # 5. GitHub Actions 20-runner post-prepare concurrency cap lock: refuse PRs that push
    #    corpus_shards + integration_buckets + bootstrap_units > 20 in .github/workflows/ci.yml.
    if ".github/workflows/ci.yml" in changed_files:
        wf_raw = git_read_file_optional(ref, ".github/workflows/ci.yml")
        if wf_raw:
            cm = re.search(r"^\s*shard:\s*\[([^\]]+)\]", wf_raw, re.MULTILINE)
            n_corpus = len([s for s in cm.group(1).split(",") if s.strip()]) if cm else 0
            n_integ = len(re.findall(r"^\s*-\s+shard:\s+integration-\S+$", wf_raw, re.MULTILINE))
            n_boot = len(re.findall(r"^\s*-\s+unit:\s+\S+$", wf_raw, re.MULTILINE))
            total_runners = n_corpus + n_integ + n_boot
            if total_runners > 20:
                raise RuntimeError(
                    f"Pre-publish CI runner-cap lock failed: {n_corpus} corpus + {n_integ} integration + {n_boot} bootstrap = {total_runners} > 20 post-prepare runners.\n"
                    f"Consolidate or rebalance buckets in .github/workflows/ci.yml / run_integration.py instead of exceeding the 20-runner cap."
                )
            report["ci_runner_cap"] = f"{total_runners}/20"

    # 6. CI latency guardrails:
    #    - Refuse unconditional full lib/elaborate compilation in CI integration scripts (must gate behind --with-*).
    #    - Refuse oversized (>2,000-line) single corpus CASE entries in tests/corpus/*.tests.
    for fp in changed_files:
        if fp.endswith(".sh") and (fp.startswith("tersus/scripts/") or fp.startswith("tersus/tests/integration/")):
            ci_refs = (git_read_file_optional(ref, ".github/workflows/ci.yml") or "") + "\n" + (git_read_file_optional(ref, "tersus/scripts/run_integration.py") or "")
            if os.path.basename(fp) not in ci_refs:
                continue
            sh_raw = git_read_file_optional(ref, fp)
            if sh_raw and ("lib/elaborate" in sh_raw or "elaborate.tersus" in sh_raw):
                in_opt_in = False
                for lineno, raw in enumerate(sh_raw.splitlines(), 1):
                    stripped = raw.strip()
                    if stripped.startswith("#"):
                        continue
                    if re.match(r"^if\b.*\$with_[a-z0-9_]+", stripped):
                        in_opt_in = True
                    elif stripped == "fi":
                        in_opt_in = False
                    if ("lib/elaborate" in stripped or "elaborate.tersus" in stripped) and not in_opt_in:
                        raise RuntimeError(
                            f"Pre-publish CI latency guard failed: {fp}:{lineno} references lib/elaborate outside an opt-in "
                            f"`if [[ $with_* ]]` block (duplicates full frontend F1 on every PR). Gate the overlay behind --with-*."
                        )
        if fp.startswith("tersus/tests/corpus/") and fp.endswith(".tests"):
            tc_raw = git_read_file_optional(ref, fp)
            if tc_raw:
                tc_lines = tc_raw.splitlines()
                starts = [i for i, l in enumerate(tc_lines) if l.startswith("CASE ")]
                starts.append(len(tc_lines))
                base_raw = git_read_file_optional(base_sha, fp) or ""
                base_sizes = {}
                if base_raw:
                    bl = base_raw.splitlines()
                    bs = [i for i, l in enumerate(bl) if l.startswith("CASE ")]
                    bs.append(len(bl))
                    for ba, bb in zip(bs, bs[1:]):
                        base_sizes[bl[ba]] = bb - ba
                for a, b in zip(starts, starts[1:]):
                    if b - a > 2000 and (b - a) > base_sizes.get(tc_lines[a], 0):
                        raise RuntimeError(
                            f"Pre-publish CI latency guard failed: {fp} introduces/grows an oversized {b - a}-line single CASE ({tc_lines[a]} > 2000 lines). "
                            f"Move huge examples to a dedicated integration test so 1-worker corpus shards stay balanced."
                        )

    # 7. Mechanical formatting guard on added/modified .tersus files (when check_format.py is present in repo):
    #    - Checks CRLF / trailing whitespace / missing trailing newline locally in <0.1s.
    #    - If TERSUS_FMT_BIN is configured, also runs `<TERSUS_FMT_BIN> fmt --check` on changed .tersus files.
    tersus_changed = [
        line.strip()
        for line in run_cmd(
            ["git", "-C", str(MIRROR_DIR), "diff", "--name-only", "--diff-filter=AM", f"{base_sha}..{ref}", "--", "*.tersus"],
            check=False,
        ).stdout.splitlines()
        if line.strip()
    ]
    if tersus_changed and git_read_file_optional(ref, "tersus/scripts/check_format.py"):
        fmt_issues: list[str] = []
        for fp in tersus_changed:
            raw = git_read_file_optional(ref, fp)
            if raw is None:
                continue
            if "\r\n" in raw:
                fmt_issues.append(f"{fp}: contains CRLF line endings")
            for idx_ln, ln in enumerate(raw.splitlines(), 1):
                if ln.endswith((" ", "\t")):
                    fmt_issues.append(f"{fp}:{idx_ln}: trailing whitespace")
                    break
        fmt_bin = os.environ.get("TERSUS_FMT_BIN", "").strip()
        if fmt_bin and Path(fmt_bin).is_file() and os.access(fmt_bin, os.X_OK):
            with tempfile.TemporaryDirectory(prefix="tersus-fmt-guard-") as td:
                td_path = Path(td)
                for fp in tersus_changed:
                    raw = git_read_file_optional(ref, fp)
                    if raw is None:
                        continue
                    dst = td_path / fp
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_text(raw, encoding="utf-8")
                    r = run_cmd([fmt_bin, "fmt", "--check", "--", str(dst)], check=False)
                    if r.returncode != 0:
                        fmt_issues.append(f"{fp}: failed `tersus fmt --check`")
        if fmt_issues:
            sample = "\n  - ".join(fmt_issues[:10])
            raise RuntimeError(
                f"Pre-publish .tersus formatting guard failed ({len(fmt_issues)} issue(s)):\n  - {sample}\n"
                f"Run `tersus fmt --write` and verify `python3 scripts/check_format.py ./tersus <base>` before staging."
            )
        report["format_guard"] = f"ok ({len(tersus_changed)} .tersus file(s))"

    return report


def verify_bundle_and_seeds(
    state: dict[str, Any],
    item: dict[str, Any],
    *,
    expected_head_sha: str | None = None,
    check_remote_releases: bool = True,
    summary: str = "",
) -> dict[str, Any]:
    ensure_mirror()
    item_id = item["id"]
    branch = item["branch"]
    staging_dir = STAGING_DIR / item_id
    bundle_path = staging_dir / "pr.bundle"
    if not bundle_path.exists():
        raise RuntimeError(f"Missing staged git bundle: {bundle_path}")

    ref = f"refs/train/{item_id}/{branch}"
    # Unbundle branch from bundle (supports refs/heads/<branch> or HEAD in bundle)
    ls_heads = run_cmd(["git", "-C", str(MIRROR_DIR), "bundle", "list-heads", str(bundle_path)]).stdout.strip().splitlines()
    src_ref = None
    for line in ls_heads:
        parts = line.split()
        if len(parts) >= 2 and parts[1] == f"refs/heads/{branch}":
            src_ref = parts[1]
            break
    if not src_ref:
        for line in ls_heads:
            parts = line.split()
            if len(parts) >= 2 and parts[1] == "HEAD":
                src_ref = "HEAD"
                break
    if not src_ref and len(ls_heads) == 1:
        src_ref = ls_heads[0].split()[1]
    if not src_ref:
        raise RuntimeError(
            f"Bundle {bundle_path} does not contain refs/heads/{branch} or HEAD (found: {ls_heads})"
        )

    run_cmd(["git", "-C", str(MIRROR_DIR), "fetch", str(bundle_path), f"+{src_ref}:{ref}"])
    actual_head = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", ref]).stdout.strip()
    if expected_head_sha and not actual_head.startswith(expected_head_sha):
        raise RuntimeError(
            f"Bundle head {actual_head} does not match expected head {expected_head_sha}"
        )

    master_sha = state.get("master_sha")
    if not master_sha:
        raise RuntimeError("master_sha not synced yet; run sync-master first")
    anc = run_cmd(
        ["git", "-C", str(MIRROR_DIR), "merge-base", "--is-ancestor", master_sha, ref],
        check=False,
    )
    if anc.returncode != 0:
        raise RuntimeError(
            f"Bundled branch {branch} ({actual_head[:8]}) is NOT rebased onto current master {master_sha[:8]}"
        )

    commit_count = int(
        run_cmd(["git", "-C", str(MIRROR_DIR), "rev-list", "--count", f"{master_sha}..{ref}"]).stdout.strip()
    )
    if commit_count <= 0:
        raise RuntimeError(f"Bundled branch {branch} has 0 commits ahead of master {master_sha[:8]}")

    # Check bootstrap seed pins
    seed_plan: list[dict[str, Any]] = []
    for name in ("tersus", "runtime"):
        pin = git_read_pin(ref, name)
        tag = f"bootstrap-{pin[:12]}"
        master_pin = state.get(f"master_{name}_pin")
        if pin == master_pin:
            seed_plan.append({"name": name, "pin": pin, "tag": tag, "action": "matches_master"})
            continue
        if check_remote_releases and github_release_has_asset(tag, f"{name}.ll"):
            seed_plan.append({"name": name, "pin": pin, "tag": tag, "action": "already_on_github"})
            continue
        staged = find_staged_seed(staging_dir, name)
        if not staged:
            raise RuntimeError(
                f"Branch pins {name}.sha256={pin} (tag {tag}), which is not on GitHub and missing at {staging_dir}/{name}.ll"
            )
        got = sha256_file(staged)
        if got != pin:
            raise RuntimeError(
                f"Staged {staged} has sha256 {got}, does not match branch pin {pin}"
            )
        seed_plan.append(
            {"name": name, "pin": pin, "tag": tag, "action": "upload_needed", "path": str(staged)}
        )

    preflight = verify_preflight_guards(master_sha, ref, seed_plan, summary=summary)
    return {
        "ref": ref,
        "head_sha": actual_head,
        "master_sha": master_sha,
        "commit_count": commit_count,
        "seeds": seed_plan,
        "preflight": preflight,
    }


def verify_speculative_bundle_and_seeds(
    state: dict[str, Any],
    item: dict[str, Any],
    onto_sha: str,
    *,
    expected_head_sha: str | None = None,
    check_remote_releases: bool = True,
    summary: str = "",
) -> dict[str, Any]:
    """Verify a speculatively-rebased bundle staged at staging/<id>/speculative/pr.bundle atop onto_sha."""
    ensure_mirror()
    item_id = item["id"]
    branch = item["branch"]
    spec_dir = STAGING_DIR / item_id / "speculative"
    bundle_path = spec_dir / "pr.bundle"
    if not bundle_path.exists():
        raise RuntimeError(f"Missing staged speculative bundle: {bundle_path}")

    ref = f"refs/train-spec/{item_id}/{branch}"
    ls_heads = run_cmd(["git", "-C", str(MIRROR_DIR), "bundle", "list-heads", str(bundle_path)]).stdout.strip().splitlines()
    src_ref = None
    for line in ls_heads:
        parts = line.split()
        if len(parts) >= 2 and parts[1] == f"refs/heads/{branch}":
            src_ref = parts[1]
            break
    if not src_ref:
        for line in ls_heads:
            parts = line.split()
            if len(parts) >= 2 and parts[1] == "HEAD":
                src_ref = "HEAD"
                break
    if not src_ref and len(ls_heads) == 1:
        src_ref = ls_heads[0].split()[1]
    if not src_ref:
        raise RuntimeError(f"Speculative bundle {bundle_path} does not contain refs/heads/{branch} or HEAD")

    run_cmd(["git", "-C", str(MIRROR_DIR), "fetch", str(bundle_path), f"+{src_ref}:{ref}"])
    actual_head = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", ref]).stdout.strip()
    if expected_head_sha and not actual_head.startswith(expected_head_sha):
        raise RuntimeError(
            f"Speculative bundle head {actual_head} does not match expected head {expected_head_sha}"
        )

    anc = run_cmd(
        ["git", "-C", str(MIRROR_DIR), "merge-base", "--is-ancestor", onto_sha, ref],
        check=False,
    )
    if anc.returncode != 0:
        raise RuntimeError(
            f"Speculative branch {branch} ({actual_head[:8]}) is NOT rebased onto speculative base {onto_sha[:8]}"
        )

    commit_count = int(
        run_cmd(["git", "-C", str(MIRROR_DIR), "rev-list", "--count", f"{onto_sha}..{ref}"]).stdout.strip()
    )
    if commit_count <= 0:
        raise RuntimeError(f"Speculative branch {branch} has 0 commits ahead of {onto_sha[:8]}")

    seed_plan: list[dict[str, Any]] = []
    for name in ("tersus", "runtime"):
        pin = git_read_pin(ref, name)
        base_pin = git_read_pin(onto_sha, name)
        tag = f"bootstrap-{pin[:12]}"
        if pin == base_pin:
            seed_plan.append({"name": name, "pin": pin, "tag": tag, "action": "matches_spec_base"})
            continue
        if check_remote_releases and github_release_has_asset(tag, f"{name}.ll"):
            seed_plan.append({"name": name, "pin": pin, "tag": tag, "action": "already_on_github"})
            continue
        staged = find_staged_seed(spec_dir, name)
        if not staged:
            raise RuntimeError(
                f"Speculative branch pins {name}.sha256={pin} (tag {tag}), missing at {spec_dir}/{name}.ll"
            )
        got = sha256_file(staged)
        if got != pin:
            raise RuntimeError(f"Staged {staged} has sha256 {got}, does not match branch pin {pin}")
        seed_plan.append({"name": name, "pin": pin, "tag": tag, "action": "upload_needed", "path": str(staged)})

    preflight = verify_preflight_guards(onto_sha, ref, seed_plan, summary=summary)
    return {
        "ref": ref,
        "head_sha": actual_head,
        "onto_sha": onto_sha,
        "commit_count": commit_count,
        "seeds": seed_plan,
        "preflight": preflight,
    }


def upload_needed_seeds(item: dict[str, Any], seed_plan: list[dict[str, Any]]) -> list[str]:
    uploaded: list[str] = []
    for s in seed_plan:
        if s["action"] != "upload_needed":
            continue
        tag = s["tag"]
        name = s["name"]
        path = s["path"]
        # Check if release exists (maybe with the other asset); if so upload asset, else create release
        view = run_cmd(["gh", "release", "view", tag, "-R", REPO], check=False)
        if view.returncode == 0:
            run_cmd(["gh", "release", "upload", tag, f"{path}#{name}.ll", "-R", REPO, "--clobber"])
        else:
            run_cmd(
                [
                    "gh",
                    "release",
                    "create",
                    tag,
                    f"{path}#{name}.ll",
                    "-R",
                    REPO,
                    "--title",
                    f"Bootstrap seed {tag}",
                    "--notes",
                    f"Published by tersus-merge-train for {item['id']} ({item['branch']}).",
                ]
            )
        uploaded.append(f"{tag}/{name}.ll")
        log_event("seed_uploaded", {"item_id": item["id"], "tag": tag, "asset": f"{name}.ll", "pin": s["pin"]})
    return uploaded


def find_open_pr_for_branch(branch: str) -> dict[str, Any] | None:
    res = run_cmd(
        [
            "gh",
            "pr",
            "list",
            "-R",
            REPO,
            "--state",
            "open",
            "--head",
            branch,
            "--json",
            "number,url,isDraft,title,headRefOid,baseRefName,labels",
        ]
    )
    prs = json.loads(res.stdout)
    return prs[0] if prs else None


_CODEX_PRECHECK_LABEL_ENSURED = False


def ci_supports_codex_precheck(master_sha: str | None) -> bool:
    """True once master's .github/workflows/ci.yml skips CI on the `codex-precheck` label."""
    env_override = os.environ.get("TERSUS_CODEX_PRECHECK")
    if env_override == "1":
        return True
    if env_override == "0":
        return False
    if not master_sha or not MIRROR_DIR.exists():
        return False
    ci_yml = git_read_file_optional(master_sha, ".github/workflows/ci.yml")
    return bool(ci_yml and CODEX_PRECHECK_LABEL in ci_yml)


def ensure_codex_precheck_label() -> None:
    global _CODEX_PRECHECK_LABEL_ENSURED
    if _CODEX_PRECHECK_LABEL_ENSURED:
        return
    run_cmd(
        [
            "gh",
            "label",
            "create",
            CODEX_PRECHECK_LABEL,
            "-R",
            REPO,
            "--color",
            "0e8a16",
            "--description",
            "Skip GitHub CI; run Codex review precheck only",
            "--force",
        ],
        check=False,
    )
    _CODEX_PRECHECK_LABEL_ENSURED = True


def _pr_has_label(pr_obj: dict[str, Any] | None, label_name: str) -> bool:
    if not pr_obj:
        return False
    labels = pr_obj.get("labels") or []
    for lb in labels:
        name = lb.get("name") if isinstance(lb, dict) else str(lb)
        if name == label_name:
            return True
    return False


def _commit_tree_sha(commit_sha: str | None) -> str | None:
    """Return the Git tree SHA for a commit in MIRROR_DIR, or None if unavailable."""
    if not commit_sha or not MIRROR_DIR.exists():
        return None
    res = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", f"{commit_sha}^{{tree}}"], check=False)
    if res.returncode != 0:
        return None
    tree = res.stdout.strip()
    return tree or None


def _is_codex_precheck_cleared(item: dict[str, Any], head_sha: str | None = None) -> bool:
    """True if this item has a clean/waived Codex precheck matching its current head SHA or exact tree SHA."""
    if item.get("codex_precheck_status") not in ("clean", "waived_limit"):
        return False
    hsha = head_sha or item.get("head_sha")
    if not hsha:
        return False
    if item.get("codex_precheck_sha") == hsha:
        return True
    pre_tree = item.get("codex_precheck_tree_sha")
    if pre_tree:
        cur_tree = _commit_tree_sha(hsha)
        if cur_tree and cur_tree == pre_tree:
            return True
    return False


def _requires_codex_precheck_before_ci(state: dict[str, Any], item: dict[str, Any]) -> bool:
    """Gate re-publication after Codex findings on `codex-precheck` clearing the revised SHA/tree first (0 CI runners)."""
    if not ci_supports_codex_precheck(state.get("master_sha")):
        return False
    had_findings = bool(
        item.get("had_codex_findings")
        or item.get("require_codex_precheck")
        or item.get("last_codex_status") == "findings"
        or item.get("codex_precheck_status") == "findings"
    )
    if not had_findings:
        return False
    return not _is_codex_precheck_cleared(item)


def open_codex_precheck_pr(state: dict[str, Any], item: dict[str, Any]) -> dict[str, Any]:
    """Open or update a non-active Track 1 PR with label `codex-precheck` (0 CI runners, parallel Codex review)."""
    master_sha = state.get("master_sha")
    if not ci_supports_codex_precheck(master_sha):
        return {"prechecked": False, "reason": "ci_not_enabled"}
    if item["id"] == state.get("active_item_id"):
        return {"prechecked": False, "reason": "already_active"}
    if item.get("status") != "validated" or item.get("base_sha") != master_sha:
        return {"prechecked": False, "reason": "not_validated_on_master"}
    if item.get("hold_merge"):
        return {"prechecked": False, "reason": "hold_merge"}

    head_sha = item.get("head_sha")
    if head_sha and item.get("codex_precheck_sha") == head_sha and item.get("pr_number"):
        return {"prechecked": False, "reason": "already_prechecked_on_head"}

    verified = verify_bundle_and_seeds(
        state,
        item,
        expected_head_sha=head_sha,
        summary=item.get("validated_summary", ""),
    )
    head_sha = verified["head_sha"]
    ref = verified["ref"]
    branch = item["branch"]

    ensure_codex_precheck_label()
    existing = find_open_pr_for_branch(branch)
    # Add `codex-precheck` BEFORE pushing to an existing PR so `pull_request: synchronize` sees the label and skips CI!
    if existing and not _pr_has_label(existing, CODEX_PRECHECK_LABEL):
        run_cmd(["gh", "pr", "edit", str(existing["number"]), "-R", REPO, "--add-label", CODEX_PRECHECK_LABEL])

    run_cmd(["git", "-C", str(MIRROR_DIR), "push", "origin", f"+{ref}:refs/heads/{branch}"])

    body_path = Path(item["body_file"]) if item.get("body_file") else (STAGING_DIR / item["id"] / "body.md")
    if not body_path.exists():
        body_path.parent.mkdir(parents=True, exist_ok=True)
        body_path.write_text(
            f"{item['title']}\n\nPublished via tersus-merge-train ({item['id']}).\n",
            encoding="utf-8",
        )

    if existing:
        pr_number = int(existing["number"])
        pr_url = existing["url"]
        edit_cmd = ["gh", "pr", "edit", str(pr_number), "-R", REPO]
        needs_edit = False
        if existing.get("baseRefName") and existing.get("baseRefName") != "master":
            edit_cmd += ["--base", "master"]
            needs_edit = True
        if item.get("title") and existing.get("title") != item["title"]:
            edit_cmd += ["--title", item["title"]]
            needs_edit = True
        if item.get("body_file") and Path(item["body_file"]).exists():
            edit_cmd += ["--body-file", item["body_file"]]
            needs_edit = True
        if needs_edit:
            run_cmd(edit_cmd)
        pending_replies = STAGING_DIR / item["id"] / "pending_replies.json"
        if pending_replies.exists():
            replies = json.loads(pending_replies.read_text(encoding="utf-8"))
            resolve_threads_api(replies)
            pending_replies.unlink(missing_ok=True)
        run_cmd(["gh", "pr", "comment", str(pr_number), "-R", REPO, "--body", "@codex review"])
        item["codex_triggered_for_sha"] = head_sha
    else:
        create_res = run_cmd(
            [
                "gh",
                "pr",
                "create",
                "-R",
                REPO,
                "--base",
                "master",
                "--head",
                branch,
                "--label",
                CODEX_PRECHECK_LABEL,
                "--title",
                item["title"],
                "--body-file",
                str(body_path),
            ]
        )
        pr_url = create_res.stdout.strip().splitlines()[-1].strip()
        pr_number = int(pr_url.rstrip("/").split("/")[-1])

    item["pr_number"] = pr_number
    item["existing_pr"] = pr_number
    item["pr_url"] = pr_url
    item["head_sha"] = head_sha
    item["codex_precheck_sha"] = head_sha
    pre_tree = _commit_tree_sha(head_sha)
    if pre_tree:
        item["codex_precheck_tree_sha"] = pre_tree
    item["codex_precheck_status"] = "pending"
    item["codex_precheck_at"] = utc_now()
    log_event(
        "codex_precheck_opened",
        {"item_id": item["id"], "branch": branch, "pr_number": pr_number, "head_sha": head_sha},
    )
    return {
        "prechecked": True,
        "item_id": item["id"],
        "pr_number": pr_number,
        "pr_url": pr_url,
        "head_sha": head_sha,
    }


def open_track15_codex_precheck_pr(state: dict[str, Any], item: dict[str, Any]) -> dict[str, Any]:
    """Open or update a Track 1.5 (Track 2 head) PR with label `codex-precheck` (0 CI runners, 0 seed uploads).

    Runs `@codex review` on clean-merging staged Track 2 bundles *before* they promote to Track 1 so genuine
    P1/P2 findings are fixed while the item is still in Track 2 rather than burning Track 1 or CI capacity.
    """
    master_sha = state.get("master_sha")
    if not ci_supports_codex_precheck(master_sha):
        return {"prechecked": False, "reason": "ci_not_enabled"}
    if not master_sha or not MIRROR_DIR.exists():
        return {"prechecked": False, "reason": "no_master"}
    if item.get("hold_merge"):
        return {"prechecked": False, "reason": "hold_merge"}
    if pending_dependencies(state, item) or not is_review_ready(item):
        return {"prechecked": False, "reason": "not_eligible"}

    bundle_path = STAGING_DIR / item["id"] / "pr.bundle"
    if not bundle_path.exists():
        return {"prechecked": False, "reason": "no_staged_bundle"}

    lh = run_cmd(["git", "bundle", "list-heads", str(bundle_path)], check=False)
    if lh.returncode != 0 or not lh.stdout.strip():
        return {"prechecked": False, "reason": "invalid_bundle"}
    bref = lh.stdout.strip().splitlines()[0].split()[1]
    tmp_ref = f"refs/train/precheck/{item['id']}"
    fr = run_cmd(["git", "-C", str(MIRROR_DIR), "fetch", str(bundle_path), f"+{bref}:{tmp_ref}"], check=False)
    if fr.returncode != 0:
        return {"prechecked": False, "reason": "bundle_fetch_failed"}

    head_sha = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", tmp_ref]).stdout.strip()
    if item.get("codex_precheck_sha") == head_sha and item.get("pr_number"):
        return {"prechecked": False, "reason": "already_prechecked_on_head"}

    # Determine PR target base: use `master` when merge-tree is clean; otherwise push the bundle's own
    # base commit to a temporary `precheck-base/<MT-ID>` branch so GitHub renders the exact conflict-free
    # diff and `@codex review` runs at 0 CI cost while the PR is still in Track 2!
    mt = run_cmd(
        ["git", "-C", str(MIRROR_DIR), "merge-tree", "--write-tree", master_sha, head_sha],
        check=False,
    )
    target_base_branch = "master"
    if mt.returncode != 0:
        item["precheck_conflict"] = True
        pre_base_sha = item.get("base_sha")
        if pre_base_sha:
            vbase = run_cmd(
                ["git", "-C", str(MIRROR_DIR), "rev-parse", "--verify", "--quiet", f"{pre_base_sha}^{{commit}}"],
                check=False,
            )
            if vbase.returncode != 0:
                pre_base_sha = None
        if not pre_base_sha:
            mb = run_cmd(["git", "-C", str(MIRROR_DIR), "merge-base", master_sha, head_sha], check=False)
            if mb.returncode == 0 and mb.stdout.strip():
                pre_base_sha = mb.stdout.strip()
        if not pre_base_sha or pre_base_sha == head_sha:
            return {"prechecked": False, "reason": "conflicting"}
        target_base_branch = f"precheck-base/{item['id']}"
        run_cmd(["git", "-C", str(MIRROR_DIR), "push", "origin", f"+{pre_base_sha}:refs/heads/{target_base_branch}"])
        item["precheck_base_branch"] = target_base_branch
    else:
        item["precheck_conflict"] = False
        item.pop("precheck_base_branch", None)

    branch = item["branch"]
    ensure_codex_precheck_label()
    existing = find_open_pr_for_branch(branch)
    # Add `codex-precheck` BEFORE pushing to an existing PR so `pull_request: synchronize` skips CI!
    if existing and not _pr_has_label(existing, CODEX_PRECHECK_LABEL):
        run_cmd(["gh", "pr", "edit", str(existing["number"]), "-R", REPO, "--add-label", CODEX_PRECHECK_LABEL])

    run_cmd(["git", "-C", str(MIRROR_DIR), "push", "origin", f"+{tmp_ref}:refs/heads/{branch}"])

    body_path = Path(item["body_file"]) if item.get("body_file") else (STAGING_DIR / item["id"] / "body.md")
    if not body_path.exists():
        body_path.parent.mkdir(parents=True, exist_ok=True)
        body_path.write_text(
            f"{item['title']}\n\nTrack 1.5 Codex precheck via tersus-merge-train ({item['id']}).\n",
            encoding="utf-8",
        )

    if existing:
        pr_number = int(existing["number"])
        pr_url = existing["url"]
        edit_cmd = ["gh", "pr", "edit", str(pr_number), "-R", REPO]
        needs_edit = False
        if existing.get("baseRefName") and existing.get("baseRefName") != target_base_branch:
            edit_cmd += ["--base", target_base_branch]
            needs_edit = True
        if item.get("title") and existing.get("title") != item["title"]:
            edit_cmd += ["--title", item["title"]]
            needs_edit = True
        if item.get("body_file") and Path(item["body_file"]).exists():
            edit_cmd += ["--body-file", item["body_file"]]
            needs_edit = True
        if needs_edit:
            run_cmd(edit_cmd)
        pending_replies = STAGING_DIR / item["id"] / "pending_replies.json"
        if pending_replies.exists():
            replies = json.loads(pending_replies.read_text(encoding="utf-8"))
            resolve_threads_api(replies)
            pending_replies.unlink(missing_ok=True)
        run_cmd(["gh", "pr", "comment", str(pr_number), "-R", REPO, "--body", "@codex review"])
        item["codex_triggered_for_sha"] = head_sha
    else:
        create_res = run_cmd(
            [
                "gh",
                "pr",
                "create",
                "-R",
                REPO,
                "--base",
                target_base_branch,
                "--head",
                branch,
                "--label",
                CODEX_PRECHECK_LABEL,
                "--title",
                item["title"],
                "--body-file",
                str(body_path),
            ]
        )
        pr_url = create_res.stdout.strip().splitlines()[-1].strip()
        pr_number = int(pr_url.rstrip("/").split("/")[-1])

    item["pr_number"] = pr_number
    item["existing_pr"] = pr_number
    item["pr_url"] = pr_url
    item["head_sha"] = head_sha
    item["codex_precheck_sha"] = head_sha
    item["codex_precheck_status"] = "pending"
    item["codex_precheck_at"] = utc_now()
    item["codex_precheck_track"] = "track2"
    log_event(
        "codex_precheck_opened",
        {"item_id": item["id"], "branch": branch, "pr_number": pr_number, "head_sha": head_sha, "track": "track2"},
    )
    return {
        "prechecked": True,
        "track": "track2",
        "item_id": item["id"],
        "pr_number": pr_number,
        "pr_url": pr_url,
        "head_sha": head_sha,
    }


def _poll_one_codex_precheck(it: dict[str, Any], *, track: str) -> dict[str, Any] | None:
    """Poll GraphQL Codex state for one `codex-precheck`-labeled PR; returns a findings poll dict if findings exist."""
    pr_number = it.get("pr_number")
    precheck_sha = it.get("codex_precheck_sha")
    if not pr_number or not precheck_sha:
        return None
    if track == "track1" and precheck_sha != it.get("head_sha"):
        return None
    if it.get("codex_precheck_status") in ("clean", "waived_limit"):
        return None

    try:
        pr = fetch_pr_graphql(int(pr_number))
    except Exception:
        return None
    if pr.get("state") != "OPEN":
        return None
    head_oid = pr["headRefOid"]
    if head_oid != precheck_sha:
        return None

    codex_state_json = None
    for c in reversed(pr.get("comments", {}).get("nodes") or []):
        m = CODEX_STATE_RE.search(c.get("body") or "")
        if m:
            try:
                codex_state_json = json.loads(m.group(1))
                break
            except json.JSONDecodeError:
                pass

    all_threads = pr.get("reviewThreads", {}).get("nodes") or []
    unresolved_threads: list[dict[str, Any]] = []
    for t in all_threads:
        if t.get("isResolved"):
            continue
        comments = t.get("comments", {}).get("nodes") or []
        first = comments[0] if comments else {}
        unresolved_threads.append(
            {
                "thread_id": t["id"],
                "is_outdated": bool(t.get("isOutdated")),
                "path": first.get("path"),
                "line": first.get("line") or first.get("originalLine"),
                "author": (first.get("author") or {}).get("login"),
                "body": first.get("body", ""),
                "comment_count": len(comments),
            }
        )

    code_review = (codex_state_json or {}).get("code_review") or {}
    codex_completed = code_review.get("status") == "completed" and code_review.get("commit_sha") == head_oid
    codex_has_unresolved = bool(code_review.get("has_unresolved_findings"))
    if not codex_completed:
        for c in reversed(pr.get("comments", {}).get("nodes") or []):
            author = (c.get("author") or {}).get("login", "")
            body = c.get("body") or ""
            if "codex" in author.lower() and "codex-review-receipt" in body and head_oid[:7] in body:
                if "Didn't find any major issues" in body:
                    codex_completed = True
                    codex_has_unresolved = False
                    break

    pre_dt = parse_iso(it.get("codex_precheck_at"))
    codex_limit_hit = False
    if not codex_completed:
        for c in reversed(pr.get("comments", {}).get("nodes") or []):
            author = (c.get("author") or {}).get("login", "")
            body = c.get("body") or ""
            if "codex" in author.lower() and CODEX_LIMIT_RE.search(body):
                c_dt = parse_iso(c.get("createdAt"))
                if pre_dt is None or c_dt is None or (c_dt - pre_dt).total_seconds() >= -30:
                    codex_limit_hit = True
                    break

    if unresolved_threads or (codex_completed and codex_has_unresolved and not all_threads):
        cstate = "findings"
        it["had_codex_findings"] = True
        if track == "track1":
            it["status"] = "needs_fix"
    elif codex_completed:
        cstate = "clean"
        if not it.get("codex_precheck_tree_sha"):
            pre_tree = _commit_tree_sha(head_oid)
            if pre_tree:
                it["codex_precheck_tree_sha"] = pre_tree
    elif codex_limit_hit:
        cstate = "waived_limit"
    else:
        cstate = "pending"

    prev_cstate = it.get("codex_precheck_status")
    it["codex_precheck_status"] = cstate
    it["last_codex_status"] = cstate
    if cstate != prev_cstate and cstate in ("clean", "waived_limit", "findings"):
        log_event(
            "codex_precheck_result",
            {
                "item_id": it["id"],
                "pr_number": pr_number,
                "head_sha": head_oid,
                "codex_state": cstate,
                "track": track,
            },
        )
    if cstate == "findings":
        return {
            "active": True,
            "precheck": True,
            "track": track,
            "item_id": it["id"],
            "branch": it["branch"],
            "pr_number": pr_number,
            "pr_url": pr["url"],
            "pr_state": "OPEN",
            "head_sha": head_oid,
            "conflicting": False,
            "ci_state": "skipped_precheck",
            "ci_counts": {"ok": 0, "fail": 0, "pending": 0, "cancelled": 0, "total": 0},
            "failed_checks": [],
            "codex_state": "findings",
            "unresolved_threads": unresolved_threads,
            "ready_to_merge": False,
        }
    return None


def poll_codex_precheck_slots(
    state: dict[str, Any],
    *,
    open_new: bool = True,
) -> list[dict[str, Any]]:
    """Open & poll Codex-before-CI precheck PRs for non-active validated Track 1 slots and Track 1.5 Track 2 head."""
    master_sha = state.get("master_sha")
    if not ci_supports_codex_precheck(master_sha):
        return []
    active_id = state.get("active_item_id")
    findings_polls: list[dict[str, Any]] = []

    # 1. Non-active validated Track 1 slots
    for it in state["track1"]:
        if it["id"] == active_id:
            continue
        if open_new and it.get("status") == "validated" and it.get("base_sha") == master_sha and not it.get("hold_merge"):
            if it.get("codex_precheck_sha") != it.get("head_sha") or not it.get("pr_number"):
                try:
                    open_codex_precheck_pr(state, it)
                except Exception as exc:
                    log_event("codex_precheck_error", {"item_id": it["id"], "error": str(exc)[:300]})
                    continue
        finding = _poll_one_codex_precheck(it, track="track1")
        if finding:
            findings_polls.append(finding)

    # 2. Track 1.5 early Codex precheck on top eligible Track 2 items (0 CI runners, 0 seed uploads)
    if TRACK15_CODEX_PRECHECK_DEPTH > 0:
        if open_new:
            open_t15 = [
                it
                for it in state["track2"]
                if it.get("pr_number")
                and it.get("codex_precheck_sha")
                and it.get("codex_precheck_status") in ("pending", "findings")
            ]
            open_t15_sessions = {it["session_id"] for it in open_t15}
            opens_left = min(
                TRACK15_CODEX_PRECHECK_OPENS_PER_TICK,
                max(0, TRACK15_CODEX_PRECHECK_DEPTH - len(open_t15)),
            )
            if opens_left > 0:
                singles_map = _singletons_by_session(state)
                t15_candidates = sorted(
                    [
                        (idx, it)
                        for idx, it in enumerate(state["track2"])
                        if not pending_dependencies(state, it)
                        and is_review_ready(it)
                        and not it.get("hold_merge")
                    ],
                    key=lambda pair: _track2_priority_key(state, pair[1], pair[0], singles_map),
                )
                for _idx, it in t15_candidates:
                    if opens_left <= 0:
                        break
                    if it["session_id"] in open_t15_sessions:
                        continue
                    if it.get("codex_precheck_status") in ("clean", "waived_limit", "pending", "findings") and it.get("pr_number"):
                        continue
                    try:
                        res = open_track15_codex_precheck_pr(state, it)
                        if res.get("prechecked"):
                            opens_left -= 1
                            open_t15_sessions.add(it["session_id"])
                    except Exception as exc:
                        log_event(
                            "codex_precheck_error",
                            {"item_id": it["id"], "track": "track2", "error": str(exc)[:300]},
                        )

        for it in state["track2"]:
            if not it.get("pr_number") or not it.get("codex_precheck_sha"):
                continue
            finding = _poll_one_codex_precheck(it, track="track2")
            if finding:
                findings_polls.append(finding)

    return findings_polls


def precheck_track2(
    state: dict[str, Any],
    *,
    depth: int = TRACK15_DEPTH,
    emit_messages: bool = False,
) -> dict[str, Any]:
    """Track 1.5 zero-cost conflict & staleness sweep over the top Track 2 items using `git merge-tree`."""
    master_sha = state.get("master_sha")
    if not master_sha or not MIRROR_DIR.exists():
        return {"checked": 0, "conflicts": [], "stale": [], "messages": []}

    singletons_by_session: dict[str, int] = {}
    for it in state["track2"]:
        if not pending_dependencies(state, it) and is_review_ready(it) and not it.get("hold_merge"):
            pr_cnt = max(1, int(it.get("logical_pr_count") or 0), len(it.get("folded_items") or []))
            if pr_cnt <= 1:
                sid = it.get("session_id") or ""
                singletons_by_session[sid] = singletons_by_session.get(sid, 0) + 1
    eligible = [
        it
        for _, it in sorted(
            (
                (idx, it)
                for idx, it in enumerate(state["track2"])
                if not pending_dependencies(state, it) and is_review_ready(it) and not it.get("hold_merge")
            ),
            key=lambda pair: _track2_priority_key(state, pair[1], pair[0], singletons_by_session),
        )[:max(depth, 10)]
    ]

    checked = 0
    conflicts: list[dict[str, Any]] = []
    stale: list[dict[str, Any]] = []
    messages: list[dict[str, Any]] = []
    sent = state.setdefault("sent_notifications", {})
    master_bucket = len([c for c in state.get("completed", []) if c.get("status") == "merged"]) // 10
    cache_dir = MASTER_CACHE_DIR / master_sha
    # Rate-limit automatic prewarms to at most one highest-priority item per session per bucket
    # so owners of multiple queued Cars are never spammed mid-build.
    prewarmed_sessions: set[str] = {
        it["session_id"]
        for it in state.get("track1", [])
        if it.get("session_id") and it.get("status") in ("rebasing", "needs_fix", "published")
    }

    for it in eligible:
        bundle_path = STAGING_DIR / it["id"] / "pr.bundle"
        head_sha = it.get("head_sha")
        base_sha = it.get("base_sha")
        merges_behind: int | None = None
        has_conflict: bool | None = None

        if bundle_path.exists():
            lh = run_cmd(["git", "bundle", "list-heads", str(bundle_path)], check=False)
            if lh.returncode == 0 and lh.stdout.strip():
                bref = lh.stdout.strip().splitlines()[0].split()[1]
                tmp_ref = f"refs/train/precheck/{it['id']}"
                fr = run_cmd(["git", "-C", str(MIRROR_DIR), "fetch", str(bundle_path), f"+{bref}:{tmp_ref}"], check=False)
                if fr.returncode == 0:
                    head_sha = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", tmp_ref]).stdout.strip()
                    mt = run_cmd(
                        ["git", "-C", str(MIRROR_DIR), "merge-tree", "--write-tree", master_sha, head_sha],
                        check=False,
                    )
                    has_conflict = mt.returncode != 0
                    mb = run_cmd(["git", "-C", str(MIRROR_DIR), "merge-base", master_sha, head_sha], check=False)
                    if mb.returncode == 0 and mb.stdout.strip():
                        base_sha = mb.stdout.strip()
                    checked += 1

        if base_sha:
            cnt = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-list", "--count", f"{base_sha}..{master_sha}"], check=False)
            if cnt.returncode == 0 and cnt.stdout.strip().isdigit():
                merges_behind = int(cnt.stdout.strip())

        it["precheck_master_sha"] = master_sha
        it["precheck_checked_at"] = utc_now()
        if has_conflict is not None:
            it["precheck_conflict"] = has_conflict
        if merges_behind is not None:
            it["precheck_merges_behind"] = merges_behind

        if has_conflict:
            conflicts.append({"id": it["id"], "branch": it["branch"], "merges_behind": merges_behind, "session_id": it["session_id"]})
        elif merges_behind is not None and merges_behind >= PREWARM_BEHIND_THRESHOLD:
            stale.append({"id": it["id"], "branch": it["branch"], "merges_behind": merges_behind, "session_id": it["session_id"]})

        if emit_messages and (has_conflict or (merges_behind is not None and merges_behind >= PREWARM_BEHIND_THRESHOLD)):
            reason_tag = "conflict" if has_conflict else f"stale-{master_bucket}"
            key = f"prewarm:{it['id']}:{reason_tag}:{master_bucket}"
            sess_id = it.get("session_id") or ""
            if key not in sent and sess_id not in prewarmed_sessions:
                prewarmed_sessions.add(sess_id)
                why = (
                    f"has a textual merge conflict against current `master` (`{master_sha[:12]}`)"
                    if has_conflict
                    else f"is {merges_behind} merges behind `master` (`{master_sha[:12]}`)"
                )
                body = (
                    f"[Tersus Merge Train] **Track 1.5 Pre-Warm** — `{it['id']}` (`{it['branch']}`) {why}.\n"
                    f"Refreshing it onto `{master_sha[:12]}` now (while still near the head of Track 2) prevents a 30–40m stall once it promotes to Track 1:\n"
                    f"- Cached `master`{_host_location()}: `{cache_dir}/master.bundle` (+ `tersus.ll`, `runtime.ll`).\n"
                    f"- Rebase `{it['branch']}` onto `{master_sha}`, resolve conflicts & check `perf_guard.py lint` + `frontend.ll` IR headroom, restage `pr.bundle` at `{STAGING_DIR / it['id']}/pr.bundle`, and reply `PREWARMED {it['id']} base={master_sha} head=<sha>`."
                )
                messages.append(
                    {
                        "key": key,
                        "kind": "prewarm",
                        "item_id": it["id"],
                        "to_session_id": it["session_id"],
                        "body": body,
                    }
                )

    return {"checked": checked, "conflicts": conflicts, "stale": stale, "messages": messages}


def fold_items(
    state: dict[str, Any],
    *,
    member_ids: list[str],
    car_id: str | None,
    session_id: str,
    branch: str,
    title: str,
    base_sha: str | None,
    head_sha: str | None,
    car_review_summary: str,
    body_file: str | None = None,
    notes: str = "",
    allow_cross_session: bool = False,
) -> dict[str, Any]:
    """Fold multiple Track 2 PRs into a single multi-commit train-car PR and rewire all downstream dependencies."""
    clean_members: list[str] = []
    for mid in member_ids:
        m = mid.strip()
        if m and m not in clean_members:
            clean_members.append(m)
    if len(clean_members) < 2:
        raise ValueError("fold requires at least 2 distinct member item IDs")
    if not (car_review_summary or "").strip():
        raise ValueError("fold requires --car-review-summary documenting the car-level cross-PR review")

    # Locate every member in Track 2 and record earliest position so folding never loses FIFO priority
    member_objs: list[dict[str, Any]] = []
    earliest_pos: int | None = None
    member_set = set(clean_members)
    for mid in clean_members:
        bucket, idx, obj = find_item(state, mid)
        if bucket != "track2" or obj is None:
            raise ValueError(f"Fold member {mid} must be in track2 (found in {bucket})")
        if not allow_cross_session and obj.get("session_id") != session_id:
            raise ValueError(
                f"Fold member {mid} belongs to session {obj.get('session_id')}, not {session_id} "
                "(pass --allow-cross-session to override)"
            )
        if not is_review_ready(obj):
            raise ValueError(f"Fold member {mid} does not yet have {REQUIRED_REVIEWS} passed independent reviews")
        if earliest_pos is None or idx < earliest_pos:
            earliest_pos = idx
        member_objs.append(obj)

    # Collect external unmerged dependencies across all members (internal member->member deps are absorbed!)
    external_deps: list[str] = []
    for obj in member_objs:
        for d in item_dependencies(obj):
            if d in member_set or is_merged_id(state, d):
                continue
            if d not in external_deps:
                external_deps.append(d)

    if not car_id:
        car_id = f"MT-{state['next_seq']:03d}"
        state["next_seq"] += 1
    else:
        m_num = re.match(r"^MT-(\d+)$", car_id)
        if m_num:
            state["next_seq"] = max(state["next_seq"], int(m_num.group(1)) + 1)
    if find_item(state, car_id)[0] is not None:
        raise ValueError(f"Item ID {car_id} already exists")

    # Aggregate constituent logical PR count (supports folding cars recursively too!)
    logical_count = sum(int(obj.get("logical_pr_count") or 1) for obj in member_objs)
    now = utc_now()
    car_reviews = [
        {
            "summary": f"Constituent per-PR reviews ({len(member_objs)} PRs, 2/2 passed each): "
            + ", ".join(f"{o['id']}({o['branch']})" for o in member_objs),
            "reviewed_at": now,
        },
        {
            "summary": car_review_summary.strip(),
            "reviewed_at": now,
        },
    ]

    staged_body = None
    if body_file:
        dest = STAGING_DIR / car_id / "body.md"
        dest.parent.mkdir(parents=True, exist_ok=True)
        if Path(body_file).resolve() != dest.resolve():
            shutil.copy2(body_file, dest)
        staged_body = str(dest)

    session_title = (state.get("session_titles") or {}).get(session_id) or member_objs[0].get("session_title") or ""
    car_item: dict[str, Any] = {
        "id": car_id,
        "session_id": session_id,
        "session_title": session_title,
        "branch": branch,
        "title": title,
        "body_file": staged_body,
        "existing_pr": None,
        "pr_number": None,
        "pr_url": None,
        "depends_on": normalize_depends_on(external_deps),
        "notes": notes or f"Folded car ({logical_count} PRs): {', '.join(clean_members)}",
        "folded_items": clean_members,
        "logical_pr_count": logical_count,
        "submitted_at": min((o.get("submitted_at") or now) for o in member_objs),
        "promoted_at": None,
        "status": "queued",
        "review_status": "passed",
        "reviews": car_reviews,
        "review_count": len(car_reviews),
        "review_summary": " | ".join(r["summary"] for r in car_reviews),
        "reviewed_at": now,
        "base_sha": base_sha,
        "head_sha": head_sha,
        "validated_at": None,
        "validated_summary": "",
        "published_at": None,
        "published_head_sha": None,
        "last_ci_status": None,
        "last_codex_status": None,
        "codex_triggered_for_sha": None,
        "merged_at": None,
        "merge_commit_sha": None,
    }

    # Move members out of track2 into state["folded"] and insert car_item at earliest_pos
    folded_list = state.setdefault("folded", [])
    new_track2: list[dict[str, Any]] = []
    inserted = False
    for idx, it in enumerate(state["track2"]):
        if idx == earliest_pos and not inserted:
            new_track2.append(car_item)
            inserted = True
        if it["id"] in member_set:
            it["status"] = "folded_into"
            it["folded_into"] = car_id
            it["folded_at"] = now
            folded_list.append(it)
        else:
            new_track2.append(it)
    if not inserted:
        new_track2.append(car_item)
    state["track2"] = new_track2

    # Rewire EVERY downstream depends_on across track2 and track1 pointing to any folded member -> car_id
    rewired: list[str] = []
    for bucket_name in ("track2", "track1"):
        for it in state.get(bucket_name) or []:
            if it["id"] == car_id:
                continue
            deps = item_dependencies(it)
            if any(d in member_set for d in deps):
                updated_deps = [car_id if d in member_set else d for d in deps]
                it["depends_on"] = normalize_depends_on(updated_deps)
                rewired.append(it["id"])

    log_event(
        "folded",
        {
            "car_id": car_id,
            "branch": branch,
            "members": clean_members,
            "logical_pr_count": logical_count,
            "external_deps": external_deps,
            "rewired_dependents": rewired,
        },
    )
    return {
        "car": car_item,
        "folded_members": clean_members,
        "logical_pr_count": logical_count,
        "external_deps": external_deps,
        "rewired_dependents": rewired,
    }


def cancel_stale_pr_runs(active_branch: str | None, *, dry_run: bool = False) -> list[dict[str, Any]]:
    res = run_cmd(
        [
            "gh",
            "run",
            "list",
            "-R",
            REPO,
            "--limit",
            "30",
            "--json",
            "databaseId,headBranch,status,event,displayTitle",
        ]
    )
    runs = json.loads(res.stdout)
    cancelled: list[dict[str, Any]] = []
    for r in runs:
        if r.get("event") != "pull_request":
            continue
        if r.get("status") not in ("queued", "in_progress", "waiting", "pending"):
            continue
        if active_branch and r.get("headBranch") == active_branch:
            continue
        info = {
            "run_id": r["databaseId"],
            "branch": r.get("headBranch"),
            "status": r.get("status"),
            "title": r.get("displayTitle"),
        }
        if not dry_run:
            run_cmd(["gh", "run", "cancel", str(r["databaseId"]), "-R", REPO], check=False)
        cancelled.append(info)
    if cancelled and not dry_run:
        log_event("cancelled_stale_runs", {"active_branch": active_branch, "runs": cancelled})
    return cancelled


def publish_item(
    state: dict[str, Any],
    item_id: str | None = None,
    *,
    cancel_stale: bool = True,
    bypass_codex_precheck: bool = False,
) -> dict[str, Any]:
    if state.get("active_item_id"):
        raise RuntimeError(
            f"Cannot publish: active PR already in flight ({state['active_item_id']})"
        )

    master_sha = state.get("master_sha")
    reserved_id = state.get("reserved_ci_item_id")
    if reserved_id and not any(it["id"] == reserved_id for it in state["track1"]):
        reserved_id = None
        state["reserved_ci_item_id"] = None
    if reserved_id and item_id and item_id != reserved_id:
        raise RuntimeError(
            f"Cannot publish {item_id}: CI slot is reserved for {reserved_id}"
        )
    candidates = [
        it
        for it in state["track1"]
        if it.get("status") == "validated"
        and it.get("base_sha") == master_sha
        and not it.get("hold_merge")
    ]
    if reserved_id and not item_id:
        candidates = [it for it in candidates if it["id"] == reserved_id]
        if not candidates:
            return {
                "published": False,
                "reason": "reserved_ci_slot",
                "reserved_ci_item_id": reserved_id,
            }
    if item_id:
        candidates = [it for it in candidates if it["id"] == item_id]
        if not candidates:
            raise RuntimeError(
                f"Item {item_id} is not in track1 with status=validated on current master {master_sha}"
            )
        item = candidates[0]
        if not bypass_codex_precheck and _requires_codex_precheck_before_ci(state, item):
            pre_res = open_codex_precheck_pr(state, item)
            return {
                "published": False,
                "reason": "awaiting_codex_precheck",
                "item_id": item["id"],
                "precheck": pre_res,
            }
    else:
        if not candidates:
            return {"published": False, "reason": "no_validated_track1_items"}
        ready_candidates = [
            it
            for it in candidates
            if bypass_codex_precheck or not _requires_codex_precheck_before_ci(state, it)
        ]
        if not ready_candidates:
            # All validated Track 1 candidates had prior Codex findings and have not yet
            # cleared `codex-precheck` on their revised head: kick off 0-runner precheck!
            prechecks = []
            for it in candidates:
                try:
                    prechecks.append(open_codex_precheck_pr(state, it))
                except Exception as exc:
                    log_event("codex_precheck_error", {"item_id": it["id"], "error": str(exc)[:300]})
            return {
                "published": False,
                "reason": "awaiting_codex_precheck",
                "prechecks": prechecks,
            }
        # Prefer candidates already cleared by Codex-before-CI precheck on their current head/tree!
        ready_candidates.sort(
            key=lambda it: (
                0 if _is_codex_precheck_cleared(it) else 1,
                it.get("validated_at") or "",
            )
        )
        item = ready_candidates[0]

    verified = verify_bundle_and_seeds(
        state,
        item,
        expected_head_sha=item.get("head_sha"),
        summary=item.get("validated_summary", ""),
    )
    uploaded_seeds = upload_needed_seeds(item, verified["seeds"])

    branch = item["branch"]
    ref = verified["ref"]
    head_sha = verified["head_sha"]

    existing = find_open_pr_for_branch(branch)
    already_codex_clean_precheck = (
        existing is not None
        and _pr_has_label(existing, CODEX_PRECHECK_LABEL)
        and existing.get("headRefOid") == head_sha
        and item.get("codex_precheck_sha") == head_sha
        and item.get("codex_precheck_status") in ("clean", "waived_limit")
    )

    precheck_label_removed = False
    base_switched_to_master = False
    if existing and existing.get("baseRefName") and existing.get("baseRefName") != "master":
        # Retarget --base master BEFORE pushing or removing codex-precheck so the
        # synchronize/unlabeled webhook that launches CI always sees base.sha == master
        # (never the old precheck-base/<MT-ID> SHA, which would break perf_guard lint --base).
        run_cmd(["gh", "pr", "edit", str(existing["number"]), "-R", REPO, "--base", "master"])
        base_switched_to_master = True
    if not already_codex_clean_precheck:
        if existing and _pr_has_label(existing, CODEX_PRECHECK_LABEL):
            # Remove codex-precheck BEFORE pushing so pull_request: synchronize
            # arrives with labels=[] instead of racing against unlabeled.
            run_cmd(["gh", "pr", "edit", str(existing["number"]), "-R", REPO, "--remove-label", CODEX_PRECHECK_LABEL])
            precheck_label_removed = True
        # Push branch to GitHub
        run_cmd(["git", "-C", str(MIRROR_DIR), "push", "origin", f"+{ref}:refs/heads/{branch}"])

    body_path = Path(item["body_file"]) if item.get("body_file") else (STAGING_DIR / item["id"] / "body.md")
    if not body_path.exists():
        body_path.parent.mkdir(parents=True, exist_ok=True)
        body_path.write_text(
            f"{item['title']}\n\nPublished via tersus-merge-train ({item['id']}).\n",
            encoding="utf-8",
        )

    if existing:
        pr_number = int(existing["number"])
        pr_url = existing["url"]
        if existing.get("isDraft"):
            run_cmd(["gh", "pr", "ready", str(pr_number), "-R", REPO])
        edit_cmd = ["gh", "pr", "edit", str(pr_number), "-R", REPO]
        needs_edit = False
        if _pr_has_label(existing, CODEX_PRECHECK_LABEL) and not precheck_label_removed:
            # Removing codex-precheck fires pull_request: unlabeled -> launches CI immediately!
            edit_cmd += ["--remove-label", CODEX_PRECHECK_LABEL]
            needs_edit = True
        if existing.get("baseRefName") and existing.get("baseRefName") != "master" and not base_switched_to_master:
            edit_cmd += ["--base", "master"]
            needs_edit = True
        if item.get("title") and existing.get("title") != item["title"]:
            edit_cmd += ["--title", item["title"]]
            needs_edit = True
        if item.get("body_file") and Path(item["body_file"]).exists():
            edit_cmd += ["--body-file", item["body_file"]]
            needs_edit = True
        if needs_edit:
            run_cmd(edit_cmd)
        if item.get("precheck_base_branch"):
            run_cmd(
                ["git", "-C", str(MIRROR_DIR), "push", "origin", f":refs/heads/{item['precheck_base_branch']}"],
                check=False,
            )
            item.pop("precheck_base_branch", None)
        pending_replies = STAGING_DIR / item["id"] / "pending_replies.json"
        if pending_replies.exists():
            replies = json.loads(pending_replies.read_text(encoding="utf-8"))
            resolve_threads_api(replies)
            pending_replies.unlink(missing_ok=True)
        if not already_codex_clean_precheck:
            # Trigger Codex review on updated head of an already-open PR
            run_cmd(["gh", "pr", "comment", str(pr_number), "-R", REPO, "--body", "@codex review"])
            item["codex_triggered_for_sha"] = head_sha
    else:
        create_res = run_cmd(
            [
                "gh",
                "pr",
                "create",
                "-R",
                REPO,
                "--base",
                "master",
                "--head",
                branch,
                "--title",
                item["title"],
                "--body-file",
                str(body_path),
            ]
        )
        pr_url = create_res.stdout.strip().splitlines()[-1].strip()
        pr_number = int(pr_url.rstrip("/").split("/")[-1])

    item["status"] = "published"
    item["pr_number"] = pr_number
    item["existing_pr"] = pr_number
    item["pr_url"] = pr_url
    item["head_sha"] = head_sha
    item["published_head_sha"] = head_sha
    item["published_at"] = utc_now()
    item["last_ci_status"] = "pending"
    item["last_codex_status"] = (
        item["codex_precheck_status"] if already_codex_clean_precheck else "pending"
    )
    item.pop("master_backup", None)
    clear_speculative_fields(item)
    state["active_item_id"] = item["id"]

    # Snapshot active PR head + seeds so the other Track 1 slots can speculatively rebase during CI
    spec_meta = prepare_speculative_cache(state, item, ref)

    cancelled = cancel_stale_pr_runs(branch) if cancel_stale else []
    log_event(
        "published",
        {
            "item_id": item["id"],
            "branch": branch,
            "pr_number": pr_number,
            "head_sha": head_sha,
            "uploaded_seeds": uploaded_seeds,
            "cancelled_stale_runs": len(cancelled),
            "speculative_cache": spec_meta["head_sha"],
        },
    )
    return {
        "published": True,
        "item_id": item["id"],
        "branch": branch,
        "pr_number": pr_number,
        "pr_url": pr_url,
        "head_sha": head_sha,
        "uploaded_seeds": uploaded_seeds,
        "cancelled_stale_runs": cancelled,
        "speculative_cache": spec_meta,
    }


def fetch_pr_graphql(pr_number: int) -> dict[str, Any]:
    owner, name = REPO.split("/", 1)
    query = """
    query($owner: String!, $name: String!, $n: Int!) {
      repository(owner: $owner, name: $name) {
        pullRequest(number: $n) {
          number
          url
          title
          state
          isDraft
          headRefName
          headRefOid
          baseRefName
          baseRefOid
          mergeable
          mergeStateStatus
          mergeCommit { oid }
          reviewThreads(first: 100) {
            nodes {
              id
              isResolved
              isOutdated
              comments(first: 10) {
                nodes {
                  id
                  author { login }
                  body
                  createdAt
                  path
                  line
                  originalLine
                }
              }
            }
          }
          reviews(last: 30) {
            nodes {
              author { login }
              state
              body
              submittedAt
              commit { oid }
            }
          }
          comments(last: 30) {
            nodes {
              author { login }
              body
              createdAt
            }
          }
          commits(last: 1) {
            nodes {
              commit {
                oid
                statusCheckRollup {
                  state
                  contexts(first: 50) {
                    nodes {
                      ... on CheckRun {
                        name
                        status
                        conclusion
                        detailsUrl
                        startedAt
                        completedAt
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    """
    res = run_cmd(
        [
            "gh",
            "api",
            "graphql",
            "-f",
            f"query={query}",
            "-f",
            f"owner={owner}",
            "-f",
            f"name={name}",
            "-F",
            f"n={pr_number}",
        ]
    )
    return json.loads(res.stdout)["data"]["repository"]["pullRequest"]


def fetch_failed_run_log_excerpt(details_url: str, max_lines: int = 80) -> str:
    m = re.search(r"/actions/runs/(\d+)/job/(\d+)", details_url or "")
    if not m:
        return ""
    job_id = m.group(2)
    res = run_cmd(["gh", "run", "view", "--job", job_id, "--log-failed", "-R", REPO], check=False)
    text = res.stdout.strip() or res.stderr.strip()
    lines = text.splitlines()
    if len(lines) > max_lines:
        lines = ["... (truncated) ..."] + lines[-max_lines:]
    return "\n".join(lines)


def poll_active(
    state: dict[str, Any],
    *,
    fetch_failure_logs: bool = True,
    auto_trigger_codex: bool = True,
) -> dict[str, Any]:
    active_id = state.get("active_item_id")
    if not active_id:
        return {"active": False}
    bucket, _, item = find_item(state, active_id)
    if bucket != "track1" or not item or not item.get("pr_number"):
        return {"active": False, "error": f"Active item {active_id} missing from track1 or missing pr_number"}

    pr_number = int(item["pr_number"])
    pr = fetch_pr_graphql(pr_number)
    head_oid = pr["headRefOid"]
    item["head_sha"] = head_oid

    # Handle PR already merged or closed externally
    if pr["state"] == "MERGED":
        merge_sha = (pr.get("mergeCommit") or {}).get("oid")
        return {
            "active": True,
            "item_id": active_id,
            "pr_number": pr_number,
            "pr_url": pr["url"],
            "pr_state": "MERGED",
            "merge_commit_sha": merge_sha,
            "ready_to_merge": False,
        }
    if pr["state"] == "CLOSED":
        return {
            "active": True,
            "item_id": active_id,
            "pr_number": pr_number,
            "pr_url": pr["url"],
            "pr_state": "CLOSED",
            "ready_to_merge": False,
        }

    # Check CI rollup: when duplicate/superseded runs exist on the same commit (e.g. concurrency
    # cancel-in-progress), group by Actions run_id and ignore cancelled runs whose only FAILURE is
    # the always()-triggered `CI` aggregator check!
    rollup = (
        pr["commits"]["nodes"][0]["commit"]["statusCheckRollup"]
        if pr.get("commits", {}).get("nodes")
        else None
    )
    all_checks = [c for c in ((rollup or {}).get("contexts", {}).get("nodes") or []) if c and "name" in c]

    runs_by_id: dict[int, list[dict[str, Any]]] = {}
    other_checks: list[dict[str, Any]] = []
    for c in all_checks:
        m_run = re.search(r"/actions/runs/(\d+)/", c.get("detailsUrl") or "")
        if m_run:
            runs_by_id.setdefault(int(m_run.group(1)), []).append(c)
        else:
            other_checks.append(c)

    def _is_cancelled_run(rchecks: list[dict[str, Any]]) -> bool:
        non_ci = [c for c in rchecks if c.get("name") != "CI"]
        if not non_ci:
            return False
        has_cancel = any(c.get("conclusion") == "CANCELLED" for c in non_ci)
        any_live_or_real_fail = any(
            c.get("status") != "COMPLETED" or c.get("conclusion") in FAIL_CONCLUSIONS
            for c in non_ci
        )
        return has_cancel and not any_live_or_real_fail

    if runs_by_id:
        non_cancelled = [(rid, rcs) for rid, rcs in runs_by_id.items() if not _is_cancelled_run(rcs)]
        if non_cancelled:
            non_cancelled.sort(key=lambda pair: pair[0], reverse=True)
            checks = non_cancelled[0][1] + other_checks
        else:
            latest_rid = max(runs_by_id.keys())
            checks = runs_by_id[latest_rid] + other_checks
    else:
        checks = all_checks

    ok_checks = [c for c in checks if c.get("conclusion") == "SUCCESS"]
    non_ci_cancelled = [c for c in checks if c.get("name") != "CI" and c.get("conclusion") == "CANCELLED"]
    fail_checks = [
        c
        for c in checks
        if c.get("conclusion") in FAIL_CONCLUSIONS
        and not (c.get("name") == "CI" and non_ci_cancelled)
    ]
    cancel_checks = [c for c in checks if c.get("conclusion") == "CANCELLED"]
    pending_checks = [
        c for c in checks if c.get("status") != "COMPLETED" or not c.get("conclusion")
    ]
    ci_gate_ok = any(c.get("name") == "CI" and c.get("conclusion") == "SUCCESS" for c in checks)

    if fail_checks:
        ci_state = "failed"
    elif ci_gate_ok and not pending_checks and not cancel_checks:
        ci_state = "green"
    elif checks and (len(cancel_checks) == len(checks) or _is_cancelled_run(checks)):
        ci_state = "cancelled"
    else:
        ci_state = "pending"

    failed_details: list[dict[str, Any]] = []
    if fail_checks and fetch_failure_logs:
        for fc in fail_checks[:3]:
            failed_details.append(
                {
                    "name": fc.get("name"),
                    "conclusion": fc.get("conclusion"),
                    "url": fc.get("detailsUrl"),
                    "log_tail": fetch_failed_run_log_excerpt(fc.get("detailsUrl") or ""),
                }
            )

    # Check Codex review state + unresolved threads
    codex_state_json = None
    for c in reversed(pr.get("comments", {}).get("nodes") or []):
        body = c.get("body") or ""
        m = CODEX_STATE_RE.search(body)
        if m:
            try:
                codex_state_json = json.loads(m.group(1))
                break
            except json.JSONDecodeError:
                pass

    all_threads = pr.get("reviewThreads", {}).get("nodes") or []
    unresolved_threads: list[dict[str, Any]] = []
    for t in all_threads:
        if t.get("isResolved"):
            continue
        comments = t.get("comments", {}).get("nodes") or []
        first = comments[0] if comments else {}
        unresolved_threads.append(
            {
                "thread_id": t["id"],
                "is_outdated": bool(t.get("isOutdated")),
                "path": first.get("path"),
                "line": first.get("line") or first.get("originalLine"),
                "author": (first.get("author") or {}).get("login"),
                "body": first.get("body", ""),
                "comment_count": len(comments),
            }
        )

    code_review = (codex_state_json or {}).get("code_review") or {}
    codex_sha = code_review.get("commit_sha")
    codex_completed_on_head = (
        code_review.get("status") == "completed" and codex_sha == head_oid
    )
    codex_has_unresolved = bool(code_review.get("has_unresolved_findings"))

    # Also allow a direct codex receipt comment matching head_oid ("Didn't find any major issues")
    if not codex_completed_on_head:
        for c in reversed(pr.get("comments", {}).get("nodes") or []):
            author = (c.get("author") or {}).get("login", "")
            body = c.get("body") or ""
            if "codex" in author.lower() and "codex-review-receipt" in body and head_oid[:7] in body:
                if "Didn't find any major issues" in body:
                    codex_completed_on_head = True
                    codex_has_unresolved = False
                    break

    # Detect GitHub Codex usage/credit exhaustion on the current publish window (waived per policy)
    pub_dt = parse_iso(item.get("published_at"))
    codex_limit_hit = False
    if not codex_completed_on_head:
        for c in reversed(pr.get("comments", {}).get("nodes") or []):
            author = (c.get("author") or {}).get("login", "")
            body = c.get("body") or ""
            if "codex" in author.lower() and CODEX_LIMIT_RE.search(body):
                c_dt = parse_iso(c.get("createdAt"))
                if pub_dt is None or c_dt is None or (c_dt - pub_dt).total_seconds() >= -30:
                    codex_limit_hit = True
                    break

    # Live GraphQL reviewThreads is authoritative once threads exist: Codex does not edit its
    # static state comment when review threads are resolved in place without a new commit.
    if unresolved_threads or (codex_completed_on_head and codex_has_unresolved and not all_threads):
        codex_state = "findings"
    elif codex_completed_on_head or (
        item.get("codex_precheck_status") == "clean" and _is_codex_precheck_cleared(item, head_oid)
    ):
        codex_state = "clean"
    elif codex_limit_hit or (
        item.get("codex_precheck_status") == "waived_limit" and _is_codex_precheck_cleared(item, head_oid)
    ):
        codex_state = "waived_limit"
        if item.get("codex_waived_for_sha") != head_oid:
            item["codex_waived_for_sha"] = head_oid
            log_event(
                "codex_waived_limit",
                {"item_id": active_id, "pr_number": pr_number, "head_sha": head_oid},
            )
    else:
        codex_state = "pending"
        # Auto-trigger @codex review if head has been sitting > CODEX_RETRIGGER_MINUTES without review
        if (
            auto_trigger_codex
            and pub_dt is not None
            and item.get("codex_triggered_for_sha") != head_oid
            and (datetime.now(timezone.utc) - pub_dt).total_seconds() >= CODEX_RETRIGGER_MINUTES * 60
        ):
            run_cmd(["gh", "pr", "comment", str(pr_number), "-R", REPO, "--body", "@codex review"])
            item["codex_triggered_for_sha"] = head_oid
            log_event("codex_retriggered", {"item_id": active_id, "pr_number": pr_number, "head_sha": head_oid})

    mergeable = pr.get("mergeable")
    merge_state = pr.get("mergeStateStatus")
    conflicting = mergeable == "CONFLICTING" or merge_state == "DIRTY"

    item["last_ci_status"] = ci_state
    item["last_codex_status"] = codex_state
    if codex_state == "findings":
        item["had_codex_findings"] = True
    if conflicting:
        item["status"] = "needs_rebase"
    elif ci_state == "failed" or codex_state == "findings":
        item["status"] = "needs_fix"
    else:
        item["status"] = "published"

    ready_to_merge = (
        pr["state"] == "OPEN"
        and not pr["isDraft"]
        and mergeable == "MERGEABLE"
        and ci_state == "green"
        and codex_state in ("clean", "waived_limit")
        and len(unresolved_threads) == 0
    )

    return {
        "active": True,
        "item_id": active_id,
        "branch": item["branch"],
        "pr_number": pr_number,
        "pr_url": pr["url"],
        "pr_state": pr["state"],
        "head_sha": head_oid,
        "mergeable": mergeable,
        "merge_state_status": merge_state,
        "conflicting": conflicting,
        "ci_state": ci_state,
        "ci_counts": {
            "ok": len(ok_checks),
            "fail": len(fail_checks),
            "pending": len(pending_checks),
            "cancelled": len(cancel_checks),
            "total": len(checks),
        },
        "checks": [
            {
                "name": c.get("name"),
                "status": c.get("status"),
                "conclusion": c.get("conclusion"),
                "url": c.get("detailsUrl"),
                "started_at": c.get("startedAt"),
                "completed_at": c.get("completedAt"),
            }
            for c in checks
        ],
        "failed_checks": failed_details,
        "codex_state": codex_state,
        "codex_reviewed_sha": codex_sha,
        "unresolved_threads": unresolved_threads,
        "ready_to_merge": ready_to_merge,
    }


def merge_active(state: dict[str, Any], *, skip_seeds: bool = False) -> dict[str, Any]:
    poll = poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)
    if not poll.get("active"):
        raise RuntimeError("No active PR to merge")

    active_id = poll["item_id"]
    pr_number = poll["pr_number"]
    bucket, idx, item = find_item(state, active_id)
    assert bucket == "track1" and item is not None

    if poll.get("pr_state") == "MERGED":
        merge_sha = poll.get("merge_commit_sha")
    else:
        if not poll.get("ready_to_merge"):
            raise RuntimeError(f"Active PR #{pr_number} is NOT ready to merge: {json.dumps(poll)}")
        run_cmd(["gh", "pr", "merge", str(pr_number), "-R", REPO, "--rebase", "--delete-branch"])
        verify = json.loads(
            run_cmd(
                ["gh", "pr", "view", str(pr_number), "-R", REPO, "--json", "state,mergeCommit"]
            ).stdout
        )
        if verify.get("state") != "MERGED":
            raise RuntimeError(f"Expected PR #{pr_number} to be MERGED, got: {verify}")
        merge_sha = (verify.get("mergeCommit") or {}).get("oid")

    old_published_head = item.get("published_head_sha") or item.get("head_sha")
    item["status"] = "merged"
    item["merged_at"] = utc_now()
    item["merge_commit_sha"] = merge_sha
    if item.get("hold_started_at"):
        record_downtime_span(state, item["hold_started_at"], item["merged_at"], reason="hold_merge")
    state["track1"].pop(idx)
    state["completed"].append(item)
    state["active_item_id"] = None
    if state.get("reserved_ci_item_id") == active_id:
        state["reserved_ci_item_id"] = None

    log_event(
        "merged",
        {
            "item_id": active_id,
            "branch": item["branch"],
            "pr_number": pr_number,
            "merge_commit_sha": merge_sha,
        },
    )

    sync_res = sync_master(state, skip_seeds=skip_seeds)
    new_master = state["master_sha"]
    reparented: list[dict[str, Any]] = []

    # If merged master has the exact same tree as the active PR's published head,
    # mechanically reparent any speculatively-validated Track 1 items onto new_master in <1s!
    tree_matched = False
    if old_published_head and new_master:
        has_old = run_cmd(
            ["git", "-C", str(MIRROR_DIR), "cat-file", "-e", f"{old_published_head}^{{commit}}"],
            check=False,
        )
        if has_old.returncode == 0 and git_tree_oid(old_published_head) == git_tree_oid(new_master):
            tree_matched = True
            mtm = state.setdefault("merged_tree_map", {})
            mtm[old_published_head] = {
                "master_sha": new_master,
                "tree_sha": git_tree_oid(new_master),
                "item_id": active_id,
                "merged_at": utc_now(),
            }
            # Keep last 20 entries
            if len(mtm) > 20:
                for k in list(mtm.keys())[:-20]:
                    mtm.pop(k, None)

            # Track old hop-1 spec head -> newly reparented head so hop-2 slots (A -> B -> C) stay valid!
            reparent_map: dict[str, tuple[str, str]] = {}
            for it in state["track1"]:
                if it.get("spec_status") == "validated" and it.get("spec_target_sha") == old_published_head:
                    old_b_spec_head = it.get("spec_head_sha")
                    rep = reparent_speculative_onto_master(state, it, old_published_head, new_master)
                    reparented.append(rep)
                    if old_b_spec_head and rep.get("new_head_sha"):
                        reparent_map[old_b_spec_head] = (it["id"], rep["new_head_sha"])
                elif it.get("spec_status") == "rebasing" and it.get("spec_target_sha") == old_published_head:
                    # Still finishing its speculative build on old_published_head; keep spec_status=rebasing
                    # so if no other item publishes immediately, it can still reparent via merged_tree_map!
                    it.pop("master_backup", None)
                elif int(it.get("spec_hop") or 1) == 2 and it.get("spec_target_sha") in reparent_map:
                    # Promote hop-2 slot C -> hop-1 onto B's reparented head (exact same tree!)
                    b_id, new_b_head = reparent_map[it["spec_target_sha"]]
                    it["spec_target_item_id"] = b_id
                    it["spec_target_sha"] = new_b_head
                    it["spec_hop"] = 1
                    it.pop("master_backup", None)
                else:
                    it.pop("master_backup", None)
                    clear_speculative_fields(it)

    if not tree_matched:
        for it in state["track1"]:
            it.pop("master_backup", None)
            clear_speculative_fields(it)

    promoted = promote_track2_to_track1(state)
    cache_prune_res: dict[str, Any] | None = None
    merged_count = sum(1 for c in state.get("completed", []) if c.get("status") == "merged")
    if merged_count > 0 and merged_count % CACHE_PRUNE_EVERY_MERGES == 0:
        try:
            cache_prune_res = prune_stale_github_caches()
            if cache_prune_res.get("deleted", 0) > 0:
                log_event(
                    "caches_pruned",
                    {
                        "deleted": cache_prune_res["deleted"],
                        "freed_mb": cache_prune_res["freed_mb"],
                        "kept": cache_prune_res["kept"],
                        "trigger_merged_count": merged_count,
                    },
                )
        except Exception as exc:
            cache_prune_res = {"error": str(exc)}
    return {
        "merged": True,
        "item_id": active_id,
        "pr_number": pr_number,
        "merge_commit_sha": merge_sha,
        "master_sync": sync_res,
        "speculative_reparented": reparented,
        "promoted_to_track1": promoted,
        "cache_prune": cache_prune_res,
    }


CACHE_PRUNE_EVERY_MERGES = 10
CACHE_KEEP_BASE_V5 = 3
CACHE_KEEP_SEEDS_V2 = 3
CACHE_KEEP_VERDICTS_PER_SHARD = 2
CACHE_ACTIVE_VERDICT_SHARDS = frozenset(
    {f"corpus7-{i}" for i in range(1, 8)}
    | {
        "integration-heavy-a",
        "integration-heavy-b1",
        "integration-heavy-b2",
        "integration-proof-helper",
        "integration-proof-cache",
        "integration-patterns-a",
        "integration-patterns-b1",
        "integration-patterns-b2",
        "integration-runtime-a",
        "integration-runtime-b",
        "bootstrap-compiler",
        "bootstrap-frontend",
        "bootstrap-emitter",
    }
)


def select_caches_to_prune(
    caches: list[dict[str, Any]],
    *,
    keep_base: int = CACHE_KEEP_BASE_V5,
    keep_seeds: int = CACHE_KEEP_SEEDS_V2,
    keep_verdicts_per_shard: int = CACHE_KEEP_VERDICTS_PER_SHARD,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Partition GitHub Actions cache entries into (keep, delete) lists.

    Keeps the newest `keep_base` each of native-base-v6, native-compiler-v1,
    and native-thinlto-v1, newest `keep_seeds` seeds-v2, and newest
    `keep_verdicts_per_shard` native-verdicts-v5 per active shard; marks
    obsolete prefixes (e.g. native-base-v4/v5, native-verdicts-v4, retired
    shards) and older superseded entries for deletion (largest first).
    """
    ordered = sorted(
        caches,
        key=lambda c: c.get("last_accessed_at") or c.get("created_at") or "",
        reverse=True,
    )
    keep_ids: set[int] = set()
    counts: dict[str, int] = {}

    for c in ordered:
        key = str(c.get("key") or "")
        cid = c.get("id")
        if cid is None:
            continue
        if key.startswith("native-base-v6-"):
            if counts.get("base-v6", 0) < keep_base:
                keep_ids.add(cid)
                counts["base-v6"] = counts.get("base-v6", 0) + 1
        elif key.startswith("native-std-v1-"):
            if counts.get("std-v1", 0) < keep_base:
                keep_ids.add(cid)
                counts["std-v1"] = counts.get("std-v1", 0) + 1
        elif key.startswith("native-compiler-v1-"):
            if counts.get("compiler-v1", 0) < keep_base:
                keep_ids.add(cid)
                counts["compiler-v1"] = counts.get("compiler-v1", 0) + 1
        elif key.startswith("native-thinlto-v1-"):
            if counts.get("thinlto-v1", 0) < keep_base:
                keep_ids.add(cid)
                counts["thinlto-v1"] = counts.get("thinlto-v1", 0) + 1
        elif key.startswith("seeds-v2-"):
            if counts.get("seeds-v2", 0) < keep_seeds:
                keep_ids.add(cid)
                counts["seeds-v2"] = counts.get("seeds-v2", 0) + 1
        elif key.startswith("native-verdicts-v5-Linux-"):
            rest = key[len("native-verdicts-v5-Linux-") :]
            parts = rest.rsplit("-", 1)
            shard = parts[0] if len(parts) == 2 else rest
            if shard in CACHE_ACTIVE_VERDICT_SHARDS:
                ck = f"v5:{shard}"
                if counts.get(ck, 0) < keep_verdicts_per_shard:
                    keep_ids.add(cid)
                    counts[ck] = counts.get(ck, 0) + 1

    kept = [c for c in ordered if c.get("id") in keep_ids]
    to_delete = sorted(
        [c for c in ordered if c.get("id") not in keep_ids],
        key=lambda c: -int(c.get("size_in_bytes") or 0),
    )
    return kept, to_delete


def prune_stale_github_caches(
    *,
    dry_run: bool = False,
    keep_base: int = CACHE_KEEP_BASE_V5,
    keep_seeds: int = CACHE_KEEP_SEEDS_V2,
    keep_verdicts_per_shard: int = CACHE_KEEP_VERDICTS_PER_SHARD,
) -> dict[str, Any]:
    """Prune superseded and obsolete GitHub Actions caches via gh api."""
    caches: list[dict[str, Any]] = []
    page = 1
    while True:
        res = run_cmd(["gh", "api", f"repos/{REPO}/actions/caches?per_page=100&page={page}"])
        batch = json.loads(res.stdout).get("actions_caches", [])
        if not batch:
            break
        caches.extend(batch)
        if len(batch) < 100:
            break
        page += 1

    kept, to_delete = select_caches_to_prune(
        caches,
        keep_base=keep_base,
        keep_seeds=keep_seeds,
        keep_verdicts_per_shard=keep_verdicts_per_shard,
    )
    deleted = 0
    failed = 0
    freed_bytes = 0
    if not dry_run:
        for c in to_delete:
            r = run_cmd(
                ["gh", "api", "-X", "DELETE", f"repos/{REPO}/actions/caches/{c['id']}"],
                check=False,
            )
            if r.returncode == 0:
                deleted += 1
                freed_bytes += int(c.get("size_in_bytes") or 0)
            else:
                failed += 1

    return {
        "total_before": len(caches),
        "kept": len(kept),
        "kept_mb": round(sum(int(c.get("size_in_bytes") or 0) for c in kept) / 1048576.0, 1),
        "candidates": len(to_delete),
        "deleted": deleted,
        "failed": failed,
        "freed_mb": round(freed_bytes / 1048576.0, 1),
        "dry_run": dry_run,
    }


def cmd_prune_caches(args: argparse.Namespace) -> None:
    res = prune_stale_github_caches(
        dry_run=args.dry_run,
        keep_base=args.keep_base,
        keep_seeds=args.keep_seeds,
        keep_verdicts_per_shard=args.keep_verdicts,
    )
    if not args.dry_run and res["deleted"] > 0:
        log_event("caches_pruned", {"deleted": res["deleted"], "freed_mb": res["freed_mb"], "kept": res["kept"]})
    print(json.dumps(res, indent=2))


def resolve_threads_api(replies: list[dict[str, str]]) -> list[dict[str, Any]]:
    reply_mut = """
    mutation($threadId: ID!, $body: String!) {
      addPullRequestReviewThreadReply(input: {pullRequestReviewThreadId: $threadId, body: $body}) {
        comment { id url }
      }
    }
    """
    resolve_mut = """
    mutation($threadId: ID!) {
      resolveReviewThread(input: {threadId: $threadId}) {
        thread { id isResolved }
      }
    }
    """
    if isinstance(replies, dict):
        normalized: list[dict[str, Any]] = []
        for tid, val in replies.items():
            if isinstance(val, dict):
                normalized.append({"thread_id": tid, **val})
            else:
                normalized.append({"thread_id": tid, "reply": str(val), "resolve": True})
        entries = normalized
    else:
        entries = list(replies)
    results: list[dict[str, Any]] = []
    for entry in entries:
        tid = entry["thread_id"]
        body = (entry.get("reply") or entry.get("body") or "").strip()
        if body:
            run_cmd(
                [
                    "gh",
                    "api",
                    "graphql",
                    "-f",
                    f"query={reply_mut}",
                    "-f",
                    f"threadId={tid}",
                    "-f",
                    f"body={body}",
                ]
            )
        if entry.get("resolve", True):
            run_cmd(
                [
                    "gh",
                    "api",
                    "graphql",
                    "-f",
                    f"query={resolve_mut}",
                    "-f",
                    f"threadId={tid}",
                ]
            )
        results.append({"thread_id": tid, "replied": bool(body), "resolved": bool(entry.get("resolve", True))})
    return results


def build_pending_messages(
    state: dict[str, Any],
    poll_info: dict[str, Any] | list[dict[str, Any]] | None,
) -> list[dict[str, Any]]:
    sent = state.setdefault("sent_notifications", {})
    master_sha = state.get("master_sha") or "<unknown>"
    cache_dir = MASTER_CACHE_DIR / master_sha
    messages: list[dict[str, Any]] = []
    poll_list: list[dict[str, Any]]
    if poll_info is None:
        poll_list = []
    elif isinstance(poll_info, list):
        poll_list = [p for p in poll_info if p]
    else:
        poll_list = [poll_info]

    # 1. Recently merged items not yet notified
    for item in state["completed"][-10:]:
        if item.get("status") != "merged":
            continue
        msha = item.get("merge_commit_sha") or "merged"
        key = f"merged:{item['id']}:{msha}"
        if key in sent:
            continue
        body = (
            f"[Tersus Merge Train] Your PR #{item.get('pr_number')} ({item['id']} / `{item['branch']}`) "
            f"has been rebase-merged to `master` as `{msha[:12]}`.\n\n"
            f"- Latest `master` (`{master_sha[:12]}`) bundle + seeds are cached{_host_location()} at:\n"
            f"  - `{cache_dir}/master.bundle`\n"
            f"  - `{cache_dir}/tersus.ll`\n"
            f"  - `{cache_dir}/runtime.ll`\n"
            f"- When your next diff is ready and locally tested, submit it to Track 2 by messaging "
            f"coordinator session `{COORDINATOR_SESSION_ID}` (do not push or open GitHub PRs directly)."
        )
        messages.append(
            {
                "key": key,
                "kind": "merged",
                "item_id": item["id"],
                "to_session_id": item["session_id"],
                "body": body,
            }
        )

    # 2. Active or just-yielded PR needs fix (CI failure or Codex findings) or became conflicting
    handled_poll_ids: set[str] = set()
    for pinfo in poll_list:
        if not pinfo.get("active"):
            continue
        aid = pinfo["item_id"]
        _, _, active_item = find_item(state, aid)
        if active_item and pinfo.get("pr_state") == "OPEN":
            if pinfo.get("conflicting"):
                key = f"rebase:{aid}:{master_sha}"
                handled_poll_ids.add(aid)
                if key not in sent:
                    body = _format_rebase_message(active_item, master_sha, cache_dir, is_active=True)
                    messages.append(
                        {
                            "key": key,
                            "kind": "rebase",
                            "item_id": aid,
                            "to_session_id": active_item["session_id"],
                            "body": body,
                        }
                    )
            elif pinfo.get("ci_state") == "failed" or pinfo.get("codex_state") == "findings":
                handled_poll_ids.add(aid)
                reason_sig = hashlib.sha256(
                    json.dumps(
                        {
                            "ci": [c["name"] for c in pinfo.get("failed_checks", [])],
                            "threads": [t["thread_id"] for t in pinfo.get("unresolved_threads", [])],
                        },
                        sort_keys=True,
                    ).encode("utf-8")
                ).hexdigest()[:10]
                key = f"fix:{aid}:{pinfo['head_sha'][:12]}:{reason_sig}"
                if key not in sent:
                    body = _format_fix_message(active_item, pinfo, master_sha, cache_dir)
                    messages.append(
                        {
                            "key": key,
                            "kind": "fix",
                            "item_id": aid,
                            "to_session_id": active_item["session_id"],
                            "body": body,
                        }
                    )

    # 3. Track 1 items needing speculative rebase onto active PR, or normal rebase onto current master
    active_id = state.get("active_item_id")
    active_item_obj = None
    active_head = None
    if active_id:
        _, _, active_item_obj = find_item(state, active_id)
        if active_item_obj:
            active_head = active_item_obj.get("published_head_sha") or active_item_obj.get("head_sha")

    for slot_idx, item in enumerate(state["track1"], start=1):
        if item["id"] == active_id or item["id"] in handled_poll_ids:
            continue

        # Speculative hop-1 (onto active PR once Codex cleared/prechecked) or hop-2 (onto a validated hop-1 slot)
        spec_target_id = item.get("spec_target_item_id")
        spec_target_sha = item.get("spec_target_sha")
        spec_hop = int(item.get("spec_hop") or 1)
        if item.get("spec_status") == "needs_rebase" and spec_target_sha:
            target_obj = None
            target_ready = False
            if spec_hop == 1 and active_item_obj and active_head and spec_target_sha == active_head:
                target_obj = active_item_obj
                target_ready = active_item_obj.get("last_codex_status") in ("clean", "waived_limit")
            elif spec_hop == 2 and spec_target_id:
                _, _, hop1_obj = find_item(state, spec_target_id)
                if hop1_obj and hop1_obj.get("spec_status") == "validated" and hop1_obj.get("spec_head_sha") == spec_target_sha:
                    target_obj = hop1_obj
                    target_ready = True
            if target_obj and target_ready:
                key = f"spec-rebase:{item['id']}:{spec_target_sha}"
                if key not in sent:
                    body = _format_spec_rebase_message(
                        item,
                        target_obj,
                        spec_target_sha,
                        SPEC_CACHE_DIR / spec_target_sha,
                        slot=slot_idx,
                        hop=spec_hop,
                        total_slots=len(state["track1"]),
                    )
                    messages.append(
                        {
                            "key": key,
                            "kind": "spec_rebase",
                            "item_id": item["id"],
                            "to_session_id": item["session_id"],
                            "body": body,
                        }
                    )
                continue

        # Skip normal master rebase prompt if this slot is already actively speculating on a matching base
        if item.get("spec_status") in ("rebasing", "validated"):
            continue

        if item.get("status") != "needs_rebase":
            continue
        key = f"rebase:{item['id']}:{master_sha}"
        if key in sent:
            continue
        body = _format_rebase_message(
            item,
            master_sha,
            cache_dir,
            slot=slot_idx,
            is_active=False,
            total_slots=len(state["track1"]),
        )
        messages.append(
            {
                "key": key,
                "kind": "rebase",
                "item_id": item["id"],
                "to_session_id": item["session_id"],
                "body": body,
            }
        )

    return messages


def _item_changed_paths(item: dict[str, Any], base_sha: str | None) -> list[str]:
    """Best-effort list of repo-relative paths touched by `item` (used for targeted Stage B checks)."""
    if not MIRROR_DIR.exists():
        return []
    head_ref = None
    candidate_ref = f"refs/train/{item['id']}/{item['branch']}"
    r = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", "--verify", "--quiet", candidate_ref], check=False)
    if r.returncode == 0 and r.stdout.strip():
        head_ref = r.stdout.strip()
    elif item.get("head_sha"):
        r2 = run_cmd(["git", "-C", str(MIRROR_DIR), "rev-parse", "--verify", "--quiet", item["head_sha"]], check=False)
        if r2.returncode == 0 and r2.stdout.strip():
            head_ref = r2.stdout.strip()
    if not head_ref:
        return []
    compare_base = item.get("base_sha") or base_sha
    if not compare_base:
        return []
    diff = run_cmd(
        ["git", "-C", str(MIRROR_DIR), "diff", "--name-only", f"{compare_base}...{head_ref}"],
        check=False,
    )
    if diff.returncode != 0:
        return []
    return [line.strip() for line in diff.stdout.splitlines() if line.strip()]


def _targeted_stage_b_checks(item: dict[str, Any], base_sha: str | None) -> tuple[list[str], bool]:
    """Return (targeted_check_lines, wants_check_alloc) for PRs touching lib/mir/ or shared compiler structs."""
    paths = _item_changed_paths(item, base_sha)
    if not paths:
        return [], False
    touches_mir_or_compiler = any(
        p.startswith("tersus/lib/mir/") or p.startswith("tersus/compiler/")
        for p in paths
    )
    touches_payload_structs = any(
        p.startswith("tersus/lib/mir/")
        or p.startswith("tersus/compiler/receipt/")
        or p.startswith("tersus/compiler/link/")
        or p.startswith("tersus/lib/data/")
        for p in paths
    )
    touches_encode_or_elab = any(
        p.startswith("tersus/lib/mir/encode/") or p.startswith("tersus/lib/elaborate/")
        for p in paths
    )
    touches_std_or_val_or_elab = any(
        p.startswith("tersus/lib/std/")
        or p.startswith("tersus/lib/validation/")
        or p.startswith("tersus/lib/elaborate/")
        for p in paths
    )
    touches_mir_or_elab = any(
        p.startswith("tersus/lib/mir/") or p.startswith("tersus/lib/elaborate/")
        for p in paths
    )
    checks: list[str] = []
    if any(p.endswith(".tersus") for p in paths):
        base_short = (base_sha or "HEAD~1")[:12]
        checks.append(
            f"   - Required formatting check (<2s): `python3 scripts/check_format.py ./tersus {base_short}` (CI rejects unformatted `.tersus` files)."
        )
    if touches_mir_or_compiler:
        checks.append(
            "   - Targeted MIR/compiler check (~15s): `python3 scripts/perf_guard.py check-alloc` (catches phase alloc regressions before CI)."
        )
        checks.append(
            "   - Targeted MIR integration check (~45s): `./tersus -O1 --package-root data=lib/data --package-root mir=lib/mir --package-root compiler=compiler --freestanding-checked run tests/integration/mir_passes_and_cli_p2.tersus` (catches missing struct fields & `-O1` checked OOM before CI)."
        )
    if touches_payload_structs:
        checks.append(
            "   - Targeted payload-struct check (~10s): `./tersus -O1 --package-root data=lib/data --package-root mir=lib/mir --freestanding-checked run tests/integration/protected_payload_units.tersus`."
        )
        checks.append(
            "   - Targeted CLI subproc check (~45s): `./tersus -O1 --package-root data=lib/data --package-root mir=lib/mir --package-root compiler=compiler --freestanding-checked run tests/integration/mir_passes_cli_subproc.tersus` (catches lang-item count / wire-schema mismatches before CI)."
        )
    if touches_std_or_val_or_elab:
        checks.append(
            "   - Targeted freestanding unit check (~30s): `./tersus --freestanding-checked test --unit` (catches stdlib/validator unit regressions before CI)."
        )
    if touches_mir_or_elab:
        checks.append(
            "   - Targeted emitter RSS/encode guard (~3m): `TERSUS_PROFILE=1 /usr/bin/time -v ./tersus bootstrap --emit-unit emitter /tmp/e.ll 2> /tmp/prof-emitter.log && python3 scripts/perf_guard.py summarize-unit emitter /tmp/prof-emitter.log` (verifies `emitter` peak RSS <= 6.87 GiB before CI)."
        )
    if touches_encode_or_elab:
        checks.append(
            "   - Targeted corpus smoke check (~30s): run `async_await.tests`, `iteration.tests`, `ergonomics.tests`, and `closures.tests` (catches unmodeled validator/elaboration regressions before burning active CI)."
        )
    return checks, touches_mir_or_compiler


def _format_spec_rebase_message(
    item: dict[str, Any],
    active_item: dict[str, Any],
    active_head: str,
    spec_cache_dir: Path,
    *,
    slot: int,
    hop: int = 1,
    total_slots: int | None = None,
) -> str:
    spec_staging = STAGING_DIR / item["id"] / "speculative"
    delta_tests = compute_delta_tests(item.get("base_sha"), active_head)
    delta_line = (
        f"   - Delta tests: **SKIP on conflict-free rebases** (only run `{', '.join(delta_tests[:4])}` if your rebase had real code conflicts)."
        if delta_tests
        else "   - Delta tests: **SKIP on conflict-free rebases** — let GitHub's 20-runner CI verify them."
    )
    targeted_lines, wants_check_alloc = _targeted_stage_b_checks(item, active_head)
    targeted_block = ("\n".join(targeted_lines) + "\n") if targeted_lines else ""
    skip_list = (
        "full 16-shard corpus, `ab`, multi-suite delta corpus, or `validate-self`"
        if wants_check_alloc
        else "full 16-shard corpus, `check-alloc`, `ab`, multi-suite delta corpus, or `validate-self`"
    )
    slot_denom = max(TRACK1_SLOTS, total_slots or TRACK1_SLOTS)
    hop_label = f"Hop-{hop} Speculative Rebase" if hop > 1 else "Speculative Rebase"
    target_desc = (
        f"Active PR #{active_item.get('pr_number')} (`{active_item['id']}` / `{active_item['branch']}`, head `{active_head[:12]}`)"
        if hop == 1
        else f"Validated Hop-1 Speculative Slot `{active_item['id']}` (`{active_item['branch']}`, head `{active_head[:12]}`)"
    )
    return (
        f"[Tersus Merge Train] **{hop_label}** — Track 1 Slot {slot}/{slot_denom}: `{item['id']}` (`{item['branch']}`)\n\n"
        f"{target_desc} is lined up ahead of you. "
        f"To eliminate wait time when it merges, please **speculatively rebase** `{item['branch']}` onto `{active_head[:12]}` and run Lean Stage B locally.\n\n"
        f"**Cached speculative base{_host_location()}:**\n"
        f"- Bundle: `{spec_cache_dir}/speculative.bundle` (ref: `refs/heads/spec-base` = `{active_head}`)\n"
        f"- Seeds: `{spec_cache_dir}/tersus.ll` and `{spec_cache_dir}/runtime.ll`\n\n"
        f"**What to do (do NOT push to GitHub or open/edit PRs yourself):**\n"
        f"1. Keep a local backup ref of your current branch in case the target yields (coordinator also backed up your `master` bundle automatically).\n"
        f"2. Copy `speculative.bundle` (+ seeds){_host_location('from')}, fetch `refs/heads/spec-base`, and rebase `{item['branch']}` onto `{active_head}`.\n"
        f"3. Run **Lean Stage B** local recertification on `{active_head[:12]}` (target ~8–10m):\n"
        f"   - Bootstrap: if compiler/stdlib (`compiler/`, `lib/{{elaborate,mir,data,parser,std}}/`) changed and `T1` differs from `{active_head[:12]}`, build `T1` and verify `T1 == T2` (re-pinning `T2` and checking `T2 == T3` if `T1 != T2`); warm `T1` alone is only for `lib/validation/`, `tests/`, docs, or CI. Reuse warm `std-cache`; skip `T2-cold`.\n"
        f"   - PR-touched tests + `perf_guard.py lint --base {active_head[:12]} --strict-base` + `perf_guard.py check-ir` (0 `clone.*`, 0 `perf_budgets.json` raises).\n"
        f"{targeted_block}"
        f"{delta_line}\n"
        f"   - **DO NOT run** {skip_list} on a conflict-free rebase (unless `lib/validation/` changed) — let GitHub's 20-runner CI run those in parallel.\n"
        f"4. Stage{_host_location('onto')} at `{spec_staging}/`:\n"
        f"   - `{spec_staging}/pr.bundle` (must contain `refs/heads/{item['branch']}`)\n"
        f"   - `{spec_staging}/tersus.ll` (only if `bootstrap/tersus.sha256` differs from `{active_head[:12]}`)\n"
        f"   - `{spec_staging}/runtime.ll` (only if `bootstrap/runtime.sha256` differs from `{active_head[:12]}`)\n"
        f"   - `{spec_staging}/body.md` and/or `pending_replies.json` (optional)\n"
        f"5. Message coordinator `{COORDINATOR_SESSION_ID}` back with:\n"
        f"   `SPEC_VALIDATED {item['id']} onto={active_head} head=<your_head_sha>` plus a 1-line test summary.\n\n"
        f"As soon as the upstream PR merges, coordinator mechanically reparents your exact tree onto the new `master` in <1s and publishes immediately — zero re-rebase needed."
    )


def _format_rebase_message(
    item: dict[str, Any],
    master_sha: str,
    cache_dir: Path,
    *,
    slot: int | None = None,
    is_active: bool = False,
    total_slots: int | None = None,
) -> str:
    staging_dir = STAGING_DIR / item["id"]
    delta_tests = compute_delta_tests(item.get("base_sha"), master_sha)
    delta_line = (
        f"   - Delta tests: **SKIP on conflict-free rebases** (only run `{', '.join(delta_tests[:4])}` if your rebase had real code conflicts)."
        if delta_tests
        else "   - Delta tests: **SKIP on conflict-free rebases** — let GitHub's 20-runner CI verify them."
    )
    targeted_lines, wants_check_alloc = _targeted_stage_b_checks(item, master_sha)
    targeted_block = ("\n".join(targeted_lines) + "\n") if targeted_lines else ""
    skip_list = (
        "full 16-shard corpus, `ab`, multi-suite delta corpus, or `validate-self`"
        if wants_check_alloc
        else "full 16-shard corpus, `check-alloc`, `ab`, multi-suite delta corpus, or `validate-self`"
    )
    slot_denom = max(TRACK1_SLOTS, total_slots or TRACK1_SLOTS)
    header = (
        f"[Tersus Merge Train] Active PR #{item.get('pr_number')} ({item['id']} / `{item['branch']}`) needs rebase onto latest `master` (`{master_sha[:12]}`)."
        if is_active
        else f"[Tersus Merge Train] Track 1 Slot {slot}/{slot_denom}: `{item['id']}` (`{item['branch']}`) — please rebase onto latest `master` (`{master_sha[:12]}`) and run Lean Stage B locally."
    )
    return (
        f"{header}\n\n"
        f"**Cached `master`{_host_location()}:**\n"
        f"- Bundle: `{cache_dir}/master.bundle`\n"
        f"- Seeds: `{cache_dir}/tersus.ll` and `{cache_dir}/runtime.ll`\n\n"
        f"**What to do (do NOT push to GitHub or open/edit PRs yourself):**\n"
        f"1. Copy `master.bundle` (+ seeds){_host_location('from')} and rebase `{item['branch']}` onto `{master_sha}`.\n"
        f"2. Run **Lean Stage B** local recertification on `{master_sha[:12]}` (target ~8–10m):\n"
        f"   - Bootstrap: if compiler/stdlib (`compiler/`, `lib/{{elaborate,mir,data,parser,std}}/`) changed and `T1` differs from `master`, build `T1` and verify `T1 == T2` (re-pinning `T2` and checking `T2 == T3` if `T1 != T2`); warm `T1` alone is only for `lib/validation/`, `tests/`, docs, or CI. Reuse warm `std-cache`; skip `T2-cold`.\n"
        f"   - PR-touched tests + `perf_guard.py lint --base {master_sha[:12]} --strict-base` + `perf_guard.py check-ir` (0 `clone.*`, 0 `perf_budgets.json` raises).\n"
        f"{targeted_block}"
        f"{delta_line}\n"
        f"   - **DO NOT run** {skip_list} on a conflict-free rebase (unless `lib/validation/` changed) — let GitHub's 20-runner CI run those in parallel.\n"
        f"3. Create a git bundle of `{item['branch']}` and stage it{_host_location('on')} at:\n"
        f"   - `{staging_dir}/pr.bundle` (must contain `refs/heads/{item['branch']}`)\n"
        f"   - `{staging_dir}/tersus.ll` (only if `bootstrap/tersus.sha256` differs from master)\n"
        f"   - `{staging_dir}/runtime.ll` (only if `bootstrap/runtime.sha256` differs from master)\n"
        f"   - `{staging_dir}/body.md` (optional PR description markdown)\n"
        f"4. Message coordinator `{COORDINATOR_SESSION_ID}` back with:\n"
        f"   `VALIDATED {item['id']} base={master_sha} head=<your_head_sha>` plus a 1-line test summary.\n\n"
        f"The first Track 1 slot to validate (and clear Codex precheck) on `{master_sha[:12]}` publishes next to GitHub."
    )


def _format_fix_message(
    item: dict[str, Any],
    poll_info: dict[str, Any],
    master_sha: str,
    cache_dir: Path,
) -> str:
    staging_dir = STAGING_DIR / item["id"]
    is_precheck = bool(poll_info.get("precheck"))
    is_track15 = is_precheck and poll_info.get("track") == "track2"
    if is_track15:
        header = (
            f"[Tersus Merge Train] **Track 1.5 Codex Precheck** PR #{poll_info['pr_number']} "
            f"({item['id']} / `{item['branch']}`, 0 CI runners used!) found issues before Track 1 promotion."
        )
    elif is_precheck:
        header = (
            f"[Tersus Merge Train] **Track 1 Codex Precheck** PR #{poll_info['pr_number']} "
            f"({item['id']} / `{item['branch']}`, 0 CI runners used!) found issues before active CI."
        )
    else:
        header = (
            f"[Tersus Merge Train] Active PR #{poll_info['pr_number']} ({item['id']} / `{item['branch']}`) "
            f"needs attention before merge."
        )
    parts = [
        header,
        f"PR: {poll_info['pr_url']} | Head: `{poll_info['head_sha'][:12]}` | Master: `{master_sha[:12]}`",
        f"CI: `{poll_info['ci_state']}` ({poll_info['ci_counts']}) | Codex: `{poll_info['codex_state']}`",
    ]
    if poll_info.get("failed_checks"):
        parts.append("\n### Failing CI Checks")
        for fc in poll_info["failed_checks"]:
            parts.append(f"- **{fc['name']}** (`{fc['conclusion']}`): {fc['url']}")
            if fc.get("log_tail"):
                parts.append(f"```\n{fc['log_tail']}\n```")
    if poll_info.get("unresolved_threads"):
        parts.append("\n### Unresolved Review Threads")
        for t in poll_info["unresolved_threads"]:
            loc = f"{t.get('path')}:{t.get('line')}" if t.get("path") else "PR"
            parts.append(
                f"- Thread `{t['thread_id']}` ({loc}, by `{t.get('author')}`, outdated={t['is_outdated']}):\n"
                f"  {t['body']}"
            )
    if is_precheck:
        parts.append(
            "\n### Next Step (do NOT push to GitHub yourself — no CI is running, no `NEEDS_EDITS` yield needed)\n"
            f"- **If edits are needed**: fix on `{item['branch']}` (ideally rebased onto `{master_sha[:12]}` using `{cache_dir}/`), "
            f"run a focused diff-only adversarial check on the fix + affected tests, restage `pr.bundle` (+ `tersus.ll`/`runtime.ll` if seed pin changed) at `{staging_dir}/`, "
            f"and message coordinator `{COORDINATOR_SESSION_ID}` with:\n"
            f"  `FIXED {item['id']} head=<new_head_sha>` + reply text for each `thread_id` to resolve (coordinator will resolve threads & re-run `codex-precheck` with 0 CI runners).\n"
            f"- **If every Codex finding is non-actionable / false positive (no code push needed)**: reply `RESOLVE {item['id']}` + exact reply text for each `thread_id`."
        )
    else:
        parts.append(
            "\n### Next Step (do NOT push to GitHub yourself)\n"
            "- **Triage Codex findings first (before starting any long build):**\n"
            f"  - **If edits are needed** (actionable finding or CI fix): immediately reply `NEEDS_EDITS {item['id']}` so coordinator yields the active GitHub CI slot to the next ready Track 1 PR while you work; then fix on `{item['branch']}` (rebased onto `{master_sha[:12]}` using `{cache_dir}/`), "
            f"run a focused diff-only adversarial check on any logic/soundness delta + verify affected tests locally, stage updated `pr.bundle` (+ `tersus.ll`/`runtime.ll` if seed pin changed) at `{staging_dir}/`, "
            f"and message coordinator `{COORDINATOR_SESSION_ID}` with:\n"
            f"    `FIXED {item['id']} head=<new_head_sha>` + reply text for each `thread_id` to resolve.\n"
            f"  - **If every Codex finding is non-actionable / false positive (no code push needed)**: reply `RESOLVE {item['id']}` + exact reply text for each `thread_id` so CI keeps running uninterrupted."
        )
    return "\n".join(parts)


# ---------------------------------------------------------------------------
# CLI subcommands
# ---------------------------------------------------------------------------


def cmd_init(args: argparse.Namespace) -> None:
    with state_lock():
        ensure_mirror()
        state = load_state()
        sync_res = sync_master(state, skip_seeds=args.skip_seeds)
        save_state(state)
    print(json.dumps({"initialized": True, "train_dir": str(TRAIN_DIR), "master": sync_res}, indent=2))


def cmd_sync_master(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        res = sync_master(state, skip_seeds=args.skip_seeds)
        save_state(state)
    print(json.dumps(res, indent=2))


def cmd_enqueue(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        bucket, existing = find_by_branch(state, args.branch)
        if existing:
            raise SystemExit(
                f"Error: branch {args.branch!r} is already in {bucket} as {existing['id']} (status={existing['status']})"
            )
        seq = int(state.get("next_seq", 1))
        item_id = args.id or f"MT-{seq:03d}"
        state["next_seq"] = seq + 1

        staging_dir = STAGING_DIR / item_id
        staging_dir.mkdir(parents=True, exist_ok=True)
        body_file = staging_dir / "body.md"
        if args.body_file:
            if Path(args.body_file).resolve() != body_file.resolve():
                shutil.copy2(args.body_file, body_file)
        elif args.body:
            body_file.write_text(args.body + "\n", encoding="utf-8")

        raw_summaries: list[str] = []
        if isinstance(args.review_summary, list):
            raw_summaries.extend(args.review_summary)
        elif args.review_summary:
            raw_summaries.append(args.review_summary)
        if getattr(args, "review_summary_2", None):
            raw_summaries.append(args.review_summary_2)
        review_summaries: list[str] = []
        for s in raw_summaries:
            s_clean = (s or "").strip()
            if s_clean and s_clean not in review_summaries:
                review_summaries.append(s_clean)
        if not review_summaries and not args.allow_unreviewed:
            raise SystemExit(
                f"Error: Track 2 submission requires --review-summary confirming independent subagent "
                f"correctness & quality review ({REQUIRED_REVIEWS} independent reviews required to promote to Track 1; "
                f"pass --review-summary twice or --allow-unreviewed to queue with review_status=pending)"
            )
        now_ts = utc_now()
        reviews = [{"summary": s, "reviewed_at": now_ts} for s in review_summaries]
        review_status = "passed" if len(reviews) >= REQUIRED_REVIEWS else "pending"
        review_summary = " | ".join(review_summaries)

        ensure_session_titles(state, [args.session_id])
        resolved_title = (args.session_title or "").strip() or (state.get("session_titles") or {}).get(args.session_id, "")

        deps = parse_depends_on(args.depends_on)
        if item_id in deps:
            raise SystemExit(f"Error: item {item_id} cannot depend on itself")
        item = {
            "id": item_id,
            "session_id": args.session_id,
            "session_title": resolved_title,
            "branch": args.branch,
            "title": args.title,
            "body_file": str(body_file) if body_file.exists() else None,
            "existing_pr": args.existing_pr,
            "pr_number": args.existing_pr,
            "pr_url": f"https://github.com/{REPO}/pull/{args.existing_pr}" if args.existing_pr else None,
            "depends_on": normalize_depends_on(deps),
            "notes": args.notes or "",
            "submitted_at": now_ts,
            "promoted_at": None,
            "status": "queued",
            "review_status": review_status,
            "reviews": reviews,
            "review_count": len(reviews),
            "review_summary": review_summary,
            "reviewed_at": now_ts if review_status == "passed" else None,
            "base_sha": args.base_sha,
            "head_sha": args.head_sha,
            "validated_at": None,
            "validated_summary": args.test_summary,
            "published_at": None,
            "published_head_sha": None,
            "last_ci_status": None,
            "last_codex_status": None,
            "codex_triggered_for_sha": None,
            "merged_at": None,
            "merge_commit_sha": None,
        }
        state["track2"].append(item)
        log_event("enqueued", {"item_id": item_id, "branch": args.branch, "session_id": args.session_id})
        promoted = promote_track2_to_track1(state) if not args.no_promote else []
        pending = build_pending_messages(state, None)
        save_state(state)
    print(json.dumps({"item": item, "promoted_to_track1": promoted, "pending_messages": pending}, indent=2))


def cmd_adopt_pr(args: argparse.Namespace) -> None:
    """Adopt an already-open GitHub PR into Track 1 (as active_pr or needs_rebase) or Track 2."""
    with state_lock():
        state = load_state()
        pr = fetch_pr_graphql(args.pr_number)
        branch = pr["headRefName"]
        bucket, existing = find_by_branch(state, branch)
        if existing:
            raise SystemExit(f"Error: branch {branch!r} already tracked as {existing['id']} in {bucket}")
        seq = int(state.get("next_seq", 1))
        item_id = args.id or f"MT-{seq:03d}"
        state["next_seq"] = seq + 1
        (STAGING_DIR / item_id).mkdir(parents=True, exist_ok=True)

        ensure_session_titles(state, [args.session_id])
        resolved_title = (args.session_title or "").strip() or (state.get("session_titles") or {}).get(args.session_id, "")

        deps = parse_depends_on(args.depends_on)
        if item_id in deps:
            raise SystemExit(f"Error: item {item_id} cannot depend on itself")
        item = {
            "id": item_id,
            "session_id": args.session_id,
            "session_title": resolved_title,
            "branch": branch,
            "title": pr["title"],
            "body_file": None,
            "existing_pr": args.pr_number,
            "pr_number": args.pr_number,
            "pr_url": pr["url"],
            "depends_on": normalize_depends_on(deps),
            "notes": args.notes or "adopted existing open PR",
            "submitted_at": utc_now(),
            "promoted_at": None,
            "status": "queued",
            "base_sha": pr["baseRefOid"],
            "head_sha": pr["headRefOid"],
            "validated_at": None,
            "validated_summary": None,
            "published_at": utc_now() if args.as_active else None,
            "published_head_sha": pr["headRefOid"] if args.as_active else None,
            "last_ci_status": None,
            "last_codex_status": None,
            "codex_triggered_for_sha": None,
            "merged_at": None,
            "merge_commit_sha": None,
        }

        if args.as_active:
            if state.get("active_item_id"):
                raise SystemExit(f"Error: active PR already set to {state['active_item_id']}")
            if len(state["track1"]) >= TRACK1_MAX_TOTAL:
                raise SystemExit("Error: track1 is full")
            item["promoted_at"] = utc_now()
            item["status"] = "published"
            state["track1"].append(item)
            state["active_item_id"] = item_id
        else:
            state["track2"].append(item)
            if not args.no_promote:
                promote_track2_to_track1(state)

        log_event("adopted_pr", {"item_id": item_id, "pr_number": args.pr_number, "as_active": args.as_active})
        save_state(state)
    print(json.dumps({"adopted": item}, indent=2))


def cmd_promote(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        promoted = promote_track2_to_track1(state)
        pending = build_pending_messages(state, None)
        save_state(state)
    print(json.dumps({"promoted_to_track1": promoted, "pending_messages": pending}, indent=2))


def cmd_report_validated(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        bucket, _, item = find_item(state, args.item_id)
        if bucket != "track1" or not item:
            raise SystemExit(f"Error: {args.item_id} is not in track1 (found in {bucket})")
        master_sha = state.get("master_sha")
        if not master_sha or not master_sha.startswith(args.base_sha):
            item["status"] = "needs_rebase"
            item["validated_at"] = None
            save_state(state)
            print(
                json.dumps(
                    {
                        "accepted": False,
                        "reason": "STALE_MASTER",
                        "reported_base": args.base_sha,
                        "current_master": master_sha,
                    },
                    indent=2,
                )
            )
            return

        verified = None
        if not args.skip_bundle_check:
            verified = verify_bundle_and_seeds(
                state,
                item,
                expected_head_sha=args.head_sha,
                check_remote_releases=not args.offline,
                summary=args.summary or "",
            )
            item["head_sha"] = verified["head_sha"]
        elif args.head_sha:
            item["head_sha"] = args.head_sha

        if args.title:
            item["title"] = args.title
        if args.body_file:
            dest = STAGING_DIR / item["id"] / "body.md"
            dest.parent.mkdir(parents=True, exist_ok=True)
            if Path(args.body_file).resolve() != dest.resolve():
                shutil.copy2(args.body_file, dest)
            item["body_file"] = str(dest)

        item["base_sha"] = master_sha
        item["validated_at"] = utc_now()
        item["validated_summary"] = args.summary or ""
        item["status"] = "validated"
        log_event(
            "validated",
            {"item_id": item["id"], "base_sha": master_sha, "head_sha": item["head_sha"]},
        )

        pub_res = None
        if args.auto_publish and not state.get("active_item_id"):
            pub_res = publish_item(state, item["id"], cancel_stale=True)
        elif state.get("active_item_id") and state.get("active_item_id") != item["id"]:
            # Another PR holds the active CI slot: back up this master-validated bundle as instant
            # yield fallback, and arm speculative rebasing for up to SPEC_FANOUT healthy slots while
            # keeping at least 1 healthy master-hedge slot untouched!
            backup_master_staging(item)
            _, _, active_obj = find_item(state, state["active_item_id"])
            if active_obj:
                active_head = active_obj.get("published_head_sha") or active_obj.get("head_sha")
                healthy_non_active = [
                    it for it in state["track1"]
                    if it["id"] != active_obj["id"] and not _is_repair_slot(it)
                ]
                spec_count = sum(
                    1 for it in healthy_non_active
                    if it["id"] != item["id"]
                    and it.get("spec_target_sha") == active_head
                    and it.get("spec_status") in ("needs_rebase", "rebasing", "validated")
                )
                has_other_master_hedge = any(
                    it["id"] != item["id"]
                    and it.get("status") == "validated"
                    and it.get("base_sha") == master_sha
                    and it.get("spec_status") not in ("needs_rebase", "rebasing", "validated")
                    for it in healthy_non_active
                )
                if (
                    active_head
                    and item.get("spec_target_sha") != active_head
                    and (spec_count == 0 or (spec_count < SPEC_FANOUT and has_other_master_hedge))
                ):
                    item["spec_target_item_id"] = active_obj["id"]
                    item["spec_target_sha"] = active_head
                    item["spec_hop"] = 1
                    item["spec_status"] = "needs_rebase"
                    item["spec_head_sha"] = None
                    item["spec_validated_at"] = None

        pending = build_pending_messages(state, None)
        save_state(state)
    print(
        json.dumps(
            {
                "accepted": True,
                "item": item,
                "verified": verified,
                "publish": pub_res,
                "pending_messages": pending,
            },
            indent=2,
        )
    )


def cmd_report_spec_validated(args: argparse.Namespace) -> None:
    """Record a Track 1 item's speculative validation onto the active PR's head (or reparent if active PR already merged)."""
    with state_lock():
        state = load_state()
        bucket, _, item = find_item(state, args.item_id)
        if bucket != "track1" or not item:
            raise SystemExit(f"Error: {args.item_id} is not in track1 (found in {bucket})")

        onto_arg = args.onto
        active_id = state.get("active_item_id")
        active_head = None
        if active_id:
            _, _, active_obj = find_item(state, active_id)
            if active_obj:
                active_head = active_obj.get("published_head_sha") or active_obj.get("head_sha")

        # Case A: onto matches current active PR head (hop-1)
        matched_active = bool(active_head and active_head.startswith(onto_arg))
        # Case B: active PR already merged as current master with identical tree!
        mtm = state.get("merged_tree_map") or {}
        matched_merged_full = None
        if not matched_active:
            for k, info in mtm.items():
                if k.startswith(onto_arg) and info.get("master_sha") == state.get("master_sha"):
                    matched_merged_full = k
                    break
        # Case C: onto matches a validated hop-1 speculative slot's head (hop-2 pipeline A -> B -> C)
        matched_hop1_full = None
        matched_hop1_id = None
        if not matched_active and not matched_merged_full:
            for other in state["track1"]:
                if other["id"] == item["id"]:
                    continue
                sh = other.get("spec_head_sha")
                if other.get("spec_status") == "validated" and sh and sh.startswith(onto_arg):
                    matched_hop1_full = sh
                    matched_hop1_id = other["id"]
                    break

        if not matched_active and not matched_merged_full and not matched_hop1_full:
            clear_speculative_fields(item)
            save_state(state)
            print(
                json.dumps(
                    {
                        "accepted": False,
                        "reason": "STALE_SPEC_BASE",
                        "reported_onto": onto_arg,
                        "active_head": active_head,
                        "current_master": state.get("master_sha"),
                    },
                    indent=2,
                )
            )
            return

        onto_full = active_head if matched_active else (matched_merged_full or matched_hop1_full)
        assert onto_full is not None

        verified = None
        if not args.skip_bundle_check:
            verified = verify_speculative_bundle_and_seeds(
                state,
                item,
                onto_full,
                expected_head_sha=args.head_sha,
                check_remote_releases=not args.offline,
                summary=args.summary or "",
            )
            spec_head = verified["head_sha"]
        else:
            spec_head = args.head_sha

        if args.body_file:
            dest = STAGING_DIR / item["id"] / "speculative" / "body.md"
            dest.parent.mkdir(parents=True, exist_ok=True)
            if Path(args.body_file).resolve() != dest.resolve():
                shutil.copy2(args.body_file, dest)

        item["spec_target_sha"] = onto_full
        if matched_hop1_id:
            item["spec_target_item_id"] = matched_hop1_id
            item["spec_hop"] = 2
        else:
            item["spec_hop"] = 1
        item["spec_head_sha"] = spec_head
        item["spec_status"] = "validated"
        item["spec_validated_at"] = utc_now()
        item["spec_validated_summary"] = args.summary or ""
        log_event(
            "spec_validated",
            {"item_id": item["id"], "onto": onto_full, "spec_head": spec_head, "hop": item["spec_hop"]},
        )

        reparented = None
        pub_res = None
        hop2_armed = None
        if matched_active and verified and verified.get("ref"):
            hop2_armed = prepare_hop2_speculative_cache(
                state, item, verified["ref"], skip_seeds=bool(args.offline)
            )
        elif matched_merged_full:
            reparented = reparent_speculative_onto_master(
                state, item, onto_full, state["master_sha"]
            )
            if args.auto_publish and not state.get("active_item_id"):
                pub_res = publish_item(state, item["id"], cancel_stale=True)
            elif state.get("active_item_id") and state.get("active_item_id") != item["id"]:
                # Preserve the newly-reparented master-validated bundle as instant fallback if active PR yields!
                backup_master_staging(item)
                _, _, active_obj = find_item(state, state["active_item_id"])
                if active_obj:
                    act_head = active_obj.get("published_head_sha") or active_obj.get("head_sha")
                    other_speculating = any(
                        it["id"] not in (item["id"], active_obj["id"])
                        and it.get("spec_target_sha") == act_head
                        and it.get("spec_status") in ("needs_rebase", "rebasing", "validated")
                        for it in state["track1"]
                    )
                    if act_head and not other_speculating and item.get("spec_target_sha") != act_head:
                        item["spec_target_item_id"] = active_obj["id"]
                        item["spec_target_sha"] = act_head
                        item["spec_status"] = "needs_rebase"
                        item["spec_head_sha"] = None
                        item["spec_validated_at"] = None

        pending = build_pending_messages(state, None)
        save_state(state)
    print(
        json.dumps(
            {
                "accepted": True,
                "item": item,
                "verified": verified,
                "reparented": reparented,
                "publish": pub_res,
                "pending_messages": pending,
            },
            indent=2,
        )
    )


def cmd_publish(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        res = publish_item(state, args.item_id, cancel_stale=not args.no_cancel_stale)
        save_state(state)
    print(json.dumps(res, indent=2))


def yield_active_gate(
    state: dict[str, Any],
    poll_res: dict[str, Any],
    *,
    cancel_ci: bool = True,
) -> dict[str, Any]:
    """Yield the single active GitHub CI slot on CI failure or merge conflict, keeping the item in Track 1."""
    aid = state.get("active_item_id")
    bucket, _, item = find_item(state, aid) if aid else (None, -1, None)
    assert bucket == "track1" and item is not None
    reason = (
        "conflict"
        if poll_res.get("conflicting")
        else ("ci_failed" if poll_res.get("ci_state") == "failed" else "codex_findings")
    )
    yielded_head = item.get("published_head_sha") or item.get("head_sha")
    if reason == "codex_findings":
        item["had_codex_findings"] = True
    item["status"] = "needs_rebase" if reason == "conflict" else "needs_fix"
    item["validated_at"] = None
    state["active_item_id"] = None

    # Invalidate any Track 1 slots speculating on the yielded PR, and restore master backups if available!
    restored_from_backup: list[str] = []
    for it in state["track1"]:
        if it["id"] == aid:
            continue
        if it.get("spec_target_sha") == yielded_head or it.get("spec_target_item_id") == aid:
            clear_speculative_fields(it)
            if restore_master_backup(it, state.get("master_sha")):
                restored_from_backup.append(it["id"])
            elif it.get("base_sha") != state.get("master_sha") or it.get("status") != "validated":
                it["status"] = "needs_rebase"
                it["validated_at"] = None

    cancelled = []
    if cancel_ci:
        # Cancel any remaining queued/in_progress CI runs on the yielded PR (and any stale runs)
        cancelled = cancel_stale_pr_runs(None)
    log_event(
        "yielded_active_gate",
        {
            "item_id": aid,
            "branch": item["branch"],
            "pr_number": item.get("pr_number"),
            "reason": reason,
            "cancelled_runs": len(cancelled),
            "restored_from_backup": restored_from_backup,
        },
    )
    return {
        "item_id": aid,
        "branch": item["branch"],
        "reason": reason,
        "cancelled_runs": cancelled,
        "restored_from_backup": restored_from_backup,
    }


def cmd_update_published(args: argparse.Namespace) -> None:
    """Push a fix commit for the active PR, or queue as validated in Track 1 if another PR holds the CI slot."""
    with state_lock():
        state = load_state()
        bucket, _, item = find_item(state, args.item_id)
        if bucket != "track1" or not item:
            raise SystemExit(f"Error: {args.item_id} is not in track1 (found in {bucket})")

        # If this item previously yielded the active CI slot and another PR is now running CI,
        # stage it as validated on current master without pushing to GitHub (only 1 CI at a time).
        if state.get("active_item_id") != args.item_id:
            verified = verify_bundle_and_seeds(
                state,
                item,
                expected_head_sha=args.head_sha,
                summary=args.summary or item.get("validated_summary", ""),
            )
            if args.replies_json:
                dest = STAGING_DIR / item["id"] / "pending_replies.json"
                dest.parent.mkdir(parents=True, exist_ok=True)
                if Path(args.replies_json).resolve() != dest.resolve():
                    shutil.copy2(args.replies_json, dest)
            item["base_sha"] = state["master_sha"]
            item["head_sha"] = verified["head_sha"]
            item["validated_at"] = utc_now()
            item["status"] = "validated"
            log_event(
                "fixed_and_revalidated",
                {"item_id": item["id"], "head_sha": verified["head_sha"], "active_holder": state.get("active_item_id")},
            )
            pub_res = None
            if not state.get("active_item_id"):
                pub_res = publish_item(state, item["id"], cancel_stale=True)
            save_state(state)
            print(
                json.dumps(
                    {
                        "updated": bool(pub_res and pub_res.get("published")),
                        "deferred_for_ci_slot": state.get("active_item_id") != item["id"],
                        "active_item_id": state.get("active_item_id"),
                        "item_id": item["id"],
                        "head_sha": verified["head_sha"],
                        "publish": pub_res,
                    },
                    indent=2,
                )
            )
            return

        verified = verify_bundle_and_seeds(state, item, expected_head_sha=args.head_sha)
        uploaded_seeds = upload_needed_seeds(item, verified["seeds"])
        branch = item["branch"]
        head_sha = verified["head_sha"]

        run_cmd(["git", "-C", str(MIRROR_DIR), "push", "origin", f"+{verified['ref']}:refs/heads/{branch}"])

        resolved = []
        if args.replies_json:
            replies = json.loads(Path(args.replies_json).read_text(encoding="utf-8"))
            resolved = resolve_threads_api(replies)

        pr_number = int(item["pr_number"])
        if args.comment:
            run_cmd(["gh", "pr", "comment", str(pr_number), "-R", REPO, "--body", args.comment])
        if not args.no_trigger_codex:
            run_cmd(["gh", "pr", "comment", str(pr_number), "-R", REPO, "--body", "@codex review"])
            item["codex_triggered_for_sha"] = head_sha

        item["base_sha"] = state["master_sha"]
        item["head_sha"] = head_sha
        item["published_head_sha"] = head_sha
        item["published_at"] = utc_now()
        item["status"] = "published"
        item["last_ci_status"] = "pending"
        item["last_codex_status"] = "pending"

        spec_meta = prepare_speculative_cache(state, item, verified["ref"])
        pending = build_pending_messages(state, None)

        log_event(
            "updated_published",
            {
                "item_id": item["id"],
                "pr_number": pr_number,
                "head_sha": head_sha,
                "uploaded_seeds": uploaded_seeds,
                "resolved_threads": len(resolved),
                "speculative_cache": spec_meta["head_sha"],
            },
        )
        save_state(state)
    print(
        json.dumps(
            {
                "updated": True,
                "item_id": item["id"],
                "pr_number": pr_number,
                "head_sha": head_sha,
                "uploaded_seeds": uploaded_seeds,
                "resolved_threads": resolved,
                "speculative_cache": spec_meta,
                "pending_messages": pending,
            },
            indent=2,
        )
    )


def cmd_resolve_threads(args: argparse.Namespace) -> None:
    replies = json.loads(Path(args.replies_json).read_text(encoding="utf-8"))
    resolved = resolve_threads_api(replies)
    log_event("resolved_threads", {"item_id": args.item_id, "count": len(resolved)})
    print(json.dumps({"resolved": resolved}, indent=2))


def cmd_poll_active(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        res = poll_active(
            state,
            fetch_failure_logs=not args.no_logs,
            auto_trigger_codex=not args.no_trigger_codex,
        )
        save_state(state)
    print(json.dumps(res, indent=2))


def cmd_merge_active(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        res = merge_active(state, skip_seeds=args.skip_seeds)
        pending = build_pending_messages(state, None)
        save_state(state)
    res["pending_messages"] = pending
    print(json.dumps(res, indent=2))


OFFLINE_GAP_MINUTES = 15


def record_downtime_span(
    state: dict[str, Any],
    start_iso: str,
    end_iso: str,
    reason: str = "bridge_offline",
) -> dict[str, Any] | None:
    """Record a non-operating downtime span (e.g. coordinator offline) and merge overlaps."""
    st_dt = parse_iso(start_iso)
    en_dt = parse_iso(end_iso)
    if not st_dt or not en_dt or en_dt <= st_dt:
        return None
    spans = list(state.get("downtime_spans") or [])
    spans.append({"start": start_iso, "end": end_iso, "reason": reason})
    parsed: list[tuple[datetime, datetime, str]] = []
    for sp in spans:
        a = parse_iso(sp.get("start"))
        b = parse_iso(sp.get("end"))
        if a and b and b > a:
            parsed.append((a, b, sp.get("reason") or "bridge_offline"))
    parsed.sort(key=lambda t: t[0])
    merged: list[dict[str, str]] = []
    for a, b, r in parsed:
        if merged:
            prev_end = parse_iso(merged[-1]["end"])
            if prev_end and a <= prev_end:
                if b > prev_end:
                    merged[-1]["end"] = b.strftime("%Y-%m-%dT%H:%M:%SZ")
                continue
        merged.append(
            {
                "start": a.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "end": b.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "reason": r,
            }
        )
    state["downtime_spans"] = merged
    mins = round((en_dt - st_dt).total_seconds() / 60.0, 1)
    ev = {"start": start_iso, "end": end_iso, "minutes": mins, "reason": reason}
    log_event("bridge_downtime", ev)
    return ev


def cmd_record_downtime(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        ev = record_downtime_span(state, args.start, args.end, reason=args.reason)
        if not ev:
            raise SystemExit("Invalid --start / --end ISO timestamps (end must be after start)")
        save_state(state)
    refresh_dashboard(None)
    print(json.dumps({"recorded": ev, "downtime_spans": state.get("downtime_spans")}, indent=2))


def cmd_tick(args: argparse.Namespace) -> None:
    """Single idempotent orchestration tick: sync -> promote -> poll/merge -> publish -> emit messages."""
    with state_lock():
        state = load_state()
        tick_now_iso = utc_now()
        prev_tick_iso = state.get("last_tick_at")
        if prev_tick_iso:
            prev_dt = parse_iso(prev_tick_iso)
            now_dt = parse_iso(tick_now_iso)
            if prev_dt and now_dt and (now_dt - prev_dt).total_seconds() >= OFFLINE_GAP_MINUTES * 60:
                record_downtime_span(state, prev_tick_iso, tick_now_iso, reason="bridge_offline")
        state["last_tick_at"] = tick_now_iso
        sync_res = sync_master(state, skip_seeds=args.skip_seeds)
        promoted = promote_track2_to_track1(state)

        poll_res = None
        yielded_res = None
        yielded_poll = None
        merge_res = None
        publish_res = None
        cancelled = []

        if state.get("active_item_id"):
            poll_res = poll_active(
                state,
                fetch_failure_logs=True,
                auto_trigger_codex=True,
            )
            if poll_res.get("pr_state") == "MERGED":
                merge_res = merge_active(state, skip_seeds=args.skip_seeds)
                poll_res = None
            elif poll_res.get("pr_state") == "CLOSED":
                # Active PR was closed externally: remove from active gate and move to completed/withdrawn
                aid = state["active_item_id"]
                bucket, idx, item = find_item(state, aid)
                if bucket == "track1" and item:
                    item["status"] = "withdrawn"
                    state["track1"].pop(idx)
                    state["completed"].append(item)
                state["active_item_id"] = None
                promoted.extend(promote_track2_to_track1(state))
                poll_res = None
            elif poll_res.get("ready_to_merge") and args.auto_merge:
                _, _, _active_for_merge = find_item(state, state.get("active_item_id"))
                if _active_for_merge and _active_for_merge.get("hold_merge"):
                    _active_for_merge.setdefault("hold_started_at", utc_now())
                    merge_res = {
                        "merged": False,
                        "held": True,
                        "item_id": _active_for_merge["id"],
                        "pr_number": _active_for_merge.get("pr_number"),
                        "reason": "hold_merge",
                    }
                else:
                    merge_res = merge_active(state, skip_seeds=args.skip_seeds)
                    poll_res = None
            elif poll_res.get("pr_state") == "OPEN" and (
                poll_res.get("ci_state") == "failed" or poll_res.get("conflicting")
            ):
                # Yield the single active CI slot immediately on CI failure or unexpected merge conflict
                # so the next ready Track 1 PR can publish while this one fixes/rebases.
                # (For Codex findings, wait for the originating session to confirm they are actionable
                # via `NEEDS_EDITS` -> `train.py yield-active` so false positives don't cancel a green CI run.)
                yielded_poll = poll_res
                yielded_res = yield_active_gate(state, poll_res, cancel_ci=True)
                promoted.extend(promote_track2_to_track1(state))
                poll_res = None

        # Poll already-open precheck PRs first (catches findings before publishing),
        # then publish immediately if CI is idle (zero-second idle gap for clean validated PRs!),
        # then open any remaining Track 1 / Track 1.5 0-runner Codex prechecks!
        precheck_findings = poll_codex_precheck_slots(state, open_new=False)
        if precheck_findings:
            promoted.extend(promote_track2_to_track1(state))

        if not state.get("active_item_id") and args.auto_publish:
            pub = publish_item(state, None, cancel_stale=args.cancel_stale)
            if pub.get("published"):
                publish_res = pub
                poll_res = poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)

        precheck_findings_post = poll_codex_precheck_slots(state, open_new=True)
        if precheck_findings_post:
            precheck_findings.extend(precheck_findings_post)
            promoted.extend(promote_track2_to_track1(state))

        if args.cancel_stale and state.get("active_item_id"):
            _, _, active_item = find_item(state, state["active_item_id"])
            if active_item:
                cancelled = cancel_stale_pr_runs(active_item["branch"])

        track15_res = None
        if sync_res.get("changed") or (merge_res and merge_res.get("merged")):
            track15_res = precheck_track2(state, depth=TRACK15_DEPTH, emit_messages=True)

        pending = build_pending_messages(state, [yielded_poll, poll_res, *precheck_findings])
        if track15_res and track15_res.get("messages"):
            pending.extend(track15_res["messages"])
        save_state(state)

    refresh_dashboard(poll_res)

    out = {
        "ts": utc_now(),
        "master": sync_res,
        "promoted": promoted,
        "yielded": yielded_res,
        "active_poll": poll_res,
        "merged": merge_res,
        "published": publish_res,
        "cancelled_stale_runs": cancelled,
        "summary": {
            "master_sha": state["master_sha"],
            "active_item_id": state["active_item_id"],
            "track1": [
                {
                    "slot": i + 1,
                    "id": it["id"],
                    "branch": it["branch"],
                    "status": it["status"],
                    "pr": it.get("pr_number"),
                    "base": (it.get("base_sha") or "")[:8],
                    "head": (it.get("head_sha") or "")[:8],
                    "session_id": it["session_id"],
                }
                for i, it in enumerate(state["track1"])
            ],
            "track2": [
                {
                    "pos": i + 1,
                    "id": it["id"],
                    "branch": it["branch"],
                    "depends_on": it.get("depends_on"),
                    "review_status": it.get("review_status", "passed"),
                    "review_count": item_review_count(it),
                    "required_reviews": REQUIRED_REVIEWS,
                    "session_id": it["session_id"],
                }
                for i, it in enumerate(state["track2"])
            ],
        },
        "pending_messages": pending,
    }
    print(json.dumps(out, indent=2))


def cmd_ack_message(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        sent = state.setdefault("sent_notifications", {})
        acked = []
        for key in args.keys:
            sent[key] = utc_now()
            acked.append(key)
            # If acknowledging a rebase notification, transition needs_rebase -> rebasing
            if key.startswith("rebase:"):
                parts = key.split(":")
                if len(parts) >= 2:
                    bucket, _, item = find_item(state, parts[1])
                    if bucket == "track1" and item and item.get("status") == "needs_rebase":
                        item["status"] = "rebasing"
            elif key.startswith("spec-rebase:"):
                parts = key.split(":")
                if len(parts) >= 2:
                    bucket, _, item = find_item(state, parts[1])
                    if bucket == "track1" and item and item.get("spec_status") == "needs_rebase":
                        item["spec_status"] = "rebasing"
        save_state(state)
    print(json.dumps({"acked": acked}, indent=2))


def cmd_yield_active(args: argparse.Namespace) -> None:
    """Yield the active CI slot after the originating session confirms Codex findings require edits."""
    with state_lock():
        state = load_state()
        if state.get("active_item_id") != args.item_id:
            raise SystemExit(
                f"Error: {args.item_id} is not the active PR (active={state.get('active_item_id')})"
            )
        fake_poll = {"conflicting": args.reason == "conflict", "ci_state": "failed" if args.reason == "ci_failed" else "pending"}
        yielded = yield_active_gate(state, fake_poll, cancel_ci=not args.no_cancel_ci)
        pub_res = None
        if args.auto_publish:
            pub_res = publish_item(state, None, cancel_stale=True)
        save_state(state)
    print(json.dumps({"yielded": yielded, "publish": pub_res}, indent=2))


def cmd_set_deps(args: argparse.Namespace) -> None:
    """Update or clear dependencies on a queued Track 2 item."""
    with state_lock():
        state = load_state()
        bucket, _, item = find_item(state, args.item_id)
        if bucket != "track2" or not item:
            raise SystemExit(f"Error: {args.item_id} is not in track2 (found in {bucket})")
        deps = [] if args.clear else parse_depends_on(args.depends_on)
        if args.item_id in deps:
            raise SystemExit(f"Error: item {args.item_id} cannot depend on itself")
        prev = item.get("depends_on")
        item["depends_on"] = normalize_depends_on(deps)
        log_event("deps_updated", {"item_id": args.item_id, "prev": prev, "depends_on": item["depends_on"]})
        promoted = promote_track2_to_track1(state) if not args.no_promote else []
        pending = build_pending_messages(state, None)
        save_state(state)
    print(
        json.dumps(
            {
                "item_id": args.item_id,
                "depends_on": item["depends_on"],
                "promoted_to_track1": promoted,
                "pending_messages": pending,
            },
            indent=2,
        )
    )


def cmd_prioritize(args: argparse.Namespace) -> None:
    """Move a Track 2 item to the head (position #1) of the Track 2 queue."""
    with state_lock():
        state = load_state()
        bucket, idx, item = find_item(state, args.item_id)
        if bucket != "track2" or not item:
            raise SystemExit(f"Error: {args.item_id} is not in track2 (found in {bucket})")
        state["track2"].pop(idx)
        item["priority_override"] = True
        state["track2"].insert(0, item)
        log_event("prioritized", {"item_id": args.item_id, "prev_pos": idx + 1, "new_pos": 1})
        save_state(state)
    print(json.dumps({"prioritized": args.item_id, "new_pos": 1, "depends_on": item.get("depends_on")}, indent=2))


def cmd_fold(args: argparse.Namespace) -> None:
    """Fold multiple Track 2 PRs into a single multi-commit train-car PR and rewire downstream dependencies."""
    members: list[str] = []
    for raw in args.members:
        for tok in re.split(r"[,\s]+", raw.strip()):
            if tok and tok not in members:
                members.append(tok)
    with state_lock():
        state = load_state()
        try:
            res = fold_items(
                state,
                member_ids=members,
                car_id=args.car_id,
                session_id=args.session_id,
                branch=args.branch,
                title=args.title,
                base_sha=args.base_sha,
                head_sha=args.head_sha,
                car_review_summary=args.car_review_summary,
                body_file=args.body_file,
                notes=args.notes or "",
                allow_cross_session=bool(args.allow_cross_session),
            )
        except ValueError as exc:
            raise SystemExit(f"Error: {exc}") from exc
        promoted = promote_track2_to_track1(state) if not args.no_promote else []
        pending = build_pending_messages(state, None)
        save_state(state)
    refresh_dashboard()
    print(
        json.dumps(
            {
                **res,
                "promoted_to_track1": promoted,
                "pending_messages": pending,
            },
            indent=2,
        )
    )


def cmd_precheck_track2(args: argparse.Namespace) -> None:
    """Run Track 1.5 conflict & staleness sweep over the top Track 2 items."""
    with state_lock():
        state = load_state()
        res = precheck_track2(state, depth=args.depth, emit_messages=args.emit_messages)
        save_state(state)
    if not args.no_dashboard:
        refresh_dashboard()
    print(json.dumps(res, indent=2))


def cmd_codex_precheck(args: argparse.Namespace) -> None:
    """Open and poll Codex-before-CI precheck PRs for non-active validated Track 1 slots."""
    with state_lock():
        state = load_state()
        enabled = ci_supports_codex_precheck(state.get("master_sha"))
        findings = poll_codex_precheck_slots(state) if enabled else []
        pending = build_pending_messages(state, findings) if findings else []
        save_state(state)
    print(
        json.dumps(
            {
                "codex_precheck_enabled": enabled,
                "findings": findings,
                "pending_messages": pending,
            },
            indent=2,
        )
    )


def cmd_demote(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        bucket, idx, item = find_item(state, args.item_id)
        if bucket != "track1" or not item:
            raise SystemExit(f"Error: {args.item_id} is not in track1")
        if state.get("active_item_id") == args.item_id:
            if args.cancel_ci:
                cancel_stale_pr_runs(None)
            state["active_item_id"] = None
        state["track1"].pop(idx)
        item["status"] = "queued"
        item["promoted_at"] = None
        item["validated_at"] = None
        if args.front:
            state["track2"].insert(0, item)
        else:
            state["track2"].append(item)
        promoted = promote_track2_to_track1(state) if not args.no_promote else []
        log_event("demoted", {"item_id": args.item_id, "promoted": promoted})
        save_state(state)
    print(json.dumps({"demoted": args.item_id, "promoted_to_track1": promoted}, indent=2))


def cmd_remove(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        bucket, idx, item = find_item(state, args.item_id)
        if bucket not in ("track1", "track2") or not item:
            raise SystemExit(f"Error: {args.item_id} not found in active tracks")
        if state.get("active_item_id") == args.item_id:
            state["active_item_id"] = None
        state[bucket].pop(idx)
        item["status"] = "withdrawn"
        state["completed"].append(item)
        promoted = promote_track2_to_track1(state)
        log_event("withdrawn", {"item_id": args.item_id, "reason": args.reason or ""})
        save_state(state)
    print(json.dumps({"removed": args.item_id, "promoted_to_track1": promoted}, indent=2))


def cmd_cancel_stale(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        active_branch = args.keep_branch
        if not active_branch and state.get("active_item_id"):
            _, _, item = find_item(state, state["active_item_id"])
            if item:
                active_branch = item["branch"]
    cancelled = cancel_stale_pr_runs(active_branch, dry_run=args.dry_run)
    print(json.dumps({"kept_branch": active_branch, "dry_run": args.dry_run, "cancelled": cancelled}, indent=2))


def cmd_mark_reviewed(args: argparse.Namespace) -> None:
    """Record an independent subagent correctness & quality review (or update review status) for a queued item."""
    with state_lock():
        state = load_state()
        bucket, _, item = find_item(state, args.item_id)
        if not item:
            raise SystemExit(f"Error: item {args.item_id} not found")
        if bucket == "completed":
            raise SystemExit(f"Error: item {args.item_id} is already completed")

        # Normalize legacy single-review items into the structured reviews list.
        revs = list(item_reviews(item))
        if getattr(args, "reset_reviews", False):
            revs = []

        now_ts = utc_now()
        summary = (args.summary or "").strip() if args.summary is not None else ""
        if args.status == "passed":
            if not summary:
                raise SystemExit(
                    "Error: mark-reviewed --status passed requires a non-empty --summary describing this independent review"
                )
            existing_summaries = {(r.get("summary") or "").strip() for r in revs}
            if summary in existing_summaries:
                raise SystemExit(
                    f"Error: identical review summary already recorded on {item['id']} "
                    f"({len(revs)}/{REQUIRED_REVIEWS}); each independent review must provide its own distinct summary"
                )
            entry: dict[str, Any] = {"summary": summary, "reviewed_at": now_ts}
            if getattr(args, "reviewer", None):
                entry["reviewer"] = args.reviewer.strip()
            revs.append(entry)
            item["reviews"] = revs
            item["review_count"] = len(revs)
            item["review_summary"] = " | ".join((r.get("summary") or "").strip() for r in revs if r.get("summary"))
            if len(revs) >= REQUIRED_REVIEWS:
                item["review_status"] = "passed"
                item["reviewed_at"] = now_ts
            else:
                item["review_status"] = "pending"
                item["reviewed_at"] = None
        else:
            item["reviews"] = revs
            item["review_count"] = len(revs)
            item["review_status"] = args.status
            if summary:
                item["review_summary"] = summary
            if args.status != "passed":
                item["reviewed_at"] = None

        if args.test_summary:
            item["validated_summary"] = args.test_summary
        if args.base_sha:
            item["base_sha"] = args.base_sha
        if args.head_sha:
            item["head_sha"] = args.head_sha
        if args.body_file:
            dst = STAGING_DIR / item["id"] / "body.md"
            dst.parent.mkdir(parents=True, exist_ok=True)
            if Path(args.body_file).resolve() != dst.resolve():
                shutil.copy2(args.body_file, dst)
            item["body_file"] = str(dst)
        log_event(
            "review_updated",
            {
                "item_id": item["id"],
                "branch": item["branch"],
                "review_status": item["review_status"],
                "review_count": item["review_count"],
                "required_reviews": REQUIRED_REVIEWS,
                "summary": (summary or item.get("review_summary") or "")[:160],
            },
        )
        promoted = promote_track2_to_track1(state) if (is_review_ready(item) and not args.no_promote) else []
        pending = build_pending_messages(state, None)
        save_state(state)
    print(json.dumps({"item": item, "promoted_to_track1": promoted, "pending_messages": pending}, indent=2))


def cmd_status(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
    if args.json:
        print(json.dumps(state, indent=2))
        return
    msha = (state.get("master_sha") or "none")[:12]
    print(f"Tersus Merge Train | master={msha} | active={state.get('active_item_id') or 'none'}")
    print(f"Master cache: {MASTER_CACHE_DIR / (state.get('master_sha') or 'latest')}")
    active_slots = _active_track1_count(state)
    total_slots = max(TRACK1_SLOTS, len(state["track1"]))
    print(f"\nTrack 1 ({active_slots}/{TRACK1_SLOTS} active slots, {len(state['track1'])}/{TRACK1_MAX_TOTAL} total):")
    for i in range(total_slots):
        if i < len(state["track1"]):
            it = state["track1"][i]
            active_tag = " [ACTIVE PR]" if it["id"] == state.get("active_item_id") else ""
            repair_tag = " [PINNED-REPAIR]" if it.get("pinned_repair") else (" [REPAIR]" if it.get("status") == "needs_fix" else "")
            pr_s = f" PR#{it['pr_number']}" if it.get("pr_number") else ""
            spec_s = ""
            if it.get("spec_status"):
                spec_s = f" spec={it['spec_status']}@{(it.get('spec_target_sha') or '-')[:8]}"
            bkp_s = " [m-backup]" if it.get("master_backup") else ""
            print(
                f"  Slot {i+1}: {it['id']} `{it['branch']}`{pr_s}{active_tag}{repair_tag}{bkp_s} "
                f"status={it['status']} base={(it.get('base_sha') or '-')[:8]} "
                f"head={(it.get('head_sha') or '-')[:8]}{spec_s} ci={it.get('last_ci_status') or '-'} "
                f"codex={it.get('last_codex_status') or '-'} session={it['session_id'][:8]}"
            )
        else:
            print(f"  Slot {i+1}: <open>")
    print(f"\nTrack 2 (FIFO queue, {len(state['track2'])} waiting):")
    if not state["track2"]:
        print("  <empty>")
    for i, it in enumerate(state["track2"], start=1):
        dep_fmt = format_depends_on(it.get("depends_on"))
        dep_s = f" depends_on={dep_fmt}" if dep_fmt else ""
        rev = it.get("review_status", "passed")
        rc = item_review_count(it)
        rev_s = f" review={rc}/{REQUIRED_REVIEWS}({rev})"
        pr_s = f" PR#{it['pr_number']}" if it.get("pr_number") else ""
        print(
            f"  #{i}: {it['id']} `{it['branch']}`{pr_s}{dep_s}{rev_s} "
            f"session={it['session_id'][:8]} — {it['title'][:60]}"
        )
    merged = [it for it in state["completed"] if it.get("status") == "merged"]
    if merged:
        print(f"\nRecently merged ({len(merged)} total):")
        for it in merged[-5:]:
            print(
                f"  {it['id']} PR#{it.get('pr_number')} `{it['branch']}` -> "
                f"{(it.get('merge_commit_sha') or '-')[:12]} at {it.get('merged_at')}"
            )


def cmd_dashboard(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        if ensure_session_titles(state):
            save_state(state)
    ok = refresh_dashboard(force=True)
    print(
        json.dumps(
            {
                "updated": ok,
                "path": str(TRAIN_DIR / "dashboard.html"),
                "published": bool(ok and DASHBOARD_PUBLISH_CMD),
            },
            indent=2,
        )
    )


def cmd_sync_session_titles(args: argparse.Namespace) -> None:
    with state_lock():
        state = load_state()
        changed = ensure_session_titles(state, force=bool(args.force))
        if changed:
            save_state(state)
        titles = dict(state.get("session_titles") or {})
    refreshed = refresh_dashboard() if not args.no_dashboard else False
    print(json.dumps({"changed": changed, "count": len(titles), "session_titles": titles, "dashboard_updated": refreshed}, indent=2))


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Tersus local two-track merge train orchestrator")
    sub = p.add_subparsers(dest="cmd", required=True)

    s = sub.add_parser("init", help="Initialize mirror, directories, and master cache")
    s.add_argument("--skip-seeds", action="store_true")
    s.set_defaults(func=cmd_init)

    s = sub.add_parser("sync-master", help="Fetch origin/master and update shared master bundle + seeds")
    s.add_argument("--skip-seeds", action="store_true")
    s.set_defaults(func=cmd_sync_master)

    s = sub.add_parser("enqueue", help="Submit a locally-tested diff to Track 2 FIFO")
    s.add_argument("--id", help="Optional explicit item id")
    s.add_argument("--session-id", required=True)
    s.add_argument("--session-title", default="")
    s.add_argument("--branch", required=True)
    s.add_argument("--title", required=True)
    s.add_argument("--body", default="")
    s.add_argument("--body-file", default=None)
    s.add_argument("--existing-pr", type=int, default=None)
    s.add_argument("--base-sha", default=None)
    s.add_argument("--head-sha", default=None)
    s.add_argument("--depends-on", action="append", default=[], help="Item ID(s) this PR depends on (repeat flag or pass comma-separated IDs, e.g. --depends-on MT-101,MT-102)")
    s.add_argument("--test-summary", default="")
    s.add_argument("--review-summary", action="append", default=[], help="Confirmation summary of an independent subagent correctness & quality review (pass twice for 2 independent reviews)")
    s.add_argument("--review-summary-2", default=None, help="Optional second independent subagent review summary (equivalent to passing --review-summary twice)")
    s.add_argument("--allow-unreviewed", action="store_true", help="Queue with review_status=pending (blocked from Track 1 until 2 independent reviews pass)")
    s.add_argument("--notes", default="")
    s.add_argument("--no-promote", action="store_true")
    s.set_defaults(func=cmd_enqueue)

    s = sub.add_parser("adopt-pr", help="Adopt an existing open GitHub PR into the train")
    s.add_argument("--pr-number", type=int, required=True)
    s.add_argument("--session-id", required=True)
    s.add_argument("--session-title", default="")
    s.add_argument("--id", default=None)
    s.add_argument("--depends-on", action="append", default=[], help="Item ID(s) this PR depends on (repeat flag or pass comma-separated IDs)")
    s.add_argument("--notes", default="")
    s.add_argument("--as-active", action="store_true")
    s.add_argument("--no-promote", action="store_true")
    s.set_defaults(func=cmd_adopt_pr)

    s = sub.add_parser("promote", help="Pop eligible FIFO items from Track 2 into open Track 1 slots")
    s.set_defaults(func=cmd_promote)

    s = sub.add_parser("report-validated", help="Mark a Track 1 item validated on current master")
    s.add_argument("item_id")
    s.add_argument("--base-sha", required=True)
    s.add_argument("--head-sha", default=None)
    s.add_argument("--summary", default="")
    s.add_argument("--title", default=None)
    s.add_argument("--body-file", default=None)
    s.add_argument("--auto-publish", action="store_true")
    s.add_argument("--skip-bundle-check", action="store_true")
    s.add_argument("--offline", action="store_true")
    s.set_defaults(func=cmd_report_validated)

    s = sub.add_parser("report-spec-validated", help="Mark a Track 1 item speculatively validated on the active PR's head")
    s.add_argument("item_id")
    s.add_argument("--onto", required=True, help="Active PR head SHA that this branch was speculatively rebased onto")
    s.add_argument("--head-sha", default=None)
    s.add_argument("--summary", default="")
    s.add_argument("--body-file", default=None)
    s.add_argument("--auto-publish", action="store_true")
    s.add_argument("--skip-bundle-check", action="store_true")
    s.add_argument("--offline", action="store_true")
    s.set_defaults(func=cmd_report_spec_validated)

    s = sub.add_parser("publish", help="Publish the first validated Track 1 item to GitHub")
    s.add_argument("item_id", nargs="?", default=None)
    s.add_argument("--no-cancel-stale", action="store_true")
    s.set_defaults(func=cmd_publish)

    s = sub.add_parser("update-published", help="Push a fix/rebase commit for the active PR")
    s.add_argument("item_id")
    s.add_argument("--head-sha", default=None)
    s.add_argument("--replies-json", default=None)
    s.add_argument("--comment", default=None)
    s.add_argument("--no-trigger-codex", action="store_true")
    s.set_defaults(func=cmd_update_published)

    s = sub.add_parser("resolve-threads", help="Reply to and resolve PR review threads via GraphQL")
    s.add_argument("item_id")
    s.add_argument("--replies-json", required=True)
    s.set_defaults(func=cmd_resolve_threads)

    s = sub.add_parser("poll-active", help="Poll CI and Codex review status for the active PR")
    s.add_argument("--no-logs", action="store_true")
    s.add_argument("--no-trigger-codex", action="store_true")
    s.set_defaults(func=cmd_poll_active)

    s = sub.add_parser("merge-active", help="Rebase-merge the active PR once all gates are green")
    s.add_argument("--skip-seeds", action="store_true")
    s.set_defaults(func=cmd_merge_active)

    s = sub.add_parser("tick", help="Run one full orchestration cycle")
    s.add_argument("--auto-publish", action="store_true")
    s.add_argument("--auto-merge", action="store_true")
    s.add_argument("--cancel-stale", action="store_true")
    s.add_argument("--skip-seeds", action="store_true")
    s.set_defaults(func=cmd_tick)

    s = sub.add_parser("ack-message", help="Mark emitted message keys as sent")
    s.add_argument("keys", nargs="+")
    s.set_defaults(func=cmd_ack_message)

    s = sub.add_parser("yield-active", help="Yield the active CI slot (e.g. after session confirms Codex edits needed)")
    s.add_argument("item_id")
    s.add_argument("--reason", default="codex_findings", choices=["codex_findings", "ci_failed", "conflict"])
    s.add_argument("--auto-publish", action="store_true")
    s.add_argument("--no-cancel-ci", action="store_true")
    s.set_defaults(func=cmd_yield_active)

    s = sub.add_parser("mark-reviewed", help="Record an independent subagent correctness & quality review (2 required to promote from Track 2)")
    s.add_argument("item_id")
    s.add_argument("--status", default="passed", choices=["passed", "pending", "in_progress", "needs_edits"])
    s.add_argument("--summary", default=None)
    s.add_argument("--reviewer", default=None, help="Optional reviewer subagent id/label")
    s.add_argument("--reset-reviews", action="store_true", help="Clear previously recorded reviews before applying --status")
    s.add_argument("--test-summary", default=None)
    s.add_argument("--base-sha", default=None)
    s.add_argument("--head-sha", default=None)
    s.add_argument("--body-file", default=None)
    s.add_argument("--no-promote", action="store_true")
    s.set_defaults(func=cmd_mark_reviewed)

    s = sub.add_parser("set-deps", help="Update or clear dependencies on a Track 2 item")
    s.add_argument("item_id")
    s.add_argument("--depends-on", action="append", default=[], help="Dependency item ID(s) (repeat flag or comma-separated)")
    s.add_argument("--clear", action="store_true", help="Clear all dependencies")
    s.add_argument("--no-promote", action="store_true")
    s.set_defaults(func=cmd_set_deps)

    s = sub.add_parser("prioritize", help="Move a Track 2 item to position #1 (head of Track 2)")
    s.add_argument("item_id")
    s.set_defaults(func=cmd_prioritize)

    s = sub.add_parser("fold", help="Fold multiple Track 2 PRs into a single multi-commit train-car PR")
    s.add_argument("--car-id", default=None, help="Optional explicit car MT ID")
    s.add_argument("--members", action="append", required=True, help="Member MT IDs to fold (repeat or comma-separated)")
    s.add_argument("--session-id", required=True)
    s.add_argument("--branch", required=True)
    s.add_argument("--title", required=True)
    s.add_argument("--base-sha", default=None)
    s.add_argument("--head-sha", default=None)
    s.add_argument("--car-review-summary", required=True, help="Car-level cross-PR / AGENTS.md review summary")
    s.add_argument("--body-file", default=None)
    s.add_argument("--notes", default="")
    s.add_argument("--allow-cross-session", action="store_true")
    s.add_argument("--no-promote", action="store_true")
    s.set_defaults(func=cmd_fold)

    s = sub.add_parser("precheck-track2", help="Track 1.5 conflict & staleness sweep across top Track 2 items")
    s.add_argument("--depth", type=int, default=TRACK15_DEPTH)
    s.add_argument("--emit-messages", action="store_true")
    s.add_argument("--no-dashboard", action="store_true")
    s.set_defaults(func=cmd_precheck_track2)

    s = sub.add_parser("codex-precheck", help="Open/poll Codex-before-CI precheck PRs on non-active validated Track 1 slots")
    s.set_defaults(func=cmd_codex_precheck)

    s = sub.add_parser("demote", help="Move a Track 1 item back to Track 2")
    s.add_argument("item_id")
    s.add_argument("--front", action="store_true")
    s.add_argument("--cancel-ci", action="store_true")
    s.add_argument("--no-promote", action="store_true")
    s.set_defaults(func=cmd_demote)

    s = sub.add_parser("remove", help="Withdraw an item from the merge train")
    s.add_argument("item_id")
    s.add_argument("--reason", default="")
    s.set_defaults(func=cmd_remove)

    s = sub.add_parser("cancel-stale-runs", help="Cancel queued/in-progress CI runs on non-active PRs")
    s.add_argument("--keep-branch", default=None)
    s.add_argument("--dry-run", action="store_true")
    s.set_defaults(func=cmd_cancel_stale)

    s = sub.add_parser("status", help="Show current merge train state")
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_status)

    s = sub.add_parser("record-downtime", help="Record a bridge-offline downtime span excluded from throughput")
    s.add_argument("--start", required=True, help="Start ISO timestamp (UTC, e.g. 2026-12-18T18:13:42Z)")
    s.add_argument("--end", required=True, help="End ISO timestamp (UTC, e.g. 2026-12-18T19:42:30Z)")
    s.add_argument("--reason", default="bridge_offline")
    s.set_defaults(func=cmd_record_downtime)

    s = sub.add_parser("dashboard", help="Render live HTML dashboard (and run optional publish hook)")
    s.set_defaults(func=cmd_dashboard)

    s = sub.add_parser("sync-session-titles", help="Fetch and backfill canonical session titles in state.json")
    s.add_argument("--force", action="store_true", help="Re-fetch all session titles and overwrite stale per-item titles")
    s.add_argument("--no-dashboard", action="store_true", help="Skip re-rendering HTML dashboard")
    s.set_defaults(func=cmd_sync_session_titles)

    s = sub.add_parser("prune-caches", help="Prune obsolete and superseded GitHub Actions caches")
    s.add_argument("--dry-run", action="store_true")
    s.add_argument("--keep-base", type=int, default=CACHE_KEEP_BASE_V5)
    s.add_argument("--keep-seeds", type=int, default=CACHE_KEEP_SEEDS_V2)
    s.add_argument("--keep-verdicts", type=int, default=CACHE_KEEP_VERDICTS_PER_SHARD)
    s.set_defaults(func=cmd_prune_caches)

    return p


def main() -> None:
    parser = build_parser()
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
