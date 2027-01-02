# Tersus Two-Track Merge Train

Standalone, environment-agnostic orchestration tooling for serializing concurrent coding-agent PRs through a single active GitHub Actions CI run (`weirdev/tersus`), with:

- **Two-track queueing:** Unbounded Track 2 FIFO queue with `depends_on` DAGs, `hold_merge` gating, 2-review enforcement, and multi-PR train-car folding (`train.py fold`).
- **Track 1.5 pre-warming & 0-runner review precheck:** Zero-cost `git merge-tree` conflict/staleness sweeps and `codex-precheck`-labeled GitHub PRs that run automated code review without consuming GitHub Actions runners.
- **2-deep speculative rebasing + Master Hedge:** Keeps a fallback validated on `master` while speculatively stacking follow-up PRs onto the active PR head, then mechanically reparenting exact trees in `<1s` via `git commit-tree` when the upstream PR merges.
- **Mechanical pre-publish preflight guards:** Local `<3s` checks for `perf_guard.py` lint, `tersus.ll` IR size / `llvm.memcpy` / zero-`clone.*` budgets, stale seed pins, and a one-way `perf_budgets.json` ratchet lock.
- **Static HTML dashboard:** Self-contained SVG railway map, per-session queue table, cycle-time waterfall, and throughput summary (`render_dashboard.py`).

## Files

- `train.py` — Main CLI orchestrator (`init`, `enqueue`, `fold`, `mark-reviewed`, `report-validated`, `report-speculative`, `tick`, `yield-active`, `resolve-threads`, `precheck-track2`, `dashboard`, `prune-caches`, `status`).
- `render_dashboard.py` — Renders `<TERSUS_TRAIN_DIR>/dashboard.html` from `state.json` and `events.jsonl`.
- `PROTOCOL.md` — Portable agent instructions for both **Implementing/Worker Agents** and the **Coordinator Agent**.
- `import_handoff.py` — Imports a `HANDOFF_STATE.json` from another coordinator into an empty `state.json` (run after `init`; pushes nothing).
- `test_train.py` — Offline unit test suite (uses temporary local bare git remotes and mocked GitHub GraphQL responses).
- `test_import_handoff.py` — Offline unit tests for `import_handoff.py`.

## Prerequisites

- Python 3.10+ (standard library only)
- `git` 2.38 or later. The tool uses `git merge-tree --write-tree`, which older git lacks; with older git, clean merges are reported as conflicts.
- GitHub CLI (`gh`), authenticated for the target repository (required for live GitHub operations; not required for `test_train.py`)

## Quickstart

```bash
export TERSUS_TRAIN_DIR="$HOME/.tersus-merge-train"
export TERSUS_GITHUB_REPO="weirdev/tersus"

# Initialize local bare mirror, state.json, and master cache
python3 tools/merge-train/train.py init

# Enqueue a 2x-reviewed branch into Track 2
python3 tools/merge-train/train.py enqueue \
  --session-id worker-1 \
  --branch feat/my-change \
  --title "feat: my change" \
  --review-summary "Reviewer 1 (cross-family adversarial): PASS" \
  --review-summary-2 "Reviewer 2 (spec & quality): PASS"

# Run one orchestration tick (sync master, precheck, promote, publish, poll, auto-merge)
python3 tools/merge-train/train.py tick --auto-publish --auto-merge --cancel-stale

# Render local HTML dashboard to $TERSUS_TRAIN_DIR/dashboard.html
python3 tools/merge-train/train.py dashboard
```

See [`PROTOCOL.md`](PROTOCOL.md) for the complete worker/coordinator agent workflow and environment variable hooks.

## Resuming from a handoff

Run this after `init` and before enqueuing anything; it refuses a non-empty `state.json` and pushes nothing. `--merged-ids` lists dependencies that already merged but are missing from the handoff.

```bash
python3 tools/merge-train/import_handoff.py HANDOFF_STATE.json [--merged-ids MT-1,MT-2] [--dry-run]
```

## Running Tests

```bash
python3 tools/merge-train/test_train.py
python3 tools/merge-train/test_import_handoff.py
```
