# Tersus Two-Track Merge Train Protocol (Agent Instructions)

This document defines the coordination protocol between a **Coordinator Agent** (running `tools/merge-train/train.py` on a host with GitHub CLI `gh` access) and any number of **Implementing / Worker Agents** working concurrently on `weirdev/tersus` branches.

Its goal is to maximize merge throughput under a strict **1 active GitHub Actions CI run at a time** constraint (so a single PR gets all 20 parallel CI runners instead of splitting runners across concurrent PRs).

---

## Architecture Overview

- **Track 2 (Unbounded FIFO Queue):** Locally certified, 2x-reviewed diffs waiting to enter the merge pipeline. Supports single or multi-item `depends_on` edges, multi-PR train-car folding (`train.py fold`), and Track 1.5 conflict/staleness pre-warming (`precheck-track2`) plus 0-runner `codex-precheck` PRs.
- **Track 1 (Session-Diverse Active Slots):** Fixed active slots (default `5`, up to `12` total including items parked in `needs_fix`/`pinned_repair`) with session-diversity promotion (`max 1 active slot per session` in Pass 1, FIFO fallback in Pass 2; prioritized cars/items bypass the cap).
- **Publishing Gate (1 Active GitHub CI Run) + 2-Deep Speculative Pipeline:**
  - Exactly **1** PR runs active GitHub Actions CI at any time.
  - Non-active validated Track 1 PRs and top eligible Track 2 PRs may run automated code review on GitHub with label `codex-precheck`, which skips all GitHub Actions CI jobs (**0 CI runners used**).
  - While active PR `A` is running CI, the train keeps **1 Master-Hedge slot** validated on `master` (for zero-second failover if `A` yields) and arms **Hop-1 Speculative slots** onto `A` (plus **Hop-2** slots onto validated Hop-1 `B`). When `A` merges, `train.py` mechanically reparents any validated speculative tree onto the new `master` in `<1s` via `git commit-tree` and launches immediately.

---

## Instructions for Implementing / Worker Agents

### 1. Never Perform Direct GitHub Operations
- **Do NOT** push branches to GitHub, open/update GitHub PRs, upload `bootstrap-*` release assets, rebase-merge PRs, or run PR-shepherd loops directly.
- All GitHub pushes, release uploads, PR lifecycle updates, CI polling, review thread resolution, and rebase-merges are serialized exclusively through the Coordinator Agent running `train.py`.

### 2. Local Stage A Certification & 2 Independent Reviews (Before `SUBMIT`)
Before submitting a branch to Track 2:
1. Certify locally on your base commit (full bootstrap fixpoint `T1 == T2` / `T2 == T3`, unchanged or verified `runtime.ll`, `check_format.py`, `perf_guard.py lint --strict-base`, `perf_guard.py check-ir` with `0 clone.*` and `0` unapproved `perf_budgets.json` raises, `perf_guard.py check-alloc`, fresh `validate-self`, integration suites, and full 16-shard corpus).
2. Complete **2 independent correctness & code-quality reviews** by fresh reviewers, addressing any actionable findings and re-verifying affected tests:
   - **Cross-family, diff-only adversarial review (required for at least 1 of the 2 reviewers, and for multi-PR car reviews):** Use a reviewer from a **different model family** than the implementing agent. Give it **only the raw `git diff <base>..HEAD` + repository read access** — no author summary, no confirmation checklist, and no mechanical chores already enforced by scripts. Assign two bug-hunting mandates:
     1. **Invariant & assumption exploits:** For every new assumption, precondition, or soundness invariant, construct concrete counterexamples across callers, callees, reassignments, ghost vs. non-ghost boundaries, and depth/recursion bounds.
     2. **Sibling-site symmetry grep:** For every new field, variant, or check added beside an existing parallel one, grep every site handling the existing field across the repository and verify none were missed.
   - **Delta re-review:** Whenever rebase conflict resolution or a review fix modifies compiler, verifier, or soundness logic after the original 2/2 review, run a focused diff-only adversarial re-check on the delta before staging for Track 1.

### 3. Submitting to Track 2 (`SUBMIT`)
Send a structured `SUBMIT` message to the Coordinator Agent with:
- `branch`: git branch name
- `title`: concise PR title
- `base_sha` & `head_sha`: exact base and head commit SHAs
- `existing_pr` (optional): existing GitHub PR number if one is already open
- `depends_on` (optional): `MT-xxx` ID or list of IDs that must merge before promotion
- `test_summary`: 1-line summary of local Stage A verification
- `review_summary_1` & `review_summary_2`: summaries of the 2 independent reviews (reviewer identifier, model family, focus, verdict)
- `body`: public PR description markdown (no private paths, hostnames, or internal URLs)
- Staged bundle & seed files at `<TERSUS_TRAIN_DIR>/staging/<MT-xxx>/` (`pr.bundle`, `body.md`, plus `tersus.ll` / `runtime.ll` only when the corresponding `.sha256` pin changed)

**`hold_merge` rule:** Submitting a branch when authorized to land implies permission for the merge train to land it once CI and reviews are clean. Do **not** set `hold_merge: true` defensively; only set it when the user explicitly requests holding a specific PR from landing. Held items stay parked in Track 2 and never promote or consume CI capacity.

### 4. Multi-PR Train-Car Folding (`FOLD`)
When a session has multiple already-2x-reviewed PRs in Track 2, fold **3–5 PRs** (typically `<= ~3,000` non-test LOC) into a single **multi-commit train car**:
- Keep **1 clean commit per original PR** (preserving readable history) with **1 combined seed pin on the top commit only**.
- Run **1 cross-family, diff-only car-level adversarial review** over the combined diff.
- The folded car inherits the earliest member's queue position, receives car-first Track 1 priority, and automatically rewires all downstream `depends_on` edges via `train.py fold`.

### 5. Track 1 Rebase & Lean Stage B Recertification (`VALIDATED` / `SPEC_VALIDATED`)
When assigned a Track 1 slot (either onto `master` or speculatively onto an upstream PR head `<target_sha>`):
1. Fetch the cached base bundle and seeds from `<TERSUS_TRAIN_DIR>/master-cache/<sha>/` (or `speculative-cache/<sha>/`).
2. Rebase `<branch>` onto `<target_sha>` (keep a local backup ref if rebasing speculatively).
3. Run **Lean Stage B** recertification (target ~8–10 minutes):
   - **Bootstrap:** If compiler/stdlib sources changed and `T1` differs from the base pin, verify `T1 == T2` (re-pinning `T2` and verifying `T2 == T3` if `T1 != T2`); single-stage warm `T1` is only for `lib/validation/`, `tests/`, docs, or CI. Reuse warm `std-cache`; skip cold `T2`.
   - **Checks:** Run PR-touched tests, `scripts/check_format.py`, `scripts/perf_guard.py lint --base <base> --strict-base`, and `scripts/perf_guard.py check-ir` (`0 clone.*`, `0` unapproved `perf_budgets.json` raises).
   - **Targeted MIR/compiler checks:** When touching `lib/mir/` or `compiler/`, also run `perf_guard.py check-alloc` and `-O1 --freestanding-checked run tests/integration/mir_passes_and_cli_p2.tersus`; when touching payload/receipt/data structs, also run `tests/integration/protected_payload_units.tersus` and `tests/integration/mir_passes_cli_subproc.tersus`.
   - On a conflict-free rebase, skip the full 16-shard corpus, `ab`, and `validate-self` (unless `lib/validation/` changed) — GitHub's 20-runner CI covers the full matrix.
4. Stage `pr.bundle` (containing `refs/heads/<branch>`), `body.md`, and changed `tersus.ll` / `runtime.ll` into `<TERSUS_TRAIN_DIR>/staging/<MT-xxx>/` (or `.../staging/<MT-xxx>/speculative/` for speculative rebases).
5. Reply to the Coordinator Agent:
   - Master rebase: `VALIDATED <MT-xxx> base=<master_sha> head=<head_sha>` + 1-line summary
   - Speculative rebase: `SPEC_VALIDATED <MT-xxx> onto=<target_sha> head=<head_sha>` + 1-line summary

### 6. Handling CI Failures & Review Findings (`NEEDS_EDITS` / `FIXED` / `RESOLVE`)
- **Triage first:**
  - If an active PR needs code edits for a review finding or CI failure, reply `NEEDS_EDITS <MT-xxx>` immediately so the Coordinator yields the active CI slot to the next ready PR while you work.
  - Once fixed, re-validated, and restaged, reply:
    ```
    FIXED <MT-xxx> head=<new_head_sha>
    Threads:
    - <thread_id>: Fixed in <short_sha> — <concise explanation>
    ```
  - If every review finding is non-actionable / false positive (no push needed), reply:
    ```
    RESOLVE <MT-xxx>
    Threads:
    - <thread_id>: <evidence-backed rebuttal>
    ```

---

## Instructions for the Coordinator Agent

### 1. Role & Guardrails
- **Orchestrator only:** Never edit product code, rebase feature branches yourself (except via a dedicated rebase worker or `<1s` exact-tree `git commit-tree` reparenting in `train.py`), or silently raise `perf_budgets.json` ceilings.
- **Strict 1 active CI run:** Never have two PRs running GitHub Actions CI concurrently. All non-active PRs on GitHub must carry the `codex-precheck` label (0 CI runners).
- **Never waive failed gates or `hold_merge: true`:** Preserve failed checks and explicit holds verbatim. Never auto-promote, precheck, push, or merge an item while `hold_merge: true`.
- **Clean public PR metadata:** Strip any private hostnames, local filesystem paths, or internal links from PR bodies and comments before publishing to GitHub.

### 2. Core Orchestration Loop
Run `train.py tick --auto-publish --auto-merge --cancel-stale` on each polling tick (e.g. every 3 minutes **only while** `active_item_id` is non-null or any Track 1 / Track 2 item has `codex_precheck_status == pending`; disarm polling when idle):
1. **Sync `master`:** Downloads new `master` commits and verified bootstrap seeds into `master-cache/<sha>/`.
2. **Pre-publish preflight guards (`<3s`):** Before pushing any PR or uploading any seed release, `train.py` mechanically verifies:
   - Diff-scoped `perf_guard.py` lint (zero anti-patterns on added lines).
   - Staged `tersus.ll` IR size, `llvm.memcpy` counts, and zero `clone.*` definitions against `perf_budgets.json`.
   - Stale `tersus.sha256` pin detection when compiler/stdlib sources changed without re-pinning (explicitly overridable via `seed-unchanged` when IR is byte-identical).
   - One-way `perf_budgets.json` ratchet lock refusing ceiling increases without explicit `budget-increase-approved`.
3. **Codex-before-CI (`codex-precheck`):** Opens/polls 0-runner `codex-precheck` PRs for non-active validated Track 1 slots and top eligible Track 2 items. Any PR that previously received review findings (`had_codex_findings`) must clear `codex-precheck` on its revised tree before taking the active CI slot. When launching CI, `train.py` retargets `--base master` *before* removing `codex-precheck` so GitHub's `unlabeled` event runs against the real `master` base SHA.
4. **Auto-yield on failure/conflict:** If the active PR hits a non-flake CI failure or `CONFLICTING`/`DIRTY` state, cancel its remaining jobs, yield the CI slot (`yield-active --auto-publish`), forward exact failure logs/threads to the owner, and immediately publish the next validated Master-Hedge slot. For transient runner timing jitter on a single already-green job, rerun only failed jobs (`gh run rerun <run_id> --failed`) rather than discarding 21 green jobs.
5. **Auto-merge & `<1s` speculative handoff:** Once all CI checks are green, automated review is clean (or waived on usage-limit fallback), and 0 unresolved review threads remain, `train.py` rebase-merges (`gh pr merge --rebase --delete-branch`), reparents any validated speculative child whose base tree matches the new `master` in `<1s`, promotes Track 2 items into open Track 1 slots, dispatches `pending_messages`, and acknowledges them via `train.py ack-message`.
6. **Cache hygiene:** Periodically prunes superseded GitHub Actions caches (`train.py prune-caches`).

### 3. Configuration & Environment Hooks
All environment-specific behavior is controlled via environment variables (no code edits required):

| Variable | Default | Purpose |
|---|---|---|
| `TERSUS_TRAIN_DIR` | `~/.tersus-merge-train` | Local directory for `state.json`, `mirror.git`, caches, staging, and `dashboard.html` |
| `TERSUS_GITHUB_REPO` | `weirdev/tersus` | Target `owner/repo` on GitHub |
| `TERSUS_COORDINATOR_SESSION_ID` | `coordinator` | Coordinator identifier included in worker messages |
| `TERSUS_BRIDGE_HOST` | *(unset)* | Optional host label shown in worker cache/staging paths |
| `TERSUS_TRACK1_SLOTS` | `5` | Active healthy Track 1 slot count |
| `TERSUS_TRACK1_MAX_TOTAL` | `12` | Total Track 1 cap including `needs_fix` / `pinned_repair` items |
| `TERSUS_MAX_TRACK1_PER_SESSION` | `1` | Session-diversity cap in Pass 1 promotion |
| `TERSUS_REQUIRED_REVIEWS` | `2` | Independent reviews required before Track 1 promotion |
| `TERSUS_SPEC_FANOUT` | `5` | Max speculative rebase fan-out per active PR |
| `TERSUS_SESSION_TITLES_CMD` | *(unset)* | Optional shell command (`$1` = comma-separated IDs) printing JSON `{"<id>": "<title>"}` |
| `TERSUS_DASHBOARD_PUBLISH_CMD` | *(unset)* | Optional shell command receiving rendered `dashboard.html` on stdin |
| `TERSUS_SESSION_URL_TEMPLATE` | *(unset)* | Optional URL template (e.g. `https://example.invalid/sessions/{session_id}`) for dashboard links |
| `TERSUS_DISABLE_AUTO_DASHBOARD` | *(unset)* | Set to `1` to skip automatic dashboard rendering after ticks |
