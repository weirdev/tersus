# Compiler Special-Casing Removal & Soundness Cleanup — Handoff Context

**Target repository:** `github.com/weirdev/tersus`
**Base `master` at handoff:** `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` (Merge #353)

## Summary of Completed Work (Merged to `master`)

All of Phases 0–21, the repository anti-special-casing documentation & lint guard (`22.0`), two standalone compiler soundness bugfixes (`MT-513`), Phase 22 Wave A (`22.1–22.6`), and Phase 22 Wave B Car B (`22.7–22.10`) are **merged on `master`**:

| Workstream | Train / PR | Status | Notes |
|---|---|---|---|
| Phase 20 (21 PRs: Cars 20-A..D + two-seed 20.2b) | `MT-407` (#728), `MT-423` (#731), `MT-252` (#738), `MT-425` (#740), `MT-406` (#774) | **Merged** | 100% landed |
| Phase 21 (23 PRs: Cars 21-A..E + two-seed 21.8) | `MT-417` (#776), `MT-404` (#778), `MT-408` (#781), `MT-368` (#782), `MT-410` (#793), `MT-403` (#797) | **Merged** | 100% landed |
| Standalone bugfixes (`Option<Box<Self>>` segfault + unresolved `?lN`/variant ownership rows) | `MT-513` (#835, folding `MT-503` + `MT-504`) | **Merged** | `bd19105eeb26` |
| Phase 22.0 (0-seed): `AGENTS.md` anti-special-casing invariants + diff-scoped `scripts/perf_guard.py` lint rules + unit tests | `MT-524` (#800) | **Merged** | `a44c6e9d7a97` |
| Phase 22 Wave A (`22.1–22.6`: dead Unicode/encode deletion net −5,799 lines, fail-closed `typeMayMutate`/formatter/backend, typed `Slice`/`List` patterns) | `MT-538` (#812) | **Merged** | `6c7173a80955` |
| Phase 22 Wave B — Car 22-B (`22.7–22.10`: dyn fail-closed normalization & async worklist, ghost-block capture recheck, bounded MirMono drop fixpoint & `defId` poly-ghost, unified `resolveProofHead` & typed `VTableSlot`) | `MT-574` (#837) | **Merged** | `7b2494b6a22d` |

## Remaining Unmerged Branches (Ready to Resume & Land)

Both remaining Phase 22 Wave B cars are **fully implemented, Stage A certified, and dual cross-family reviewed (0 blocking)** — they only need final rebase/seed-pin onto current `master` and CI merge:

| Car | Scope | GitHub Branch | Current Tip SHA | Base SHA | Remaining Steps |
|---|---|---|---|---|---|
| **Car 22-C (`MT-581`)** | 4 PRs (`22.11–22.14`): key ~327 protocol lookups by `LangItem`, `isPrimitiveTypeName`/normalized `isArrayTarget`/std-only `modelFnOf`, `mir::encode` & `fninfo` on `ModelKind`, scoped pack bound calls (incl. unary proof rewrites) & active-`seen` struct-inv renames | `handoff/mt/MT-581-sc-car-phase22-c-typed-protocols-and-models` | `8c4313025dd757188b56bb775d65b84b5dd2935f` | `e88b9a2eeb94` | Already rebased onto `e88b9a2eeb94` with Stage B converged (`T1 == T2 == 57bc679e96ba`, `R == R0 == 80847128a4da`, `check_format` 50/50, `lint` 0, `check-ir` 4/4, `-O1 --freestanding-checked mir_passes_and_cli_p2` + `subproc` + 1,482 corpus + `proof_helper` + `validator_proof_diagnostics` PASS; Codex P2 on `modelFnOf` fixed). Ready to upload seed, open PR, and merge. |
| **Car 22-D (`MT-598`)** | 4 PRs (`22.15–22.18`): structured elaborator/worker refusal statuses (`interfaceFault` 3, `internal` 5, `unparsed`, `mir failed`, exit 2 / `refused`), unified `compiler/validate.tersus` scheduling & env config, strict `compiler/proof/diagnostic.tersus` inspect parser & fail-closed `full/selected`/`abi/selected`/`full/runtimewire` | `handoff/mt/MT-598-sc-car-phase22-d-structured-errors-and-compiler-cleanup` | `c0a52b6bb53712651e9d4ff7fc3dfdd983a4b577` | `7b2494b6a22d` | Rebase onto latest `master` (zero conflicts expected after `7b2494b6` refresh; `CopyShared`/library-build notes documented below), run Stage B (`T1 == T2`, `R == R0`, `check_format.py`, `perf_guard.py lint --strict-base`, `check-ir` 4/4, `check-alloc` 19/19, `mir_passes*` + `failure_workers` + `selected_imports` + `native_interfaces` + `proof_helper` + `check-f0-lower-arena.sh`), open PR & merge. |

## Important Operational Notes for Resuming
1. **Never touch `tersus/bootstrap/perf_budgets.json`** unless explicitly ratcheting down; `frontend.ll` now has ~0.9 MiB headroom after `MT-585` (`a49e9c5de699`).
2. **Never execute a `tersus build` output of `mir_passes_and_cli*` directly from disk:** `findToolExe` resolves `getExePath()` first, causing the test binary to re-spawn itself recursively. Always invoke via `tersus run`.
3. **CI memory mapping cap on `--freestanding-checked`:** Ubuntu runners cap `vm.max_map_count` at `1,048,576`, and `--freestanding-checked` assigns a separate mapping + guard page per allocation. Keep heavy in-test `monomorphize` fixtures `--no-prelude` and run growing/nonconvergent tests through the compiler binary (`tersus llvm`) rather than in-process in the checked test binary.
4. **Car 22-D rebase note (`MT-598`):** During conflict refresh onto `7b2494b6`, two pre-existing library-build paths (`units.tersus:1437` / `handoff.tersus:904` library loading, and `validate.tersus:1333–1374` library prep/encode) still return plain errors/notLoaded rather than structured statuses; extending those is clean follow-up work.

## Files in This Directory
- `CONTEXT.md` — this status & resume guide
- `phase22-plan-and-status.md` — Phase 22 Waves A & B item-by-item breakdown + deferred follow-up backlog
- `tersus-special-casing-removal-master-plan.md` — original master plan (Phases 0–20)
- `tersus-special-casing-phase0-report.md` — Phase 0 baseline measurements
- `tersus-special-casing-post-phase20-survey.md` — Post-Phase-20 survey (Phase 21 plan)
