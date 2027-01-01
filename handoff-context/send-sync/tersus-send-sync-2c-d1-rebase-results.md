# Tersus Send/Sync — D1 rebase and performance readback

> Historical plan snapshot. See [CONTEXT.md](CONTEXT.md) for the current branch map and resume steps. Recovery archives and scratch files mentioned here are not included.

**Dec 28, 2026.** Rebased the Phase 2C D1 proof codec onto local master `87d13b835381d898e5c81b66533def51b8a0aa45`. The 18-file patch applied cleanly with `git apply --3way`. The ordered added and removed source lines match the reviewed D1 patch (SHA-256 `8cff6d7761acacf1063c6d93d4351932502085a468d2f273a0bd9fc71abacad2`); no semantic change was made. This is scoped rebase validation, not a rerun of the full certification on `62e1a387`.

## Matched cold emitter comparison

Same Linux x86-64 worker, Clang/LLD 23.1.3, four validation workers, fresh cache per unit and GNU `time -v`. The parent used the verified `87d13b83` seed; the candidate used the warm T1 generated after applying D1. The foreground unit ran alone on each command, but other scoped work ran on the worker during cold checks: use the wall/validator timings only for checking ceilings, not as a speed comparison. The separate standard driver A/B is the matched timing comparison.

| Emitter metric | Parent `87d13b83` | `87d13b83` + D1 | Delta | Ceiling | Candidate margin |
|---|---:|---:|---:|---:|---:|
| IR bytes | 61,822,231 | 61,953,358 | +131,127 (+0.21%) | 62,809,702 | 856,344 |
| Peak RSS (KiB) | 6,866,208 | 6,912,804 | +46,596 (+0.68%) | 7,200,000 | 287,196 |
| `val_run` | 190.90 s | 186.34 s | not a timing comparison | 300 s | 113.66 s |

**Frontend IR is the tightest gate for D2a.** The rebased D1 frontend is **59,653,942 bytes**, only **10,032 bytes** below the unchanged **59,663,974-byte** ceiling. It peaks at 8,279,920 KiB against 8,400,000 KiB. The emitter has only 308 `llvm.memcpy` calls of headroom (72,792 / 73,100). Measure cold frontend IR on the first D2a candidate before adding D2b or queueing; if it exceeds the ceiling, split out or include a behavior-preserving IR reduction, without changing budgets.

## What passed on the rebased candidate

- Warm T1 from the verified master seed and native materialization; no rebase-only T2/T3, fresh `validate-self`, or full corpus rerun.
- Strict lint, all split and unified IR/memcpy/zero-`clone.*` budgets, valid numeric cold RSS and validator-time samples for all three units, and both deterministic allocation workloads.
- `mir_passes_and_cli`, subprocess MIR/CLI, native and Python worker-origin suites, and `protected_payload_units`. The combined bounded fixture passed `check`, `owned`, and `run` in both worker modes; `run` returned `42` in each.
- Standard four-worker driver A/B passed: 46.92 s → 46.09 s (−1.8%), with no phase above the regression threshold. Read that as no observed regression, not as a demonstrated speedup.

## Reproduce and recover

- Baseline compiler seed: `ebd8555bbe90ba80b96b7663b85b6479c09425349673f3382cb6d1235478c554`. Runtime seed: `6cd077242b8aefa5fe93d15f0b00d248d4ba7b30f3967aa8a7aa1d27fdf0cc99`. Both matched the base's pins.
- Private rebased patch: `local-archives/send-sync-phase2c-d1/d1-87d13b83.patch`, SHA-256 `4fdc997c657621dff0ad1b23e879c324048b5d6c5a2ccf7f3128997cab20785f`.
- Private rebased T1: `local-archives/send-sync-phase2c-d1/tersus-87d13b83.ll`, SHA-256 `9bdfee67600aa994b176208abda3ec6f8d66d63760a71002ce739e803b3c9ab4`.
- Working recipe: `scratch/d1-rebase/measure.sh` on the Linux worker. Run `build`, `paired-emitter`, `candidate-unit compiler`, `candidate-unit frontend`, `ir`, `scoped`, `alloc`, and `ab` with the verified baseline compiler and separate `parent`/`candidate` roots. The `ir` check uses the candidate's actual split outputs and exact unified T1 seed. No repository pin or queue change.
