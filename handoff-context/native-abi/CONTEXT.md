# Tersus Native ABI — Handoff Context

Status snapshot for resuming Tersus Native ABI Phase 1 landing and Phase 2 implementation on a fresh host.

## Goal & Architectural Constraints

- **Target:** A Tersus native ABI ultimately supporting all checked Tersus code, preserving source-level validation, ownership, lifetime, effect, and termination guarantees without requiring provider source or executable MIR at consumer compile time.
- **Phase 1 scope:** Linux x86-64 ELF static objects (`ET_REL`), matching compiler/toolchain/runtime generation, compiler-managed private artifact store, `-O2 -fno-lto`, whole-program compilation remains default. Separate `CheckedInterface`/`checkedDigest` and `NativeInterface`/`nativeFingerprint`. Never repurpose `extern fn`/`@export`/`@runtimeProvided` or mint synthetic `GhostFunction`s.
- **Zero budget raises:** Never raise `tersus/bootstrap/perf_budgets.json` (`compiler` 21.9 MiB / 28,100 memcpy / 4.39 GiB C1 RSS / `val_encode <= 60s`; `frontend` 59.66 MB / 76,800 memcpy; `emitter` 62.81 MB / 73,100 memcpy / 6.87 GiB E1 RSS; combined 145.33 MB / 177,900 memcpy; `check-alloc` `link_prune <= 787,000`; zero structural `clone.*`). Keep `tersus/bootstrap/runtime.sha256` untouched whenever runtime code does not change.

## Merged on `master` (8 Phase 1 PRs)

1. **D1** (PR #639) — Call-shape classifier.
2. **D1v.1 + D0** (PR #656) — Validator verdict identity (`verdicts-v2-*`) and complete batch execution.
3. **D1v.2** (PR #689) — Immutable entry bindings and definition well-definedness.
4. **D1v.3** (PR #703) — Proof-only calls and proof-rule bindings.
5. **D2a** (PR #714) — Checked/native interface projection.
6. **D2b** (PR #743) — Selected imports through copying, pruning, and ownership.
7. **Compiler IR headroom prerequisite** (PR #769) — Shared MIR / compiler IR reduction.
8. **D3** (PR #788, `6f113dd0b778`) — Certified static library objects (`lib-build`), private artifact store, and zero-copy `mergePartitionedEntriesOwned` in `lib/mir/encode/program.tersus`.

## Active Handoff Branches on GitHub (`weirdev/tersus`)

| Work Item | GitHub Branch | Head SHA | Status & Notes |
|---|---|---|---|
| **Validator cyclic proof-call termination** (`MT-549`) | `handoff/mt/MT-549-validator-cyclic-proof-termination` | `51e1a06e3754b7cb9bf5604801c35fa4b8b192bd` | **Ready to rebase & land.** Dual independent review PASS, Codex precheck clean, full Stage A certified (`T1 == T2`, `R0 == R1 == R2`, `validate-self`, 9,024/9,024 corpus across all 16 shards, `flat-patterns-c` 11/11, all 10 integration buckets, `check-ir` 4/4 OK, `check-alloc` 19/19 OK, cold `emitter` RSS 6.74/6.87 GiB). Carves out the pre-existing validator cyclic-proof-call soundness fix (46 `testCyclicProofCalls` cases + `lib/data/codec/codec.tersus` `Type::clone` fix). |
| **Phase 1 D4a + D4b.1 + D4b.2 Train Car** (`MT-583`) | `handoff/mt/MT-583-car-nativeabi-d4a-d4b2` | `86b2ca269bf1475f899f2e2df5882e9452812e1b` | **Ready to land! Rebased atop `7b2494b6a22d` with Codex P1 `@lang("list_literal")` fix + Test 3d + `-4.45 MB` IR trim.** Certified `T2 == T3` (`cb09ad37bfa8...`), `R == R0` (`80847128a4da...`), `check-ir` 4/4 OK (`compiler` 20.74/22.96 MB `+2.23 MB free` & 4.30/4.39 GiB RSS, `frontend` 57.16/59.66 MB `+2.50 MB free`, `emitter` 61.71/62.81 MB `+1.10 MB free` & 6.83/6.87 GiB RSS, `tersus` 139.61/145.33 MB `+5.72 MB free`, 0 `clone.*`, 0 budget raises), `check-alloc` 19/19, `validate-self`, `counted_loops`, `clone_elision`, 802/802 `variadic`/`pointers`/`refcell`/`borrow`, and all 7 native suites incl. Test 3d. |
| **Phase 1 D4b.3 (simplified private proof closure)** | `handoff/work/c5068929/phase1-d4b3` | `d82038c55a2e295c6f59528660454b7d69b0d1d0` | **Dual independent review PASS (r5) + full local cert** (`T1 == T2`, `R2 == R0`, `validate-self`, `check-ir` 4/4 OK, `check-alloc` 19/19, all 8 native suites incl. `native_proof_closure` Phases A–D & C1–C11). Uses `tersus-checked-export-v4` / `tersus-checked-contract-v3`, longest-path `heights` for `maxClosureDepth=64`, all 6 work bounds, private non-`std` generic template refusal in proof closures, termination-measure refusal on closure helpers, and full runtime+contract+ghost+loop+`Drop`/`Clone`+`packclosure`+`instance` cycle graph (`verifyClosureNoMixedCyclesSt`). Transplant onto `MT-583`'s unified `lib/mir/nativeabi/contract.tersus` base is completing now. |
| **Phase 1 D5 (`D5.1`–`D5.3` parallel/incremental builds)** | `handoff/work/c5068929/phase1-d5-r1` | `46a368e315ca62d8b7e58afe4c16a60a23f22d58` | **r1 passed all gates** (`T2 == T3`, `check-ir` 4/4 OK, `check-alloc` 19/19, `validate-self`, all 10 native suites incl. `native_groups`: verified `max_inflight=2`, `consumer_proof_reused=1` + `consumer_obj_reused=1` on body-only edit, invalidation on inferred transitive effect & weakened contract, generic fallback). **r2 implementing 8 review fixes** (`protectedRoots` in `irWithConsumerNative`, std/sibling/coherence cache keys, TOCTOU guard, closed-world `native_import` manifest binding + transitive linking, decoupled race-free consumer cache + ET_REL audit, build-flag compat check, typed ineligible fallback, deterministic link order) already converged `T1 == T2` & `check-ir` 4/4 OK and is finishing final tests now. |
| **Phase 1 D6 (benchmark harness & release gates)** | `handoff/work/c5068929/phase1-d6` | `2d80c27e7e3360dc9b66a65953c312dcdfe746b0` | **Dual independent review PASS (r2), zero compiler/lib/seed edits.** Adds `tersus/scripts/bench_native_groups.py`, 30 unit tests (`test_bench_native_groups.py`), `run_integration.py` wiring, and `PERFORMANCE.md` docs. Live `--gate` run passed 10/10 on 4 matched pinned CPUs (`4/4/4` workers, 6-provider DAG): **warm no-op `7.64x` speedup (`0.55s` vs `4.17s`, `46.9` vs `893.6 MiB` RSS)**; body-only edit `8.96s` vs `7.79s` (`0.87x`, `623.8` vs `867.5 MiB`, `built=1 cached=5 proof=1 obj=1`); cold wide build `60.66s` vs `9.65s` (`0.16x`, `max_inflight=4`) due to per-group `lib-build` subprocess startup/`std` overhead. |

## Phase 2 Plan (Finalized Revision 3 — Not Started)

- `./phase2_full_abi_and_dynamic_linking-plan.md` — Finalized Revision 3 design incorporating both adversarial reviews:
  - Universal generic validation at definition time (2.1).
  - No `Snapshot` trait: ghost ownership uses `View<'a, T>`, `define`/`old(*x)`, `T: Copy`, explicit `.clone()` + `View`, and compiler-owned logical entry bindings for async `$Spec` captures.
  - External `TemplateMir` (`tersus-abi-mir-v1`), Linux x86-64 ELF static + hosted `.so`, `libtersus_rt.so`, immutable requirements + exact-selection deployment records, pre-launch verifier.
  - Defers Swift-style VWT/PWT, resilient layouts, freestanding dynamic loading, hot-swapping, non-x86-64 backends, and third-party binary trust.
- `./phase2-adversarial-review-1.md` and `./phase2-adversarial-review-2.md` — Both completed adversarial review records.

## Exact Next Steps to Resume

1. **Land `MT-549`** (`handoff/mt/MT-549-validator-cyclic-proof-termination`): rebase onto latest `master`, re-pin `tersus.sha256`, open PR, merge.
2. **Land `MT-583`** (`handoff/mt/MT-583-car-nativeabi-d4a-d4b2`, `86b2ca269bf1` atop `7b2494b6`): already certified with the `@lang("list_literal")` P1 fix + Test 3d + `-4.45 MB` IR trim (`+1.10–2.50 MB` free in every IR unit); rebase onto latest `master` if moved, open PR, merge.
3. **Land D4b.3 + D5 + D6 (as a 3-PR car or sequential PRs atop `MT-583`):**
   - Rebase/certify simplified D4b.3 atop merged `MT-583` (inheriting its `+2.0 MB` per-unit IR headroom).
   - Finish dual review of D5 r2 and stack atop D4b.3.
   - Cherry-pick D6 (`scripts/` + `PERFORMANCE.md` only, 0 IR cost) atop D5.
   - Benchmark D5+D6 on a heavier multi-package workload (and consider an in-process `lib-build` follow-up to remove the ~8s per-subprocess `std`/startup tax on body-only edits and cold builds).
4. **Begin Phase 2** starting with 2.1 (universal generic validation at definition time).
