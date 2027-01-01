# Linear Futures & Asynchrony Types — Handoff Context

This directory captures the full design plan, implementation status, branch mapping, and remaining work for the **Tersus Linear Futures Master Plan v4** (`linear-futures-master-plan-v4.md`).

## Overall Phase Status (against `weirdev/tersus` `master`)

| Phase | Scope | Status | Location / Reference |
|---|---|---|---|
| **Phase 0** | Fix MIR/move/drop/coro prerequisites & soundness holes | **MERGED** | `master` (PR #741) |
| **Phase 1A** | Implicit `T: Drop` + `T: ?Drop` opt-out, forbid `impl !Drop`, keep `linear struct`/`linear enum` | **MERGED** | `master` (PR #764, `518fabda1664`) |
| **Phase 1B** | Stdlib `?Drop` relaxation across containers, smart pointers, sync/async primitives | **MERGED** | `master` (PR #794, `5186d6db692f`) |
| **Car 1 (`MT-541`: Phases 2A + 2B + 3A)** | Associated type `?Drop`, dual-shape `Future`/`SpecPred`, `LinearPoll`/`LinearFuture`, shared `&Context`, borrowed `SpecPred`, linear `blockOnLinear`, linear coroutines (`linear async fn` / `linear async move`), mixed awaits, loops, partial moves, `Drop` cleanup liveness | **MERGED** | `master` (PR #844, `41daf5535829`) |
| **Car 2 (`MT-580`: Phases 3B-1 + 3B-2 + 4)** | Linear coroutine `Spec`/`spec` postconditions, witness-to-postcondition concrete trait conformance, hygienic `$specSelf`, callee-side `MirMoves` `cx`-escape check, stdlib `LinearFuture::Spec` bridge, unified `blockOn`/`Join2`/`Ready`/`Select2`/`Timeout` on `LinearFuture`, `mapFuture` (`Map`), `BorrowedPollAdapter`, `pollLinearOnce`, cross-module `.iface` `LinearFuture::spec` | **CERTIFIED ON `41daf5535829` & REVIEWED PASS** (`T1 == T2`, `R == R0`, `check-ir` 4/4, `check-alloc` 19/19, `lint` 0, `check_format` 34/34, `1,324/1,324` targeted corpus + `4/4` freestanding integration) | Branch: `handoff/mt/MT-580-car-phase3b-4` (`ced2c4df08cd907ad6135ffbe0f3f7ba5f9484ef`, 3 commits on `41daf5535829`) |
| **Car 3 (`MT-595`: Phases 5A + 5B + 5C)** | **5A:** `@lang("recoverable")`, compiler-owned unforgeable `Dormant` auto-marker, contextual `recoverable [linear\|affine] async fn`, fail-closed coroutine `suspend` lowering, `MirMoves` `carriedOnly`/exact-`calleeName` loan checks. **5B:** `std::future::Recoverable`, monotonic generation-stamped `WaiterToken` + single-lock wake-one handoff & head-writer reader-cohort wake (`waiter`/`locks`/`channel`), token-identified `AsyncNotify` permits, `V: Dormant` on shared-handle lock/channel futures, fallible `Instant::tryNow()`, scoped/injectable `TimerDriver`, `FallibleSleep`, `TimeoutRecover`, `Join2`/`Map` `Recoverable`, `Race`. **5C:** Sealed `(lockId, level, origMaxLevel, ready, prev)` invariants on `AsyncOrdered{Lock,Read,Write}Fut`, `LinearFuture` + `impl<T: Dormant> Recoverable` (releasing legacy `pollStep` locks on `suspend`), sealed pending-only `cancel(self) -> ghost Held`, `CancelRaceOutcome`/`CancelCleanupResult`/`immediateCleanup`/`raceCancel`, composed `join2` & cross-module `timeoutRecover` guard proofs | **CERTIFIED & 6/6 REVIEWED PASS** (`7,362/7,362` 16-shard corpus, `timers_freestanding` 0 leaks) | Branch: `handoff/mt/MT-595-phase5c-ordered-locks-cancellation` (`a34baec5fc8b496aa927997f73d7e20c7104e962`, 3 commits, depends on Car 2 `MT-580`) |
| **Phase 6** | Ownership inference (linear vs affine async fns), public contract fingerprinting, and docs (`ASYNC.md`, `LANGUAGE.md`, `DROPS.md`, `CONCURRENCY_PROOFS.md`) | **NOT STARTED** | Planned after Car 3 (`MT-595`) merges |
| **Phase 7** | Representation optimization (coro state layout, poll frame packing, measured against post-Phase-6 baseline) | **NOT STARTED** | Planned after Phase 6 merges |

## GitHub Branch & Commit Mapping

1. **`handoff/mt/MT-580-car-phase3b-4`** — `ced2c4df08cd907ad6135ffbe0f3f7ba5f9484ef`
   - 3-commit stack directly on merged Car 1 (`41daf5535829041f89377ad09831c00092dc206e`):
     - `9c1da185dc62445a6b0fff77f6448a8819f73e59` — Phase 3B-1 (`tersus.sha256` untouched)
     - `77095baadd370af4096a2167efb063a87aea0f08` — Phase 3B-2 (`tersus.sha256` untouched)
     - `ced2c4df08cd907ad6135ffbe0f3f7ba5f9484ef` — Phase 4 (converged `T1 == T2` `tersus.sha256 = 2885950e32cc736b093e8b42a76c75f8cc2eabc54b367c6726d588206684a218`, `R0 == R1 == R2 = 80847128a4da...`)
   - Certification on `41daf5535829..ced2c4df08cd`: `T1 == T2`, `R0 == R1 == R2`, `validate-self` (`b7308f7d7a329307`), `check-ir` 4/4 OK (`compiler` 18.6/21.9 MiB, `frontend` 56.9/56.9 MiB, `emitter` 59.6/59.9 MiB, `tersus` 135.1/138.6 MiB, `0 clone.*`), `check-alloc` 19/19 OK (`perf_budgets.json` untouched), `perf_guard.py lint --strict-base` 0, `scripts/check_format.py` 34/34 PASS + `tests/integration/check_format.py` PASS, `1,324/1,324` targeted corpus across 17 suites + 4/4 `-O1 --freestanding-checked` integration (`timers_freestanding`, `blocking_owned_freestanding`, `async_fs_freestanding`, `mir_passes_cli_subproc`), cross-family adversarial reviews PASS.

2. **`handoff/mt/MT-595-phase5c-ordered-locks-cancellation`** — `a34baec5fc8b496aa927997f73d7e20c7104e962`
   - 3-commit stack (Phases 5A, 5B, 5C) rooted at Phase 4 (`1dfc5150538c`):
     - `985ff6fd` — Phase 5A (`recoverable_compiler.tests` 76/76, 2/2 cross-family reviews PASS)
     - `a99742a8` — Phase 5B (`recoverable.tests` 39/39, `timers_freestanding` 3/3 with 0 leaks, 2/2 cross-family reviews PASS)
     - `a34baec5` — Phase 5C (`ordered_recovery_cancel.tests` 30/30, 2/2 cross-family reviews PASS)
   - Certification on `1dfc5150..a34baec5`: `T1 == T2` (`5a06183fa609`), `R1 == R0` (`f96be2f6eeb4`), `validate-self` OK, `check-ir` 4/4 OK (`0 clone.*`), `check-alloc` 19/19 OK (`perf_budgets.json` untouched), `perf_guard.py lint` 0, **7,362/7,362** full 16-shard corpus (`0` failed), `timers_freestanding` PASS.

## Dependency Order & Next Steps on Resume

1. **Land Car 2 (`MT-580`, Phases 3B-1 + 3B-2 + 4)** onto `master`:
   - `handoff/mt/MT-580-car-phase3b-4` (`ced2c4df08cd`) is already rebased onto `41daf5535829` and certified; rebase onto latest `master`, re-certify `T1 == T2` / `perf_guard.py` / `check_format.py` / targeted tests, and merge.
   - Minor non-blocking P2s noted in Car 2 review (optional cleanup):
     - `lib/elaborate/asyncspecs.tersus:446`: skip callee-position rewrite only when the parameter's type is not a function type (matching `shadowedByFunction` in `proofs.tersus`).
     - `lib/mir/moves/enginecalls.tersus:1137`: add explicit tests for `poll` returning `self` / `&*self` (rejected) vs returning a reference field carried by `self` (accepted).

2. **Land Car 3 (`MT-595`, Phases 5A + 5B + 5C)** onto `master` (after Car 2 merges):
   - Rebase the 3 commits `1dfc5150..a34baec5` from `handoff/mt/MT-595-phase5c-ordered-locks-cancellation` onto `master` (post-Car-2).
   - Keep `tersus/bootstrap/tersus.sha256` updated only on Commit 3, and update `tests/integration/mir_passes_cli_subproc.tersus` (`C6: langItemCount()` from `37` -> `38` for `LangItem::Recoverable`).
   - Certify `T1 == T2`, `R1 == R0`, `check-ir` 4/4, `check-alloc` 19/19, `lint` 0, `check_format`, `validate-self`, `timers_freestanding`, and corpus.

3. **Follow-up Compiler Soundness Fix (found during Phase 5C review, pre-existing outside Phase 5):**
   - `tersus/lib/mir/moves/engine.tersus:2562–2597` treats field reads inside any `impl` of a linear type as consuming the value. Because orphan rules allow a downstream module to implement a local trait on an imported linear struct, a foreign trait impl can read a public field on `self` and silently drop the linear struct without running its destructor/cancellation contract (e.g. leaking an acquired `AsyncOrderedLockFut` guard or `Held`). Restrict this rule to the linear type's defining module and add a cross-module `check-fail` regression test.

4. **Implement Phase 6 & Phase 7** per `linear-futures-master-plan-v4.md`:
   - Phase 6: ownership inference for `async fn` / `async` blocks, public contract fingerprinting, and docs (`ASYNC.md`, `LANGUAGE.md`, `DROPS.md`, `CONCURRENCY_PROOFS.md`).
   - Phase 7: representation optimization benchmarked against the post-Phase-6 baseline.
