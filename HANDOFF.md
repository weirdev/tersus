# Tersus Example Problems & Proof Ergonomics — Handoff Context

## 1. Landed on `master` (through `e88b9a2eeb94`)

### Substantial Examples & Stdlib Prerequisites
- **`tersus/examples/max_flow.tersus`** — Verified Dinic maximum flow over compressed sparse row (CSR) graphs with flow conservation/capacity validity, arbitrary s-t cut optimality, completeness, and $O(V E^2)$ CSR runtime proof (`No assumptions`, checked by `tersus/tests/integration/check_max_flow_certificate.sh` with 10/10 checks including 5 negative mutation controls).
- **`tersus/examples/async_file_copy.tersus`** — Lock-free owned-buffer positioned async file copy example built on owned positioned async I/O primitives in `lib/std/async/` (`No assumptions`).
- **Loop-proof soundness & capability series (D0–D6a)** — All landed on `master`, including loop-observation warm cache symlinking and parallel execution in integration tests.

### Proof Ergonomics Compiler & Stdlib Series (10/10 Landed)
1. **E0a/E0b** — `check_max_flow_certificate.sh` verification harness & mutation controls (`master`).
2. **E1** — Unit `-> ()` ghost lemmas in `examples/max_flow.tersus` (`e88b9a2eeb94`, PR #840).
3. **E2a** — 4-budget crowding attribution (`visit.crowding`) in `tersus proof explain` with branch/join fact-span replay (`e88b9a2eeb94`, PR #840).
4. **E2c** — Positive `IsVariant` implication forwarding in validator (`e88b9a2eeb94`, PR #840).
5. **E3a** — Inline and pointwise scoped proof blocks (`affirm ... by { ... };` and `affirm forall ... by { ... };`) (`f5dcc94c1b19`, PR #803).
6. **E3b** — Checked pure bare ghost lemma calls inside `by { ... }` blocks with full recursion/termination enforcement (`f5dcc94c1b19`, PR #803).
7. **E4** — Elaboration-time assertion-only `pred` composition inside `forall`, `=>`, and `by { ... }` (`f5dcc94c1b19`, PR #803).
8. **E5** — Minimal symbolic right-successor product primitive (`(a + 1) * b = a * b + b`) in `lib/validation/linear.tersus` (`e88b9a2eeb94`, PR #840).
9. **E6b** — Read-only `&prev` borrows of `define` snapshots in ghost calls (`0034f5ecf922`, PR #805).
10. **E8a** — Pre-`await` termination of temporary reference-holding `Drop` borrows + `MirMoves` `ScopeEnd` live-borrow fix (`0034f5ecf922`, PR #805).
11. **E8b** — Concrete `Future::Spec` and `SpecPred` (`OwnedBlockingSpec`, `BufferedIoSpec`) on `OwnedBlockingFuture` and `BufferedIoFuture` (`0034f5ecf922`, PR #805).

## 2. Active Follow-Up Work (0-Seed Examples Migration)
- **`examples-proof-ergonomics-migration`**: Single combined migration of `tersus/examples/max_flow.tersus` and `tersus/examples/async_file_copy.tersus` on top of `e88b9a2eeb94` applying E2c + E3a + E3b + E4 + E5 + E6b + E8a + E8b together (eliminating pointwise ghost proof loops, crowding-isolation wrappers, runtime ghost-snapshot clones, and the `CopyLane::nextChunk` borrow-splitting workaround while preserving `No assumptions` and 10/10 `check_max_flow_certificate.sh`).
- **Expected branch:** `handoff/work/3d76972f/examples-proof-ergonomics-migration` (in flight; will be updated once certified and reviewed).

## 3. Deferred / Closed Items (Explicitly Not Queued)
- **E2b (lexical fact selection) — Deferred (NO-GO):** E2a crowding attribution showed 0/4 representative loops failed from trigger/selection mismatch.
- **E6a (bounded `Int` list sums `sumRange(xs, lo, hi)`) — Closed (NO-GO / Deferred):** A 3-client `max_flow` pilot passed `check`/`No assumptions`/negative controls/certificate, but under checked `I64` overflow freedom every call required `|get(xs, k)| <= 10^9` element-bound `forall`s, resulting in net `+254` lines, `+30.78%` uncached validation wall time, and `+5.24%` peak RSS. Revisit only with `I128` `sumRange128` plus scoped `by { ... }` budget isolation.
- **`opaque pred` — Deferred:** Elaboration-time transparent `pred` composition (E4) suffices for current example workloads without adding opaque unfolding rules to the validator.
- **E7 (optional certificate runner replacement) — Deferred:** `check_max_flow_certificate.sh` already enforces all positive and negative mutation controls cleanly.
- **D6b (optional loop-invariant capability) — Deferred:** Qualified locally off-by-default; not needed by either example.
