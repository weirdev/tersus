# Tersus Iteration Improvements — Handoff Context

**Last updated:** 2027-01-01 (against `master` `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`, `tersus.sha256` `89513e36d7d4`, `runtime.sha256` `80847128a4da`)

## 1. Overview

This workstream delivers Rust-like iteration ergonomics for Tersus while preserving formal termination proofs (`remainingBound`), borrow/move soundness, zero implicit clones, zero validator TCB (`lib/validation/`) edits, and strict compiler IR/allocation budgets:

- **One unified `FiniteIterator` trait** for both owned and source-borrowing iterators (`type Item = &'a T`, `Str<'a>`, `(&'a K, &'a V)`), plus 17 default adapters/consumers and idempotent `&(&'a T) -> &'_ T` collapse.
- **Separate GAT `LendingFiniteIterator` trait** (`type Item<'a> where Self: 'a`) for pull-tied mutable/buffer loans.
- **`IndexedIterator: FiniteIterator`**, **`IntoIterator`**, **`Iterable`**, first-class half-open **`low..high` (`Range`) expressions**, and **unified trait-based `for` loops (`AstStatement::ForIn`)**.
- **Measured compiler iteration adoption** (Phase 7a zero-alloc `listIsEmpty`/`listLen`, Phase 7b zero-alloc `AstListIter<'a>` + direct `HashMap`/`HashSet` ref iteration) and a standalone `frontend.ll` shrink (`perf-frontend-ir-shrink`) that restored `~0.85 MiB` of IR budget headroom.

## 2. Status Matrix

### Merged on `master` (14 PRs / 17 pre-fold PRs)

| Phase | PR | Merged Commit | Summary |
|---|---|---|---|
| **Phase 1** | `#643` | `8d4239ae1b04` | Validator implication ergonomics (zero-binder guard discovery, template-aware loop termination, canonical enum fallback, `shrinks` reachability). |
| **Phase 2** | `#653` | `348c444dd4b0` | Opt-in `std::iter::FiniteIterator` + encapsulated `CountUp` / `countUp(n)`. |
| **Phase 3a** | `#655` | `8067f44c2cd8` | Simultaneous capture-avoiding `TraitSubstPlan` / `substSelfAndMap` for trait default methods. |
| **Phase 3b** | `#658` | `f4892f46671e` | 7 lazy adapters (`Map`, `Filter`, `FilterMap`, `Take`, `Skip`, `Enumerate`, fused `Zip`) + 9 terminal consumers on `FiniteIterator`. |
| **Compiler Fixes** | `#664` | `845be4c6c329` | Associated-type `where` bounds (`overrideSubjTy`) + generic `&mut self` default trait method call matching. |
| **Phase 4a** | `#672` | `caba6b7b8621` | `freshenImplHeader` in `defaultTemplateCall` for allocator/const-size generic types. |
| **Phase 4b** | `#673` | `44182b69a862` | `ListIntoIter<T, a: Alloc>` (`List::intoIter()`) + 2-leg fused `Chain<A, B>` + `worker_pack_origins` RSS fix. |
| **Phases 5a–5d** | `#727` | `96d79b397`, `2ea49623a`, `e434f0a4a`, `0a71893e6b70` | 1-trait `FiniteIterator` compiler foundation (`Addr::getRefAt`, `Self` lifetimes, `NoRef`, shared-ref collapse, `throughOnly`), shared `Slice`/`List` iteration, text/windows/chunks/collection iterators, GAT `LendingFiniteIterator` + small-fn dead-loan pruning. |
| **Phase 6a** | `#768` | `c6b41923528f` | `IndexedIterator`, `IntoIterator`, `Iterable`, `Range`, `ArrayIter` (0 seed changes; `IndexedIterator for ListIntoIter<T, a>` narrowed to `T: Clone`). |
| **Phase 6b** | `#785` | `933b90005752` | First-class `low..high` `AstExpression::Range` + `@lang("range")`. |
| **Phase 7a** | `#821` | `7576260c460c` | Zero-alloc O(1) `listIsEmpty` + O(N) `listLen` replacing 61 `size(listItems/namesText(...))` calls across 17 `lib/elaborate/` files. |
| **Frontend IR Shrink** | `#846` | `a49e9c5de699` | Zero-clone streaming payload serializer (`streamAstFromRoots`), `Arena`/`System` lowering split (`LoweredMirText`), and `&mut St`/`LowSt` leaf helpers (`frontend.ll` `-534 KB` -> `+890 KB` total headroom under `56.9 MiB`). |

### Unmerged Branches (Backed Up on GitHub)

| Item | GitHub Branch | PR | Current Commit SHA | Base Commit | Status & Notes |
|---|---|---|---|---|---|
| **Phase 6c** (`MT-451`) | `handoff/mt/MT-451-phase6c-for-in` | `#790` | `8f02aa3e5e6167b3b452136646ab7abd67c06cc5` (`tersus.sha256` `907a2be1716b`) | `e88b9a2eeb94` | Unified trait-based `for` loops (`AstStatement::ForIn`, wire tag `328`, LangItems `37..41`, `WhileLetPlan` lowering, 102/102 cases in `tests/corpus/iteration.tests`). Lean Stage B certified on `e88b9a2eeb94` (`T1 == T2 & R1 == R2` `907a2be1716b`, `check_format.py` 18/18, `perf_guard lint` 0 anti-patterns, `check-ir` 4/4 `frontend` `56.5/56.9 MiB`, `check-alloc` 19/19, 645/645 focused corpus tests). All 15 Codex review threads resolved/fixed. |
| **Phase 7b** (`MT-548`) | `handoff/mt/MT-548-phase7b-compiler-iters` | `#824` | `02cdde40ad67b087cd57300393dcc9d22cb118bf` | `d9e60aeea45a` | Zero-alloc `AstListIter<'a>` across 78 read-only `listItems()` loops in `lib/elaborate/lower/{lower,lowerout,lowerexpr}.tersus` + 14 `HashMap`/`HashSet` direct-ref loops in `lib/mir/`. Stage A certified (9,148/9,148 corpus, matched-hardware A/B wall `-4.6%`, `fe_lower:validation` `-35.5K` allocs, 2/2 independent reviews PASS, Codex-clean). Only needs rebase + Stage B recertification onto latest `master`. |

## 3. Phase 6c (`MT-451` / PR `#790`) Review Status & Technical Notes

- **Wire & LangItem numbering on current `master` (`e88b9a2eeb94`):**
  - `AstStatement::ForIn` wire tag: **`328`** (`c = 41, k = 0`), right after `PatConstRange = 327`.
  - Five iterator `@lang` items in `lib/data/defs/defs.tersus`: tags **`37..41`** (`FiniteIterator`, `IndexedIterator`, `IntoIterator`, `Iterable`, `LendingFiniteIterator`), right after `LinearFuture = 35`, `LinearPoll = 36`.
- **Two-stage bootstrap required when cold-bootstrapping from `master`:**
  - `lib/std/iter/iter.tersus` adds 5 `@lang(...)` attributes that the pre-6c compiler rejects until `T0` knows tags `37..41`. Temporarily check out `master`'s `lib/std/iter/iter.tersus`, bootstrap `T0`, restore `iter.tersus`, then run `--check-fixpoints` (`T1 == T2 & R1 == R2`).
- **Resolved review findings (all incorporated):**
  - Scoped `$forCounter` keyed by full scoped `varName` (`patterns.tersus`).
  - Counting-loop bindings (`for i in lo..hi`, `for i, x in xs`) retained in `rw.bound` while element bindings stay body-scoped (`rewrite.tersus`).
  - `closureFreshenForInIdx` restricted to when `IndexedIterator` is in scope; Sequence-fallback two-variable loops preserve mutable `&mut` outer captures via local `$forCap` sync (`closures.tersus`).
  - `AstStatement::PackLoop` counter writes detected in `forInStmtsAssignVar` (`patterns.tersus`).
  - `peExpandStatement` in `lib/elaborate/preds.tersus` traverses `AstStatement::ForIn` (`source`, `vs`, `xs`).
  - Non-range single-variable `PatBind` routed through `scopeFlatPatternIn` (`checklocals.tersus`) and `st.consts` routed through `AstStatement::LetPattern` in `forInCheckSequenceOnVar` (`patterns.tersus`) so named `const` patterns are rejected as refutable.
- **Latest 2 P2 review findings (`PRRT_kwDOJixl5c7LCe18`, `PRRT_kwDOJixl5c7LCe1_` — fixed & certified in `8f02aa3e5e61` on `e88b9a2eeb94`):**
  1. `PRRT_kwDOJixl5c7LCe18` (`patterns.tersus` `forInRewriteIdxValidations`): recursively rewrite index references across all `AstValidation` variants (`ProofAssert`, `Assume`, `ProofBy`, `ProofIf`, `AssignProofVar`, `ProofCall`), respecting `Forall` and `AssignProofVar` shadowing.
  2. `PRRT_kwDOJixl5c7LCe1_` (`patterns.tersus` `forInStmtsAssignVar`): pass `hasIndexedIter: Bool` so an inner `IndexedIterator` loop (`for i, x in &xs {}`) shadowing an outer range counter `i` is recognized as body-local rather than a counter write, while Sequence-fallback counters remain rejected.

## 4. Next Steps When Resuming

1. **Land Phase 6c (`handoff/mt/MT-451-phase6c-for-in` / PR `#790`):**
   - Check latest commit on `handoff/mt/MT-451-phase6c-for-in`.
   - Rebase onto current `master` if `master` advanced past `e88b9a2eeb94`, run `T0 -> T1 == T2 & R1 == R2` (pinning `bootstrap/tersus.sha256`), verify `scripts/check_format.py`, `scripts/perf_guard.py lint --strict-base`, `check-ir` (4/4), `check-alloc` (19/19), and `tests/corpus/{iteration,control,closures,patterns,scoped_proofs}.tests`.
   - Re-check Codex / CI and merge.
2. **Land Phase 7b (`handoff/mt/MT-548-phase7b-compiler-iters` / PR `#824`):**
   - Rebase `handoff/mt/MT-548-phase7b-compiler-iters` onto `master` (note: `lib/elaborate/lower/lowerout.tersus` was touched by `#846`, so verify the `astListIter` loops in `lowerout.tersus` cleanly against `#846`'s `writeLoweredOutputLinesInCtx` split).
   - Certify `T1 == T2 & R1 == R2`, `check_format.py`, `perf_guard.py lint`/`check-ir`/`check-alloc`, and corpus/integration tests; merge.
3. **Future Follow-Up (Gated on Higher-Ranked Lifetime Bounds `for<'a>`):**
   - Add closure-taking `LendingFiniteIterator` consumers (`fold`, `forEach`, `any`, `all`, `find`) and adapters (`map`, `filter`, `filterMap`) parameterized over `for<'a> Fn(&mut self, Self::Item<'a>) -> ...`.
   - Optional `FiniteIterator -> LendingFiniteIterator` adapter wrapper and mutable collection iterators (`SliceMut::iterMut`, `HashMap::iterMut`) once disjointness/lending ergonomics settle.

## 5. Verification Commands Reference

Run from `tersus/`:

```sh
# Bootstrap fixpoint
./tersus bootstrap --parallel --check-fixpoints --emit-seed /tmp/tersus.ll
sha256sum /tmp/tersus.ll | awk '{print $1}' > bootstrap/tersus.sha256
TERSUS_SEED_FILE=/tmp/tersus.ll sh bootstrap/build.sh ./tersus.new

# Quality & performance gates
python3 scripts/check_format.py ./tersus.new origin/master
python3 scripts/perf_guard.py lint --base origin/master --strict-base
python3 scripts/perf_guard.py check-ir compiler.ll frontend.ll emitter.ll /tmp/tersus.ll
python3 scripts/perf_guard.py check-alloc ./tersus.new
./tersus.new validate-self

# Focused iteration & regression suites
./tersus.new test tests/corpus/iteration.tests tests/corpus/control.tests tests/corpus/closures.tests tests/corpus/patterns.tests tests/corpus/scoped_proofs.tests
```
