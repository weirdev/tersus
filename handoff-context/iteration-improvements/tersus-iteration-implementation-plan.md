# Tersus Iteration Implementation Plan

**Status:** Updated 2026-12-24 after `MT-184` (PR #664) merged and **Phase 5a** (`finite-iterator-phase5a`, `a4b466267c97`) passed 2/2 independent 3-round code reviews and was submitted to Merge Train Track 2.
- **Merged (7 PRs):** Phase 1 (`MT-156`, PR #643, merged `8d4239ae1b04`), Phase 2 (`MT-163`, PR #653, merged `348c444dd4b0`), Phase 3a (`MT-172`, PR #655, merged `8067f44c2cd8`), Phase 3b (`MT-177`, PR #658, merged `f4892f46671e`), Compiler Fixes (`MT-184`, PR #664, merged `845be4c6c329`), Phase 4a (`MT-189`, PR #672, merged `caba6b7b8621`), Phase 4b (`MT-193`, PR #673, merged `44182b69a862`). *(Note: Unlabeled `break`/`continue` already landed separately in `1b456e42`.)*
- **Merged (13 pre-fold PRs):** Phase 1 (`MT-156`, PR #643), Phase 2 (`MT-163`, PR #653), Phase 3a (`MT-172`, PR #655), Phase 3b (`MT-177`, PR #658), Compiler Fixes (`MT-184`, PR #664), Phase 4a (`MT-189`, PR #672), Phase 4b (`MT-193`, PR #673), **4-Commit Train-Car `MT-367` (PR #727, Phases 5a–5d, merged `0a71893e6b70`)**, **Phase 6a (`MT-421`, PR #768, 0-seed, merged `c6b41923528f`, 24/24 green)**, and **Phase 6b (`MT-442`, PR #785, `phase6b-range-expr`, rebase-merged to `master` as `933b90005752`, 22/22 green, `codex_state: clean`)**.
- **Phase 6c Queued & Unblocked (`MT-451`, `phase6c-for-in`, `415d269e9cf4`, `depends_on: MT-442` [met], 2/2 PASS):** Unified trait-based `for` loops (`AstStatement::ForIn`, wire tag `ForIn` = 327, 5 iterator `@lang` items tags 35–39, `WhileLetPlan` lowering over `Range`/`Iterable`/`IntoIterator`/`IndexedIterator`/`FiniteIterator`/`LendingFiniteIterator` + `Sequence` fallback, retiring parser `countingLoop`/`elementLoopBody`), `T2 == T3` `14d5f623bed1b5cd`, `compiler` peak RSS `3.84 GiB`, 19/19 `check-alloc` (`fe_elaborate:validation` dropped to `23.59M / 1319 MiB`), 4/4 `check-ir`, 8,173/8,173 16-shard corpus (`iteration.tests` 92/92) + integration suites green.
- **Plan Complete:** All Phases 1–6c of the Tersus iteration plan are implemented and either merged (Phases 1–5d) or Stage A certified and queued on the Merge Train (Phases 6a–6c).

---

## Guiding Principles & Resolved Decisions

1. **Phased design-confirm gate:** Present each phase's design and obtain explicit confirmation before implementing it.
2. **Rust-like 1-trait design (decided 2026-12-23):**
   - **One unified `FiniteIterator` trait** handles both owned iterators (`countUp`, `List::intoIter()`) and source-borrowing iterators (`Slice`/`List::iter()`, `Lines`, `Split`, `HashMap::iter()`, `HashSet::iter()`, `MultiMap::valuesIter()`), so all 17 default adapters and consumers (`map`, `filter`, `filterMap`, `take`, `skip`, `enumerate`, `zip`, `chain`, `fold`, `forEach`, `find`, `any`, `all`, `nth`, `last`, `count`, `collectList`) are defined once and compose freely across owned and borrowed pipelines.
   - **Idempotent shared-ref collapse (`&(&'a T) -> &'_ T`):** Because Tersus forbids nested references (`&&T`) at the surface syntax and MIR levels, shared reborrowing of a reference (`&Self::Item` in `filter`/`find` when `Self::Item = &'a T`) collapses idempotently to `&'_ T` (while `&mut (&T)` remains forbidden). Callers write `xs.iter().filter(fn(x: &Int) -> Bool => *x > 0)` with zero `**x` noise.
   - **One separate GAT `LendingFiniteIterator` trait** (`type Item<'a> where Self: 'a`) handles pull-tied loans from storage reused on the next step (reusable buffers, mutable element/window loans). Never conflate source `'a` borrows with pull `&'a mut self` loans, and never use lifetime-rebinding casts to extend a loan.
3. **Zero-overhead formal termination & zero validator TCB changes:** Every iterator exposes a ghost nonnegative `remainingBound(&self) -> Int` that strictly decreases on `Some` and equals `0` on `None`. No runtime fuel or counter overhead, and **no `lib/validation/` (TCB) changes** are needed for Phases 5–7. Diverging (`~`) implementations and closures are rejected from terminating callers.
4. **Preserve existing `for` semantics:** Existing `for x in xs` / `for i, x in xs` borrows the collection and retains counted-loop index facts; never silently consume or clone it.
5. **No implicit clones / explicit `NoRef`:** Zero-copy shared iteration requires no `T: Clone`. All boxed closure captures (`Closure`/`ClosureMut`/`ClosureOnce`/`SendClosureOnce`) enforce `NoRef` uniformly.
6. **Merge Train discipline:** Every PR is small, independently landable, locally certified (`T1 == T2` when compiler touched, `validate-self`, full 16-shard corpus, CI integration suite, `perf_guard` lint `--strict-base`/check-ir/check-alloc/matched-hardware A/B), and passes **2 independent subagent reviews** before `SUBMIT`.

---

## Completed & Queued Work (Phases 1–4)

| Phase | Branch | Merge Train | Status | Depends On | Seed Change | | Summary |
|---|---|---|---|---|---|---|
| **Phase 1** | `validator-implication-ergonomics` | **`MT-156`** (PR #643) | **MERGED** (`8d4239ae`) | — | Yes | | Zero-binder implication guard discovery, template-aware loop termination checks, canonical generic enum fallback + 0-ary `Ctor` soundness fix, `shrinks` reachability in `prune.tersus`, 27 `implication_proofs.tests`. |
| **Phase 2** | `finite-iterator-phase2` | **`MT-163`** (PR #653) | **MERGED** (`348c444d`) | `MT-156` (met) | No | | Opt-in `std::iter`: `FiniteIterator` trait + encapsulated `CountUp` (`pos()`/`end()` accessors) + `countUp(n)`, `examples/finite_iterator.tersus`, 18 `iteration.tests`. Zero `ghost before`/`affirm` workarounds in generic loops. |
| **Phase 3a** | `trait-self-capture-fix` | **`MT-172`** (PR #655) | **MERGED** (`8067f44c`) | — | Yes | | Simultaneous capture-avoiding `TraitSubstPlan` / `substSelfAndMap` across `lib/elaborate/{traits,implchecking,callableargs,proofs}.tersus` so default trait methods with `Fn(&mut self, Self::Item)` don't capture `Self::Item` as `F::Item`; +9 `default_trait_impls.tests`. |
| **Phase 3b** | `finite-iterator-phase3` | **`MT-177`** (PR #658) | **MERGED** (`f4892f46`) | `MT-172` (met) | No | | 7 lazy adapters (`Map`, `Filter`, `FilterMap`, `Take`, `Skip`, `Enumerate`, fused `Zip`) + 9 terminal consumers (`fold`, `forEach`, `find`, `any`, `all`, `nth`, `last`, `count`, `collectList`) as default methods directly on `trait FiniteIterator` (zero prelude collision), progress postconditions on `&mut self` consumers, 31 `iteration.tests`. |
| **Fixes** | `impl-where-and-mut-default-fixes` | **`MT-184`** (PR #664) | **MERGED** (`845be4c6`) | — | Yes | | (1) Thread real `overrideSubjTy` (canonicalizing bare `Named("Self") -> Param("Self")`) through `boundsWithEqsFor` in `traits.tersus` (unblocking `where J: Tr<Item = Self::Item>` for `Chain`); (2) strip one outer ref in `MirCopies::matchCallTypes` for non-caller-borrowed ref args to non-stub borrowed params + dual-ref peel in `matchBindingsSpan` (fixing generic calls to `&mut self` default trait methods). |
| **Phase 4a** | `default-method-freshen-impl-header` | **`MT-189`** (PR #672) | **MERGED** (`caba6b7b`) | — | Yes | | Replace `defaultTemplateCall`'s hand-rolled freshener with `freshenImplHeader` (unblocking default trait methods on `a: Alloc` / `N`-parameterized types like `ListIntoIter<T, a: Alloc>`), close `SizeVar` escape in `unknownIn`, default unresolved `RegionVar`s to `activeContextRegion` in `templateCallSeeded`. |
| **Phase 4b** | `finite-iterator-phase4` | **`MT-193`** (PR #673) | **MERGED** (`44182b69`) | `MT-189` (met) | No | | `ListIntoIter<T, a: Alloc>` + `List::intoIter()` in `std::slice` (backed by minimal `ListRaw`/`listIntoRaw`/`sliceFromRaw` in `std::core::storage`, 3-region `Block` invariant, O(1) `Addr::take` forward `next`, read-only `pos`/`len`/`remaining`/`asSlice`, exact-once `Drop`), 2-leg fused `Chain<A, B>`, generic `everyOtherWithNth`, 36 `iteration.tests`, and in-place `worker_pack_origins.tersus` RSS fix (`4.52 -> 3.70 GiB`). |
| **Phase 5a** | `finite-iterator-phase5a` | **`MT-254`** | Track 2 queued (2/2 PASS) | — | Yes | | `Addr::getRefAt` + `sliceGetRef`, `Self`-carried associated lifetimes + boxed-closure `NoRef`/post-mono enforcement, strict `Fn`-trait shared-ref collapse + `collapseBorrowLocalTypes`, parametric/field-selective read-only `fromthrough`/`throughOnly` across `lower`/`MirMoves`/`mono`/`MirOwnership` (zero `lib/validation/` edits), 32 `phase5a_iter_foundation.tests`. |
| **Phase 5b** | `finite-iterator-phase5b` | **`MT-263`** | Track 2 queued (2/2 PASS) | `MT-254` | No | | `impl<'a, T> FiniteIterator for Iter<'a, T>` in opt-in `std::iter` (zero prelude overhead), `collectList` via `listPush` (supports `List<&'a T>`), `Iter::advance`/`peekRef`, zero-`Clone` `Slice::{getRef,firstRef,lastRef,same,startsWith,endsWith,contains}`, explicit-lifetime `List::{iter,asSlice}<'a>` & `listAsSlice<'a, T>`, +7 `iteration.tests` & 3 updated `phase7_views.tests`. |
| **Phase 5c** | `finite-iterator-phase5c` | **`MT-291`** | Track 2 queued (2/2 PASS) | `MT-263` | Yes | | `Str::{findStr,splitOnce,rsplitOnce}` + `String::{startsWith,endsWith,findStr,contains}` delegation (net lean prelude, 19/19 `check-alloc` OK with zero `perf_budgets.json` edits), `HashMap::entrySlice<'a>`, `HashSet::keySlice<'a>`, `MultiMap::{valueRefAt<'a>,valuesIter<'a>}`, and 10 opt-in `std::iter` `FiniteIterator` impls (`LinesIter`/`linesIter`, `SplitByteIter`/`splitByte`, `SplitStrIter`/`splitStr`, `Windows`/`windows`, `Chunks`/`chunks`, `HashMap{Iter,KeysIter,ValuesIter}`/`map{Iter,Keys,Values}`, `HashSetIter`/`setIter`, `MultiMapValuesIter`/`multiMapValues`), +11 `iteration.tests` (54/54). |
| **Phase 5d** | `lending-finite-iterator-phase5d` | **`MT-320`** | Track 2 queued (2/2 PASS) | None | Yes | | Opt-in GAT `trait LendingFiniteIterator` (`Item<'a> where Self: 'a`, `remainingBound`, `next<'a>`, closure-free `count`, `advanceBy`, `nth` with shrinking postconditions) in `std::iter` + `MirMoves::pruneDeadMoveState` small-function (`<= 48` entries) dead-loan pruning fix (`lib/mir/moves/engine.tersus`) so lending-iterator loops never hit false-positive back-edge borrow errors; +7 `iteration.tests` (reusable-buffer cursor, `BufView<'a>`, default methods, generic callers, 3 non-vacuous `check-fail` tests). |

---

## Phase 5 — Source-Borrowing Traversal (1-Trait `FiniteIterator`) & Separate `LendingFiniteIterator`

Split into **4 independently landable PRs** (1 compiler PR + 3 zero-seed stdlib PRs), reconciled against all adversarial review findings.

### Phase 5a (Compiler PR — Certified & Queued as `MT-254`, `a4b466267c97`): 1-Trait Compiler Foundation

**Goal:** Enable source-borrowing iterators (`type Item = &'a T`, `type Item = Str<'a>`, `type Item = (&'a K, &'a V)`) directly on the single `FiniteIterator` trait with nonzero subslice reads, sound closure/NoRef gating, idempotent `&(&'a T)` collapse, and parametric field-selective `throughOnly` borrow projection — with **zero validator TCB changes** and zero new surface syntax.

#### 1. `Addr::getRefAt` + `sliceGetRef` (Zero-`Clone` Subslice Element Reads)
- **Lifetime-preserving scheme (fixes P1-2):** Use existing `btRefLt` (`lib/elaborate/builtintable.tersus:335`) so `Addr::getRefAt` has scheme:
  ```tersus
  fnScheme([btAddr(btT()), Type::TInt, btRefLt(btBlock(btT()))], btRefLt(btT()))
  ```
  taking `b: &'a Block<T>` (`s.blk` directly, without `*s.blk`) and returning `&'a T` via the standard outer-lifetime solver.
- **Contract `cAddrGetRefAt()`:** Preconditions match `cAddrGetAt` on `*b` (`addrBase(p) = base(*b)`, `addrIdx(p) >= 0`, `i >= 0`, `addrIdx(p) + i < cap(*b)`, `filled(*b, addrIdx(p) + i) = true`, `frac(*b) > 0`); postcondition `*return === at(*b, addrIdx(p) + i)`. Verified against `Slice<'a, T>` invariant (`lib/std/core/types.tersus:54-65`); empty `cap == 0` and one-past-end subslices are unreachable under `i >= 0 && i < s.len`.
- **Complete compiler touchpoints (zero `lib/validation/` TCB edits):**
  - `lib/data/intrinsics/intrinsics.tersus`: `MirIntrinsic::AddrGetRefAt` (`"addrGetRefAt"`, including `isPureIntrinsic` at `:1061`), `AstPrim::AddrGetRefAt` (`"AddrGetRefAt"`, params `["p", "i", "b"]`).
  - `lib/elaborate/builtintable.tersus`: register `Addr::getRefAt` + `cAddrGetRefAt()`.
  - `lib/elaborate/refs.tersus:300,635`: handle `AddrGetRefAt` alongside `AddrGetRef` in `expressionPlaces` & `exprOriginCandidates` so `sliceGetRef`'s `from s` check passes.
  - `lib/mir/encode/{notes,pointersteps,scalarblocks,specs}.tersus`: encode `AddrGetRefAt` — including **`pointerOperationSymbol` (`pointersteps.tersus:38-44`)** and both `scalarblocks.tersus:1845,1892` sites — with `*return === at(*b, addrIdx(p) + i)`.
  - `lib/mir/moves/{engine,operands}.tersus`: handle `addrGetRefAt` at `engine.tersus:1113,1540,1955`, **using `loansOfState(st1, bl)` at `:1113` (like `dynSharedWitnessNew` at `:1133-1145`, preserving `st1.extraLoans[bl]` so multi-origin `if c { xs.asSlice() } else { ys.asSlice() }` never drops `ys`'s loan)** and pushing `bl` in `assignParentsVal` (`:1540`) when `isReferenceLocal(fnInfo, bl)` (like `cellBorrow` at `:1552`).
  - `lib/mir/ownership/{analysis,common,rewrite}.tersus`: handle `AddrGetRefAt` alongside `AddrGetRef` (including `viewOwnersAll` at `rewrite.tersus:1479`).
  - `lib/mir/opt/copies.tersus:136`: include `AddrGetRefAt` in the copy-propagation barrier list.
  - `lib/mir/verify/intrinsics.tersus:148`: check `d is Type::TRef` (tightening `AddrGetRef`/`AddrGetRefAt` destination check).
  - `lib/mir/emit/{functions,operations}.tersus`: emit pointer GEP (`addr + i`) identically to `addrGetRef`.
  - `lib/std/core/storage.tersus`: add `fn sliceGetRef<'a, T>(s: Slice<'a, T>, i: Int) -> &'a T from s [{ affirm i >= 0; affirm i < s.len; }] [{ affirm *return === at(*s.blk, addrIdx(s.addr) + i); }] { return Addr::getRefAt(s.addr, i, s.blk); };` (**no `@model(sliceGetRef)`** — avoids unknown `ModelKind` error in `wire.tersus:253` while exposing full physical postconditions).

#### 2. `Self`-Carried Lifetimes in Associated Types + Closure UAF & `NoRef` Soundness Fixes
- **Allow `Self` lifetimes in `assocTypeBorrowError`:** Update `lib/elaborate/traits.tersus:8389-8415` (impl assoc types) and `:8629-8654` (default assoc types, using `collectLifetimesInTy(&st, selfType, ...)`): when `Self` carries declared lifetime parameters (`size(&selfLNs) > 0`), set `hasImplLtScope = true` and populate `allowedImplLts` with `selfLNs`. Anonymous `'_` (`type Item = &Int;`) and undeclared lifetimes remain strictly rejected.
- **Close boxed-closure UAF (fixes P0-2):**
  - In `lib/mir/moves/moves.tersus:411`, enforce `if intListHas(&fnInfo.borrowed, capLocal) || mayHoldReference(mp, capTy)` for **all** boxed closure modes (`Closure`, `ClosureMut`, `ClosureOnce`, `SendClosureOnce`), not only `if sendBox` (verified 0 corpus regressions; also trigger the post-mono recheck at `moves.tersus:828` for any `packclosure` in mono templates).
  - In `lib/elaborate/calls.tersus:994`, require `implementsNoRef` instead of `holdsRef` for boxed closure capture environments.
- **Fix `implementsNoRefIn` for `TyKind::Proj` and `TyKind::Float` (fixes P0-4 / P1-3 / P1-4):** In `lib/elaborate/traits.tersus:6091-6182`, add `|| x.kind = TyKind::Float` at `:6096` (so float captures and `F64` iterators pass `NoRef`), and add a `TyKind::Proj` branch that calls `normalizeTy` (recursing if reduced) and, for irreducible projections, checks `st.defChecking && st.impls.contains(StrPair { a: tname.asStr(), b: projOwnerKey(&st, t).asStr() })` (and `st.activeBounds`).
- **Normalize & fix `mayHoldRef` in `refGo` (fixes P1-4):** In `lib/elaborate/core.tersus:1945-1968`, normalize `TyKind::Proj` when `st.hasProjections` and recurse if reduced. For irreducible `TyKind::Proj`, when `unknownCanHoldRef = true` (`mayHoldRef`), recurse on `pArgs18[0]` (`Self`) via `refGo(st, pArgs18[0], true)` so `loopNeedsRefFixpoint` (`check.tersus:2244-2278`) stays sound on generic loops holding `Self::Item`; keep `holdsRef` (`unknownCanHoldRef = false`) returning `false` on unnormalized projections whose `Item` might be `Int`.

#### 3. Idempotent Shared-Ref Collapse `&(&'a T) -> &'_ T` (Fixes P0-1)
- **Rule:** Reborrowing a shared or mutable reference via shared `&` collapses idempotently (`TyKind::Ref(TyKind::Ref(T, _), outerLt) -> TyKind::Ref(T, outerLt)` and `TyKind::Ref(TyKind::MutRef(T, _), outerLt) -> TyKind::Ref(T, outerLt)`), matching `MirEmit`'s existing `placeAddress` single-indirection representation (`values.tersus:857-866`) and eliminating the `**x` segfault. Mutable `&mut (&T)` and `&mut (&mut T)` remain strictly rejected.
- **Touchpoints (covering both elaboration and MIR projection normalization):**
  - `lib/elaborate/state.tersus:2274-2306, 3675-3696` (`zonk` / `zonkChanges` and `normalizeTyGoIn`),
  - `lib/elaborate/builtins.tersus` (`substituteIn`) and `lib/elaborate/traits.tersus:441-560` (`substSelfAndMap`),
  - `lib/elaborate/core.tersus:1528` (`checkType` — reject any residual nested `MutRef(Ref|MutRef)` or uncollapsed `Ref(Ref|MutRef)`),
  - `lib/mir/full/full.tersus:870-1073` (`normalizeProjTypeWithSys` and `assocSubstTokens` — collapses `ref (ref|lref|mutref|lmutref)` when `ref proj ... Item 0` expands!),
  - `lib/mir/copies/types.tersus:249-255` (`substituteTypeInto`) & `lib/mir/copies/calls.tersus:457-464` (`substSpecAtom` — collapsing outer `"&"` over both `"&..."` and `"&mut ..."` into `"&T"`).

#### 4. Parametric, Field-Selective, Read-Only `throughOnly` Projection (Fixes P0-3, P1-1, P2-1 + Review #3 P0-1/P0-2/P1-1/P1-2/P1-3)
- **Parametric derivation during generic elaboration (`lib/elaborate/check.tersus:2792-2910` `refResultFrom`):**
  - Add a **dedicated `!isRefResult && mayHoldRef(st, rty)` branch** in `refResultFrom` emitting `fromthrough` **separately from `specFrom`** (never adding `self` to `specFrom` on generic `Option<Self::Item>`, so `CountUp` never acquires spurious loans at `engine.tersus:2952`).
  - Plumb `fromthrough` (with optional field selectors) onto **both** the `spec` row (`full/read.tersus:144`, `full/write.tersus:324`, `encode/wire.tersus:1421`, read by `MirMoves`) **and** as an optional trailer on the `fn` header through `MirErase` / `MirReader` / `MirWriter` (`erase.tersus:1056`, `reader.tersus:1189-1203`, read by `MirOwnership` on erased MIR1).
  - Classify a `&`/`&mut` parameter `p` as `throughOnly` when:
    1. Neither `rty` nor `p`'s inner type contains a concrete `MutRef` (allowing bare `TyKind::Param` in generic adapters; post-mono `MirMoves` enforces the exact `&mut` gate below).
    2. `rty` `mayHoldRef` via either (a) a named lifetime `'a` carried in `p`'s **inner** referent type (and NOT on `p`'s outer `&`/`&mut`), **or** (b) a generic projection/type-param (`Self::Item`, `I::Item`) whose lifetimes are not tied to `p`'s outer `&'a`/`&'a mut` (verifying `LendingFiniteIterator::next<'a>(self: &'a mut Self) -> Option<Self::Item<'a>>` gets `throughOnly = false`).
    3. **Field selection (`throughFields`):** For multi-lifetime concrete structs (`SplitStrIter<'a, 'b> { src: Str<'a>, sep: Str<'b> }`), record only fields carrying `rty`'s lifetime (`["src"]`). For generic structs, match type/lifetime params occurring in `rty` against field types only when excluded fields cannot contribute to `rty` (`Filter<I, P>` where `P` returns `Bool`/`NoRef` -> `["src"]`; `Zip<A, B>` / `Chain<A, B>` -> `["a", "b"]`; `Map<I, F>` -> `[]` (all fields), since `F` can return a ref captured in `F`).
- **`MirMoves` call-site handling (`lib/mir/moves/domain.tersus:1086`, `engine.tersus:2983-2991, 3292-3363`):**
  - Factor a shared helper used identically in **both** the `!needPreSt` fast path (`engine.tersus:3296-3335`) and the slow path (`engine.tersus:3341-3363`).
  - Gate `throughOnly` post-mono on `cachedMayHoldRef(resultType) && !cachedMayHoldUpdate(resultType) && !projectedFieldsHoldMutRef(mp, argInnerTy, throughFields)` **before** building `declared`/`sources` (suppressing `defaultSources` when `throughOnly` covers the return — cleanly keeping `CountUp` untouched, keeping `Filter<Iter<'a, T>, &mut counter>` working, and disallowing `Take<BadMut<'a>>`).
  - When `s.throughOnly` is true for argument local `l`:
    - If `st.loans[l]` exists with `place = Place { root: owner, steps }`:
      - Do **not** push `Place(owner)`.
      - If `steps` has a leading `SField(_, f)` (or `STupleIndex(i)`): use `fieldLoansLookup(st, owner, f)` **only when `fieldLoansHas(st, owner, f)` is true**; otherwise fall back to `st.extraLoans[owner]` (or `[incomingRoot()]` if `owner` is a parameter — preventing empty-loan drops on `&mut` parameters whose `refFieldNamesUncached` returns `[]` at `base.tersus:2426`).
      - Else if `s.throughFields` is nonempty: for each `f in s.throughFields`, use `fieldLoansLookup(st, owner, f)` when present (falling back to `st.extraLoans[owner]` / `[incomingRoot()]`).
      - Else project `st.extraLoans[owner]` + `st.fieldLoans[owner]` (fallback `[incomingRoot()]` if `owner` is a parameter).
    - If `st.loans[l]` is absent (caller passed its own `&mut` parameter `l` directly): project `st.extraLoans[l]` + `st.fieldLoans[l]` (fallback `[incomingRoot()]`), never `mayPlacesOf(st, l)`.
  - In `callApplyResultState` (`engine.tersus:2983-2991`), omit `throughOnly` arguments from `srcParents` (or substitute `st.parents[owner]`).
- **`MirMoves` callee-body check (`engine.tersus:3507`):** Under the same post-mono `!projectedFieldsHoldMutRef` gate, verify every returned loan from a `throughOnly` parameter `p` originates from an inner reference field (`TRef` step) or `incomingRoot()`, never a direct non-reference field of `p` (e.g. `&(*self).pos`).
- **`MirOwnership` consistency (fixes P2-1):** Update `loanTerminator` (`lib/mir/ownership/analysis.tersus:388`) and `viewOwnersAll` (`lib/mir/ownership/rewrite.tersus:1499-1507`) to read the erased `fn` header's `fromthrough` trailer, excluding `Key(it)` and following only `it`'s carried `refs`.

#### Phase 5a Test Plan (New Corpus Cases)
- **Positive:**
  - `sliceGetRef` on full slice, nonzero subslice (`s.sub(1, 3)`), and multi-origin `if c { xs.asSlice() } else { ys.asSlice() }` of non-`Clone` `List<Box<Int>>` + static element-identity proof.
  - Single-trait `FiniteIterator` fixtures with `type Item = &'a T` and `type Item = Str<'a>` holding two yielded items `o1`/`o2` live simultaneously across `it.next()`, even after `it` is dropped, AND across generic adapters (`take`, `filter`, `map`, `find`, `last`) and `&mut` parameter forwarding.
  - `xs.iter().filter(fn(x: &Int) -> Bool => *x > 0)` and `find` exercising `&(&'a Int) -> &'_ Int` collapse without segfault, plus `F64` boxed closure + `NoRef` regression test.
  - Multi-lifetime `SplitStr`-shaped fixture proving delimiter `'b` can be dropped while yielded `Str<'a>` is still live.
  - Drop+ref item (`Pair<'a> { r: &'a Int, b: Box<Int> }`) peeked across `it.next()` on a `Drop`-carrying iterator (verifying `MirOwnership`).
- **Negative (`check-fail`):**
  - Anonymous `type Item = &Int` and undeclared `'b` rejected.
  - Boxed closure (`Closure`/`ClosureMut`/`ClosureOnce`) capturing `I::Item` rejected (UAF regression test).
  - Mutating `ys` while `r = sliceGetRef(if c { xs.asSlice() } else { ys.asSlice() }, 0)` is live rejected (multi-origin `extraLoans` regression test).
  - Returning `&(*self).pos` as `&'a Int` rejected.
  - Mutating or dropping backing `List`/`String` while `o1` or `o2` is live rejected (including through nested `Take<Iter<'a, Int>>` passed as `&mut` param).
  - `throughOnly` never unlocks `&'a mut T`-yielding cursor or `Take<BadMut<'a>>` (aliasing `&mut` rejected).
  - Pull-tied `&'a mut self` loan (`LendingFiniteIterator`) still rejects a second `it.next()` while `o1` is live.
- **Verification:** `T1 == T2`, `R1 == R2 == R0`, `validate-self`, 16/16 corpus, 30/30 CI integration, `perf_guard` lint `--strict-base` / check-ir / check-alloc / matched-hardware A/B, 2 independent reviews.

---

### Phase 5b (Stdlib PR, 0 Seed Changes — Certified & Queued as `MT-263`, `4475ead25e4f`): Shared `Slice` & `List` Iteration on `FiniteIterator`
- **Depends on:** Phase 5a + `MT-193`.
- **Changes (`lib/std/slice/slice.tersus`, `lib/std/iter/iter.tersus`, `tests/corpus/phase7_views.tests`):**
  - **Upgrade `std::slice::Iter<'a, T>` in place (fixes P1-1 — no duplicate `SliceIter` type or inherent/trait ambiguity):**
    - Implement `impl<'a, T: 'a> FiniteIterator for Iter<'a, T>` with `type Item = &'a T;`, exact `remainingBound = slice.len - pos`, exact-size `next` postconditions.
    - Remove inherent `Iter::next` (eliminating ambiguity with `FiniteIterator::next`), rename inherent `Iter::skip(&mut self, n) -> Int` to `advance(&mut self, n) -> Int` (eliminating ambiguity with `FiniteIterator::skip`), add `peekRef(&self) -> Option<&'a T>`, and update the 6 existing test sites in `tests/corpus/phase7_views.tests`.
  - **Drop unnecessary `T: Clone` on `Slice` (`lib/std/slice/slice.tersus:311-410`):**
    - Add zero-`Clone` `Slice::getRef`, `Slice::firstRef`, `Slice::lastRef` in `impl<'a, T> Slice<'a, T>`.
    - Move `same`, `startsWith`, `endsWith`, `contains` to `impl<'a, T: Eq> Slice<'a, T>` using `Eq::eq(sliceGetRef(self, i), sliceGetRef(other, i))` (no `T: Clone`, no `*` move on non-`Copy` `T`, tested on `List<Box<Int>>`). Keep `T: Clone` only on owned-return methods (`get`, `first`, `last`, `toList`).
  - **Import graph & prelude budget check:** `std::prelude -> std::slice -> std::iter -> std::core` is acyclic (`lib/std/package.tersus` sets `noPrelude = true`, provided `std::iter` never imports `std::slice`/`std::string`/`std::map`/`std::set`/`std::prelude`), but pulls `std::iter` into prelude-loaded compilations — verify `perf_guard.py check-alloc` against `bootstrap/perf_budgets.json`.
  - **Explicit `<'a>` constructors (fixes P2-3):** Add `List::iter<'a>(self: &'a Self) -> Iter<'a, T> from self` and keep `Slice::iter(self) -> Iter<'a, T> from self`.
  - **`FiniteIterator::collectList`:** Add `where Self::Item: NoRef` (now working via Phase 5a's `implementsNoRefIn` fix) — or switch its body from `out.push(v)` (`listPushMut`/`mem::replace`) to `out = listPush(out, v)` if collecting `List<&'a T>` is desired; verify clean behavior for both `xs.iter().map(fn(x: &Int) -> Int => *x * 2).collectList()` and `xs.iter().collectList()`.
- **Tests:** Non-`Clone` `List<Box<Int>>` shared iteration via `xs.iter()`, nonzero subslices, holding two `&'a T` items across `it.next()`, `xs.iter().filter(...).find(...)`, `xs.iter().last()`, mixed borrowed + owned pipeline (`xs.iter().filter(...).map(fn(x: &Int) -> Int => *x * 2).chain(ys.intoIter()).collectList()`), negative mutation-while-borrowed test.

---

### Phase 5c (Stdlib PR — Certified & Queued as `MT-291`, `edb66c56596d`): Text, Windows/Chunks & Collection Iterators on `FiniteIterator`
- **Depends on:** Phase 5b.
- **Text & Slice Views (`lib/std/string/string.tersus`, `lib/std/slice/slice.tersus`, `lib/std/iter/iter.tersus`):**
  - Add `Str::findStr` + `splitOnce` / `rsplitOnce` (`sep.bytes.len > 0` precondition).
  - Add embedded-source `LinesIter<'a>` (`s.asStr().linesIter()`), `SplitByteIter<'a>` (`s.asStr().splitByte(sep)`), and `SplitStrIter<'a, 'b>` (`s.asStr().splitStr(sep)`, `sep.bytes.len > 0`, distinct source `'a` vs delimiter `'b`) — **using `done: Bool` instead of `pos = n + 1` sentinel** (fixes P2-1 `I64::MAX` overflow). Keep existing stateless `Lines`/`Split` cursors intact.
  - Lock down edge cases in tests: `LinesIter` (`""` -> 0, `"\n"`/`"\r\n"` -> `[""]`, `"a\nb\n"` -> `["a", "b"]`, `"a\rb"` -> `["a\rb"]`), `Split*` (`""` -> `[""]`, `","` -> `["", ""]`, `"x,"` -> `["x", ""]`).
  - Add `Slice::windows(w)` (`w > 0`, guard `slice.len < w` in `remainingBound`) and `Slice::chunks(n)` (`n > 0`, `remainingBound = slice.len - pos`, `step = min(rem, n)` — fixes P2-2 overflow & avoids ceiling division).
- **Collections (`lib/std/map/map.tersus`, `lib/std/set/set.tersus`, `lib/std/multimap/multimap.tersus`, `lib/std/iter/iter.tersus`):**
  - Zero-allocation shared iterators over existing dense storage (preserving current traversal order, zero temporary lists, no key mutation, explicit `<'a>` on constructors), all implementing **`FiniteIterator`**:
    - `HashMap::iter<'a>(&'a self)` (`(&'a K, &'a V)` — verify `TupleIndex` `extraLoans` extraction in tests), `HashMap::keysIter<'a>(&'a self)` (`&'a K`), `HashMap::valuesIter<'a>(&'a self)` (`&'a V`) (**avoids P1-2 collision with existing `HashMap::keys()` / `values()` returning `List` across 25 call sites**).
    - `HashSet::iter<'a>(&'a self)` (`&'a K`).
    - **`MultiMap` acyclicity invariant (fixes P1-3):** Add `invariant [{ affirm size(next) = size(values); affirm forall j in 0..size(next): get(next, j) < j; }]` + 1-line `if prev >= pos { prev = 0 - 1; };` guard in `MultiMap::insert` (re-verifying `validate-self` since `lib/validation/` uses `MultiMap`), enabling zero-counter `MultiMap::valuesIter<'a>(self: &'a Self, k: &K) -> MultiMapValuesIter<'a, V> from self` with `remainingBound = if self.cur < 0 { 0 } else { self.cur + 1 }` (and dropping the runtime `steps < limit` counter in `valuesOf`).

---

### Phase 5d (Stdlib + `MirMoves` Fix — Certified & Queued as `MT-320`, `670269a7809d`): Separate GAT `LendingFiniteIterator`
- **Depends on:** Phase 5b (or independent on `MT-177`).
- **Scope (fixes P0-3 — no unexpressible HRTB consumers):**
  - Add `trait LendingFiniteIterator` in `lib/std/iter/iter.tersus`:
    ```tersus
    trait LendingFiniteIterator {
        type Item<'a> where Self: 'a;
        ghost fn remainingBound(self: &Self) -> Int [{ }] [{ affirm return >= 0; }];
        fn next<'a>(self: &'a mut Self) -> Option<Self::Item<'a>> writes(self) from self [{ }] [{
            affirm return is Option::Some => LendingFiniteIterator::remainingBound(*self) < old(LendingFiniteIterator::remainingBound(*self));
            affirm return is Option::None => LendingFiniteIterator::remainingBound(*self) = 0;
        }];
    };
    ```
  - Add closure-free `count(&mut self) -> Int` default method. **Defer** closure-taking lending consumers (`fold`/`forEach`/`any`/`all`) until higher-ranked lifetime bounds (`for<'a>`) are designed as their own compiler feature.
- **Tests:** Reusable-buffer cursor fixture consumed in a `while true shrinks LendingFiniteIterator::remainingBound(it)` loop (explicitly including a small `< 48`-locals function to test `pruneDeadMoveState` loan cleanup across the loop back-edge!), plus **negative `check-fail` tests** proving a retained loan blocks the next `it.next()` and cannot be collected into a `List`.

---

## Later Phases (Not Yet Presented or Approved)

*(Previous Phase 6 — unlabeled `break`/`continue` — is already landed in `1b456e42`.)*

### Phase 6 — Unified Trait-Based `for` Loops (Approved Design: 6a → 6b → 6c)

- **Phase 6a (Core Iterator Traits, `IndexedIterator` & `Range`):**
  - Split core iterator traits (`FiniteIterator`, `IndexedIterator: FiniteIterator`, `LendingFiniteIterator`, `IntoIterator`) + `Range { start, end }` (`Copy`/`Clone`/`Eq`) / `RangeIter { start, end, cur }` (clamping empty `lo > hi` to `end = lo`) / `ArrayIter<'a, T, N>` into minimal `lib/std/core/iter.tersus` (re-exported by `std::prelude` and `std::iter`), keeping heavy adapters/collection iterators in opt-in `lib/std/iter/iter.tersus` (zero prelude bloat).
  - `IndexedIterator` contract: `startIndex`, `endIndex`, `currentIndex` (`endIndex - currentIndex = remainingBound`), `itemAt(i)`, runtime `start`/`end`/`index`/`len`/`remaining`, and exact `step(&mut self) -> Option<Self::Item>` (avoiding `Option<(Int, &'a T)>` tuple-of-refs).
  - Implement `IndexedIterator` for `RangeIter`, `Iter<'a, T>`, `ListIntoIter<T>`, `ArrayIter<'a, T, N>`, plus `std::iter` indexed adapters (`HashMap*Iter`, `HashSetIter`, `Windows`, `Enumerate`/`Map`/`Take` over `IndexedIterator`); implement `IntoIterator` for `Range`, `List<T>`, `&'a List<T>`, `Slice<'a, T>`, `&'a Slice<'a, T>`, `&'a Array<T, N>`.
- **Phase 6b (First-Class `low..high` Range Expression):**
  - Parse `low..high` as `AstExpression::Range` (disambiguated from `..base` struct updates and `..` sequence/range patterns), lowering to `Range::new(low, high)` (`IndexedIterator`).
- **Phase 6c (Unified Trait-Based `for` Loops via `WhileLetPlan`):**
  - Remove parser-level `countingLoop` and `elementLoopBody`; emit `AstStatement::ForIn` (+0 B `AstNode` ABI delta), keeping only compile-time heterogeneous `packLoop` in the parser.
  - Dispatch all `for` loops through `IntoIterator` → `IndexedIterator` (supporting both `for PAT in src` and `for idx, PAT in src` with `startIndex <= idx < endIndex` and `item === itemAt($it, idx)`), `FiniteIterator`, and `LendingFiniteIterator`, lowering uniformly onto `WhileLetPlan` (`e4464aa4`, zero validator TCB changes, irrefutable pattern check, full `break`/`continue`/`Drop`/`async` support).
  - Pure Rust binding semantics (`for x in xs` → owned `T`, `for x in &xs` → `&'a T`, updating affected compiler/corpus call sites per `AGENTS.md` alpha policy; migrate the 3 `--no-prelude` `lib/std/sys/` range loops).

### Phase 7 — Measured Compiler Adoption
- **Quick win first (P3-1):** Before touching the **550 `listItems` call sites** across 30 files in `lib/elaborate/` (many of which mutate `&mut st.nodes` inside the loop and still need snapshots), replace the 15+ `size(listItems(&st.nodes, id)) > 0` / `= 0` checks with an O(1), zero-alloc `listIsEmpty(nodes, id) -> Bool`.
- **Selective read-only adoption:** Measure hot read-only loops (`lowerout`, `loweriface`, `records`, `refs`) with `AstListIter` (owned `Int` node IDs) and `TokenCursor` / operand/tuple spans in `lib/data/codec/codec.tersus` and `lib/mir/{encode/analysis,reachability/prune,moves/base}.tersus`. Adopt **only** where matched-hardware `perf_guard.py ab` (`workers=4`) proves neutral-or-better wall time, allocations, peak RSS, IR size, and proof ergonomics.

---

## Explicit Non-Goals (Out of Scope)

- Implementing higher-ranked lifetime bounds (`for<'a>`) themselves — tracked in a separate compiler session (see Follow-Up below for the iteration additions gated on them).
- Mutable collection iterators (`SliceMut::iterMut`, `HashMap::iterMut`) — deferred until disjointness proofs or lending ergonomics settle.
- `DoubleEndedIterator` (`nextBack`), `FromIterator`, `IntoIterator` — deferred until Phase 6 (`for` desugaring) confirms the exact trait shape.
- Retiring `std::prelude`'s eager `map`/`filter`/`fold`/`any`/`all`/`find` free functions — independent cleanup, not a dependency.
- Non-iteration Phases 0–12 adoption items — remain in the separate Phases 0-12 adoption plan.

---

## Follow-Up (After Higher-Ranked Lifetime Bounds `for<'a>` Land)

Once `for<'a>` higher-ranked lifetime bounds are implemented in a separate compiler session, revisit `std::iter::LendingFiniteIterator` to add the closure-taking surface deferred from Phase 5d:
- **Closure-taking `LendingFiniteIterator` consumers:** `fold`, `forEach`, `any`, `all`, and `find` parameterized over `for<'a> Fn(&mut self, Self::Item<'a>) -> ...`.
- **Closure-taking lending adapters (as needed):** `map` / `filter` / `filterMap` over `LendingFiniteIterator` (preserving `remainingBound` shrinking).
- **Optional interop:** `FiniteIterator -> LendingFiniteIterator` adapter wrapper and `for`-loop desugaring for `LendingFiniteIterator` (where the loop body drops each lent item before the next `next()`).
