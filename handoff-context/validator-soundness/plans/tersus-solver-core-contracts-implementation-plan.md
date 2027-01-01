# Tersus Solver-Core Contracts Implementation Plan (Rev 2 — Adversarial-Review Hardened)

## 1. Goal

Remove the accidental `penv.readers` over-tainting introduced by Phase 6 (`a99f0d76`), where every logical Tersus function that constructs or mutates a `List`, `Box`, `String`, `HashMap`, `HashSet`, or `BitSet` gets tagged with a fresh call-site literal (`maybeTagReaderCall`) on every body call even though logical mode abstracts `@model(...)` storage operations into pure mathematical sequences/values.

Once fixed cleanly (with all 8 critical/high soundness and proof-mechanics issues from adversarial reviews `f29c0611` and `0bc70d92` closed), body calls to pure value-allocating validator functions (`trunkProvesRelation`, `trunkHolds`, `valueNear`, `runOnTrunk`, `executeStepsWithinFor`, `executeIndexed`) unify directly with untagged contract calls, allowing `checkLoopVariant`, `loopMeasureTerms`, `loopBodyUnreachable`, `scopedRunFor`, and `runOnTrunk` to export direct end-to-end solver postconditions instead of stopping at pure zero-allocation decision cores.

## 2. Verified Root Cause & Adversarial Soundness Findings

1. **Why logical value-allocating functions land in `penv.readers` (`c0189875` / D1d `6467a7c4`):**
   - `readersOfInput(prog)` (`lib/mir/encode/analysis.tersus:3720`) calls `worldReadersBy(prog, includeAlloc = true)`, walking raw MIR `functionsNamed` (`addWorldReaderInfo`, `analysis.tersus:3633-3666`) and closing transitively via `closeWorldReaders` (`3667-3686`) **without stopping at logical `@model(...)` boundaries**.
   - Before Phase 6 (`a99f0d76`, Dec 13 2026), `List` and `Box` were compiler builtins and never reached `AddrAlloc`/`AddrResize`. After Phase 6 moved them into `std::core::storage` (`@model(seqWithCapacity)`, `@model(seqPush)`, `@model(seqPushMut)`, `@model(seqSliceCopy)`, `@model(boxNew)`), every logical caller transitively reaches `MirIntrinsic::{AddrAlloc, AddrResize}` (in `mono = true` via `eraseRegionsForValidation`) or `<System as Allocator>::alloc`/`resize` (in `mono = false`).
   - In logical mode (`!state.physical`), `callProof` (`calls.tersus:2687-2699`) intercepts every `@model(...)` call (except `physicalBridge`) and emits pure mathematical operations (`ArrayLit`, `Push`, `Assign`, etc.) via `modelCallProof` (`calls.tersus:2360-2652`) — never exposing `.addr`, `.cap`, or `.blk`.
   - `penv.readers` has **one consumer**: `maybeTagReaderCall` (`calls.tersus:2076`), called only from `directCall` (`calls.tersus:2298`).

2. **Soundness & compiler holes closed by Diff S1 (from adversarial reviews `f29c0611` & `0bc70d92`):**
   - **Physical-to-logical smuggling (`C1`):** A global `@model(...)` barrier would let a physical-mode function (`fnTouchesModelStruct = true`, e.g., `rawBox()` destructuring `myBoxNew(0)`) clear its `AddrAlloc` taint, return `(Addr, Block)` to a logical caller `boom()`, unify `b1 = b2`, and prove `0 = 1` via `Block::disjoint`. **Fix:** `@model(...)` only acts as an allocation barrier on edges `caller -> callee` where **`!fnIsPhysical(caller)`** (equivalently: seed `logicalReaders` with every `f ∈ physReaders` where `fnIsPhysical(f) && !isLogicalAllocBarrier(effectiveModelTag(f), f ∈ hardWorldReaders)`).
   - **Uninitialized heap reads (`C2`) & raw `AddrAlloc`/`AddrResize` in contracts (`C3`):** Leaving `AddrFillRaw` or raw `AddrAlloc`/`AddrResize` out of `inputReaders` admits `affirm readUninit() = readUninit()`, `affirm mkAddr() = mkAddr()` (`fn mk() -> Addr<Int>`), and `affirm origin(mkPair().1) = origin(mkPair().1)`. **Fix:** Move `AddrFillRaw` (115) into `hardWorldReaders` and **unify `inputReaders = logicalReaders`** (so raw `AddrAlloc`/`AddrResize` are rejected in contracts outside logical `@model` barriers while all `List`/`Box`/`HashMap`/`HashSet`/`BitSet` functions remain admitted). Keep **`AddrToInt` (25) pure** (NOT in `isWorldReaderIntrinsic` — it is a pure ghost op `proofs.tersus:449`, and tainting it would disable generic ghost-copy elision at `copies/worklist.tersus:1523` and break `OblCondVar::id`/`Arc::ptrEq`).
   - **Physical-pass wiring (`C4`):** In `encodeProgramCore`, `needPhys` (`program.tersus:1020`) is `false` when `physical = true`, so swapping `penv.readers` at `program.tersus:1065-1073` would silently leave the entire physical pass running with `logicalReaders`. **Fix:** Store both `readers` (`logicalReaders`) and `physReaders` in `ProgramEnv` in **both** `program.tersus:947` and `scalarblocks.tersus:2020`, and unconditionally select `if state.physical { &penv.physReaders } else { &penv.readers }` inside `maybeTagReaderCall`.
   - **`BlockAssume` + `parseRegionAllocCall` on `mono = false` (`C5`):** `<System as Allocator>::alloc`/`resize`/`free` call `Block::assumeRaw` (`BlockAssume`), while `addWorldReaderInfo` currently ignores `parseRegionAllocCall`. **Fix:** Teach `addWorldReaderInfo` to recognize `parseRegionAllocCall` directly as `includeAlloc = true` taint on `alloc`/`resize` (not via `System::alloc`'s `Block::assumeRaw`), and test both `mono = true` and `mono = false`.
   - **Additional compiler soundness gaps closed in S1:**
     - Add **`DynRefToAddr` (164)** to both `isWorldReaderIntrinsic(_, false)` and `hasAllocTag` (`pointersteps.tersus:49`) (`H1`).
     - Guard **`identityResult`** (`calls.tersus:2303-2326`) on `!readerSet.contains(&callee.name) && !readerSet.contains(&vSym) && callee.meta.kind != FnKind::ExternFn` (`H2`).
     - Thread **`dropByOwner`** (already built at `program.tersus:928`) into `worldReadersByMap` so implicit `Drop::drop` side effects (e.g., `writeByte` inside `Drop::drop`) cannot bypass purity (`H3`).
     - Unify `callProof` (`calls.tersus:2688`) onto `effectiveModelTag` (fixing `isSliceCloneFn` mismatch) and gate `modelCallProof` on `!penv.hardWorldReaders.contains(&(*calleeFn).name)` (`H4`, `M3`).
     - Add **`UninitEmpty` (35), `UninitNew` (36), `BlockNew` (46), `BlockResized` (48), `BlockEmpty` (112)** to the `includeAlloc = true` tier so `hasAllocTag` and `isWorldReaderIntrinsic` stay in sync (`H5`, `M4`).
     - Include `isWorldWriterIntrinsic` (strictly external/cell writers `WriteByte`, `WriteError`, `WriteBytes`, `WriteErrorBytes`, `CellBorrowMut`, `CellReplace` — **never** local-memory `SwapRef`!), `FnKind::ExternFn`, and `checkToImpl` (`vSym`) edges in all three reader sets (`M1`).

## 3. Out-of-Scope & Explicitly Documented Boundaries

- **Region-erased custom allocators (`with evilAlloc { ... }`):** In `mono = true`, `eraseRegionsForValidation` erases `<@a as Allocator>::alloc` to `addrAlloc`/`blockNew` before `encodeProgram`. Logical `@model` return values remain mathematically determined by `modelPostClauses` (so value equality holds), while I/O or `RawCell` effects inside a region-bound `evilAlloc::alloc` stay outside `worldReadersByMap` (`M2` — documented explicitly; generic `A: Allocator` `TraitStub` calls DO propagate `hardWorldReaders` via `unknownDispatch`).
- **Non-`@model` storage helpers (`listFilled`, `listReserve`):** Stay conservatively in `logicalReaders` (neither is called on any `lib/validation/` path outside `@model(seqExtend)`).
- **Budgets & wire format:** Do **not** raise `tersus/bootstrap/perf_budgets.json`, and do **not** change validator wire format or runtime semantics.

---

## 4. Independently Shippable Diffs

### Diff S1 — Three-set mode-aware reader/purity analysis (`hardWorldReaders ⊆ logicalReaders = inputReaders ⊆ physReaders`)

**Dependencies:** `MT-298` (D1d `6467a7c4`).

**Files:**
- `tersus/lib/data/intrinsics/intrinsics.tersus`
- `tersus/lib/mir/encode/pointersteps.tersus`
- `tersus/lib/mir/encode/analysis.tersus`
- `tersus/lib/mir/encode/types.tersus`
- `tersus/lib/mir/encode/program.tersus`
- `tersus/lib/mir/encode/scalarblocks.tersus`
- `tersus/lib/mir/encode/calls.tersus`
- `tersus/tests/corpus/pointers.tests`
- `tersus/tests/corpus/proofs.tests`
- `tersus/tests/integration/mir_passes_and_cli.tersus`
- `tersus/bootstrap/tersus.sha256`

**Design & Code Changes:**
1. **`intrinsics.tersus` & `pointersteps.tersus`:**
   - Unconditional tier (`isWorldReaderIntrinsic(op, false)`): add `BlockAssume` (52), `BlockAssumeShared` (54), `AtomicGhostDeposit` (97), `AtomicGhostSwap` (98), `AtomicGhostRead` (99), `AddrFillRaw` (115), `CellNew` (131), `CellReplace` (135), **`DynRefToAddr` (164)**. Leave `AddrToInt` (25) pure (`false`).
   - Alloc tier (`includeAlloc = true`): `AddrAlloc` (27), `AddrResize` (33), `UninitEmpty` (35), `UninitNew` (36), `BlockNew` (46), `BlockResized` (48), `BlockEmpty` (112).
   - `pointersteps.tersus:49` (`hasAllocTag`): add `DynRefToAddr` (164) and `BlockResized` (48).
2. **`analysis.tersus` (`hardWorldReaders`, `physReaders`, `logicalReaders`):**
   - Always include `isWorldWriterIntrinsic` (`WriteByte`, `WriteError`, `WriteBytes`, `WriteErrorBytes`, `CellBorrowMut`, `CellReplace` — never `SwapRef`) and `FnKind::ExternFn` regardless of `includeAlloc`.
   - Thread `checkToImpl` (add `vSym` dep when `vSym != info.name`) and `dropByOwner` (add reachable `Drop::drop` impls of `info.locals` to `deps`) into `worldReadersByMap`.
   - In `addWorldReaderInfo`, detect `parseRegionAllocCall` directly: when `includeAlloc = true`, mark `alloc`/`resize` as direct alloc readers without chasing `System::alloc`'s `Block::assumeRaw`.
   - Compute:
     - `hardWorldReaders`: `includeAlloc = false`, no `@model` barriers.
     - `physReaders`: `includeAlloc = true`, no `@model` barriers.
     - `logicalReaders`: seeded from `hardWorldReaders` **plus** every `f ∈ physReaders` where `fnIsPhysical(f) && !isLogicalAllocBarrier(effectiveModelTag(f), hardWorldReaders.contains(f))`, then closed transitively only over edges `caller -> callee` where `!isLogicalAllocBarrier(effectiveModelTag(callee), hardWorldReaders.contains(callee))` (and `!fnIsPhysical(caller)`).
   - Export total helper contract `isLogicalAllocBarrier(tag, inHardWorld) -> Bool`:
     - `inHardWorld === true => return === false`
     - `tag === ModelTag::PhysicalBridge => return === false`
     - `tag === ModelTag::None => return === false`
   - Store on `ProgramEnv` (in both `program.tersus:947` and `scalarblocks.tersus:2020`):
     - `hardWorldReaders: HashSet<String>`
     - `readers: HashSet<String>` (`= logicalReaders`)
     - `inputReaders: HashSet<String>` (`= logicalReaders`, unified!)
     - `physReaders: HashSet<String>` (`= physReaders`)
3. **`calls.tersus`:**
   - `maybeTagReaderCall(penv, state.physical, &callee.name, &vSym, argRefs, state)`: unconditionally select `if state.physical { &penv.physReaders } else { &penv.readers }`, and tag when `readerSet.contains(calleeName) || readerSet.contains(vSym)`.
   - `identityResult` (`calls.tersus:2303-2326`): guard on `!readerSet.contains(&callee.name) && !readerSet.contains(&vSym) && callee.meta.kind != FnKind::ExternFn`.
   - `callProof` (`calls.tersus:2688`): call `effectiveModelTag(&penv.storage, &penv.checkToImpl, calleeFn)` (unifying `isSliceCloneFn`) and gate `modelCallProof` on `!penv.hardWorldReaders.contains(&(*calleeFn).name)` (and keep `proofCalleeAdmitted` checking `penv.inputReaders` before any shortcut).
4. **Tests (exact `tests/FORMAT.md` byte counts) & 3 Isolated Negative Controls:**
   - **Positive (`proofs.tests`, `pointers.tests`):**
     - `List`/`HashMap`/`Box`-allocating functions: `r = f(x); affirm r === f(x);`, `a = f(x); b = f(x); affirm a === b;`, and identity wrapper `fn probe(x) [{ }] [{ affirm return === helper(x); }] { return helper(x); }`.
     - Update `pointers.tests:321-325` from raw `Addr::alloc` to a `List`/`Box`-allocating pure function (positive) + dedicated raw `Addr::alloc` contract-refusal negative case.
   - **Negative (`pointers.tests`, `proofs.tests`):**
     - C1 physical-to-logical smuggling (`rawBox` → `boom` deriving `0 = 1`): `check-fail`.
     - C2 `Addr::fillRaw` uninitialized read in contract (`affirm readRaw() = readRaw()`): `check-fail`.
     - C3 raw `Addr::alloc` wrapper in body (`a = mkRaw(); b = mkRaw(); affirm a.0 = b.0;`) AND in contract (`affirm mk() = mk();`): `check-fail`.
     - H1 `DynRefToAddr` (`dynSharedErase(&x, vt)` vs `dynSharedErase(&y, vt)`): `check-fail`.
     - H2 `identityResult` on `readByte()` + `staticRef` and `extern fn`: `check-fail`.
     - H3 implicit `Drop::drop` calling `writeByte()` in contract (`affirm trigger() = 0`): `check-fail`.
     - `extern fn` body calls (`a = ext(1); b = ext(1); affirm a = b;`): `check-fail`.
     - Malicious `@model` calling `readByte()` (direct + wrapper): `check-fail`.
   - **3 Isolated Negative Controls on `tersus check lib/mir/emit/emit.tersus`:** falsify `isLogicalAllocBarrier` consequent; allow `inHardWorld = true` in `isLogicalAllocBarrier`; drop `isLogicalAllocBarrier` export keeping caller obligation.
5. **Verification:** `perf_guard.py lint --strict-base`, `T1 == T2`, `R1 == R0`, `0` `clone.*` / `0` ghost leaks in `T1.ll`, fresh uncached `validate-self`, `perf_guard.py check-ir`, `perf_guard.py check-alloc` + `perf_guard.py ab`, `mir_passes_and_cli.tersus`, full 16-shard corpus, 2/2 independent reviews.

---

### Diff S2 — End-to-end solver-core postconditions in `lib/validation/flow.tersus`

**Dependencies:** Diff S1 + `MT-334` (D3c+D3d) + `MT-373` (Follow-up #1, for `check-alloc` headroom).

**Files:**
- `tersus/lib/validation/flow.tersus`
- `tersus/tests/integration/validation_loop_inference_laws.tersus`
- `tersus/tests/integration/validation_loop_inference_laws.py`

**Design & Code Changes:**
1. **`checkLoopVariant` (`flow.tersus:469-515`):**
   - Export all 5 direct ranking postconditions with explicit `resolveOn(...) is ValueLookup::Found` guards ahead of `as ValueLookup::Found` casts (`L1`) and **chained returned trunks** (`C2`):
     - `CountingDown`: `... && resolveOn(trunk, frame.variant) is ValueLookup::Found && return.outcome is Valid => trunkProvesRelation(trunk, Less, nextTerm, frame.prior).holds === true`
     - `CountingUp`: `... => trunkProvesRelation(trunk, Equal, otherAfterTerm, frame.priorOther).holds === true` AND `trunkProvesRelation(trunkProvesRelation(trunk, Equal, otherAfterTerm, frame.priorOther).trunk, Less, frame.prior, nextTerm).holds === true`
     - `StructuralParts`: `... => trunkHolds(trunk, Within { inner: nextTerm, outer: frame.prior }).holds === true` AND `trunkProvesRelation(trunkHolds(trunk, Within { inner: nextTerm, outer: frame.prior }).trunk, Different, nextTerm, frame.prior).holds === true`
2. **`loopMeasureTerms` (`flow.tersus:1450-1467`):**
   - Export directly on `loopMeasureTerms`:
     - `affirm return.found === true => valueNear(trunk.state.context, trunk.index, return.zero) is IntegerLookup::Found;`
     - `affirm return.found === true => viIsZero((valueNear(trunk.state.context, trunk.index, return.zero) as IntegerLookup::Found).value) === true;`
3. **`loopBodyUnreachable` (`flow.tersus:1018-1040`):**
   - Extract named helper `fn runLoopTestArm(trunk: Trunk, test: &LoopTest) -> TrunkRun` (fixing `C1`: avoids `[ExecutionStep::Assume { ... }]` parser/unification/`Push` walls in contracts!).
   - Add paired recursive `ghost fn`s threading the evolving `Trunk` and fixed entry `mark: &List<Int>` (fixing `H4`): `trunkAfterArms(trunk, mark, tests, upto) -> Trunk` and `allArmsUnreachable(trunk, mark, tests, upto) -> Bool`, maintain both as the `while i < n` invariant over `0..i`, and export `affirm return.holds === true => allArmsUnreachable(trunk, trunkMark(trunk), tests, size(tests)) === true;` alongside `size(tests) > 0`.
4. **Tests & Negative Controls (`validation_loop_inference_laws.py`):**
   - Upgrade Negative Control 4 to mutate `ValidatorRelation::Less` → `ValidatorRelation::AtMost` directly inside `checkLoopVariant` (rejecting at `checkLoopVariant [output contract]`).
   - Add Negative Control 6 dropping `viIsZero` in `loopMeasureTerms` and Negative Control 7 changing `while i < n` to `while i < 1` in `loopBodyUnreachable`.
5. **Verification:** `perf_guard.py lint --strict-base`, `T1 == T0` (`tersus.sha256` unchanged), `perf_guard.py check-alloc` (13/13 driver + 6/6 corpus OK under unchanged `perf_budgets.json`), fresh uncached `validate-self`, `driver.ll` + `objdump -d` `0` ghost leaks, `validation_loop_inference_laws.py` (7/7 negative controls), 16-shard corpus, 2/2 independent reviews.

---

### Diff S3 — Asymmetric `scopedRunFor` & `runOnTrunk` solver-core wiring in `lib/validation/{execution,flow}.tersus`

**Dependencies:** Diff S1 + `MT-343` (D4d) + `MT-373` (Follow-up #1).

**Files:**
- `tersus/lib/validation/execution.tersus`
- `tersus/lib/validation/flow.tersus`
- `tersus/tests/integration/validation_d4d_scope_index.tersus`
- `tersus/tests/integration/validation_d4d_scope_index.py`

**Design & Code Changes:**
1. **`scopedRunFor` (`execution.tersus`):**
   - Export the **exact asymmetric outcome contract** against `inner = executeStepsWithinFor(state, steps, depth - 1, query).outcome` (`C3`, accounting for `Unreachable -> Ok`, `scopedAssumedSeeds` upgrading `Unproved -> Unreachable -> Ok`, and `outcomeAtStep(..., i)` rewriting `.step` to `i`):
     - `inner is StepOutcome::Ok => return.result.outcome is StepOutcome::Ok`
     - `inner is StepOutcome::Unreachable => return.result.outcome is StepOutcome::Ok`
     - `inner is StepOutcome::Malformed => return.result.outcome === StepOutcome::Malformed { step: i }`
     - `return.result.outcome is StepOutcome::Unproved => inner is StepOutcome::Unproved` and `return.result.outcome === StepOutcome::Unproved { step: i, hints: (inner as StepOutcome::Unproved).hints }`
     - `return.result.outcome is StepOutcome::Malformed => inner is StepOutcome::Malformed`
     - `!(return.result.outcome is StepOutcome::Unreachable)`
   - Note: because `executeStepsWithinFor` carries `requires depth >= 0`, `=>` call-site clauses route via `attempted1` (`ForallTemplate` fallback, `M2`); keep all clauses free of `Push`/`Pop`/`Set`/`NewArray`.
2. **`runOnTrunk` (`flow.tersus`):**
   - Export `return.outcome === executeIndexed(trunk.state, trunk.index, steps).outcome`.
3. **Tests & Negative Controls (`validation_d4d_scope_index.{tersus,py}`):**
   - Add symbolic caller affirming `scopedRunFor` asymmetric outcome laws and `runOnTrunk` equivalence, plus an isolated negative control mutating `finishScoped` to turn `Malformed` into `Ok` (rejected at `scopedRunFor [output contract]`).
4. **Verification:** Same full `lib/validation/` gate (`T1 == T0`, `check-alloc` 13/13+6/6 under unchanged `perf_budgets.json`, fresh `validate-self`, `driver.ll` + `objdump -d` `0` ghost leaks, `validation_d4d_scope_index.py`, 16-shard corpus, 2/2 independent reviews).

---

## 5. Merge Order

1. `MT-373` (`compiler-early-ghost-strip`, Track 1 now!) + `MT-298` (D1d)
2. **Diff S1** (`compiler-logical-readers-model-boundary`, `depends_on: MT-298`) — standalone compiler PR
3. **Diff S2** (`validator-solver-core-loop-contracts`, `depends_on: S1, MT-334`) — 0-seed `lib/validation/` PR
4. **Diff S3** (`validator-solver-core-scope-contracts`, `depends_on: S1, MT-343`) — 0-seed `lib/validation/` PR
