# Phase 22 Plan, Status & Deferred Follow-Ups

## Completed & Merged
- **22.0 (`MT-524`, merged `a44c6e9d7a97`):** Added `## Anti-Special-Casing & Soundness Invariants` to `AGENTS.md`, two diff-scoped lint rules in `tersus/scripts/perf_guard.py` (`"std$..."` comparisons in either operand order while allowing bindings/assignments; English diagnostic-text matching, with explicit test-harness exemptions and comment-only `// perf-lint: allow`), and 11 unit tests in `tersus/scripts/test_perf_guard.py`.
- **Wave A — Car 22-A (`MT-538`, merged `6c7173a80955`, net −5,799 lines):**
  - `22.1`: Fail-closed `typeMayMutate` using `closureModeFromWordStr`, `completeTupleElemTypes`, region-sliced `blockr`, and conservative unknown-tag fallback (0 regressions across 6,259 corpus/validator encode requests).
  - `22.2`: Fail-closed formatter byte ranges, unified width/max-size constants, and non-layout token-preservation guard (multiline `return`/`name =` trailing comma only; 0 false refusals across 679 tracked+perturbed `.tersus` files).
  - `22.3`: Unified backend `erase`/`ownership` `scrubRecordFields` with `genericParamsEnd`, depth-16 fail-closed cap, exact standalone `readEnvRow`, fail-closed shared env tables/local rows, and def-table alignment.
  - `22.4`: Deleted 5,796 lines of zero-caller Unicode lower/alphanum tables (64 helpers) and 3 dead data debug printers (`printInts`, `printDefs`, `printFnMeta`).
  - `22.5`: Deleted 28 dead validation/encoder functions and structs (`valint.tersus`, `lib/mir/encode/`).
  - `22.6`: Replaced bare `"Slice"`/`"SliceMut"`/`"List"` string checks in pattern lowering with `isModelSliceStruct`, `modelSliceName`, and `LangItem::ListLiteral`.
- **Wave B — Car 22-B (`MT-574`, merged `7b2494b6a22d`):**
  - `22.7`: Fail-closed `from self` `mayHoldRef` + 8 `normalizeTyIn` sites in `dynbase`/`dyn`, and worklist + seen set replacing `bodyMentionsAsyncTemplate` depth-64 cap in `asyncspecs.tersus`.
  - `22.8`: `monomorphizeForMoves` (`eraseBlocks=false`) in post-mono capture/spawn recheck, `Addr` pointee tracing on capture/spawn transfers, undeclared capture/spawn local refusal, and `monoSymbolic` + region-param check.
  - `22.9`: Bounded 16-round MirMono implicit drop/clone discovery fixpoint (7-link chain + growing `D<T>` refusal) and `defId`/`defFnIndexMap` poly-ghost recheck matching.
  - `22.10`: Unified `resolveProofHead` across all `lib/mir/encode/` consumers and typed `VTableSlot` + `calleeHasExactFnType` exact-signature callback support in `checks.tersus`.

## Ready to Merge (On GitHub `handoff/mt/*`)
- **Wave B — Car 22-C (`MT-581`, branch `handoff/mt/MT-581-sc-car-phase22-c-typed-protocols-and-models`):**
  - `22.11`: Retyped ~327 `protocolName`/`protocolIs`/`protocolStr`/`isProtocolName` call sites to `LangItem`, rejected unknown wire roles, replaced `wireOwnershipRole` with `wireOwnershipItem`.
  - `22.12`: `isPrimitiveTypeName` (`primitiveFromName`), normalized-header `isArrayTarget`, and std-only `@model` `modelFnOf` for `sliceSub`/`listAsSlice`/`sliceGetRef` (with Codex P2 fix + regression test).
  - `22.13`: Moved `lib/mir/encode/` (~130 sites) and `analysis/fninfo` `@model` dispatch onto `ModelKind` backed by single `modelKindWord` table; removed redundant `"std$cell$cell$CellPerm"` literal; unified 2^48 constant.
  - `22.14`: Scoped `packBoundCallUses` (including unary `refl`/`checkGtZero`/`checkRel` proof rewrites via `NameMode::Rename`), divided multi-pack element count by `size(packs)`, avoided redundant def-table cloning, and replaced `structInvRenamesFromField` depth-2 cap with active `seen` set.
- **Wave B — Car 22-D (`MT-598`, branch `handoff/mt/MT-598-sc-car-phase22-d-structured-errors-and-compiler-cleanup`):**
  - `22.15`: Structured elaborator fault statuses (`interfaceFault` 3, `internal` 5, `mir failed` vs `mir refused`) and deletion of 23 English-string sniffing predicates in `handoff.tersus`.
  - `22.16`: Structured exit code 2 / `refused: Bool` across passes, `copies`, `pack`, `pipeline.tersus`, and both direct & text validation-encoder transports (`coreFault` vs `coreError`); loader `PR.internal` -> `failedInternal`; parse stage in `corpus.tersus`; strict `selectedfile.tersus`.
  - `22.17`: Unified duplicate owned-frame vs span-view validator scheduling in `compiler/validate.tersus` (~300 lines removed) and consolidated worker/dump env parsing.
  - `22.18`: Strict `compiler/proof/diagnostic.tersus` inspect parser (explicit boolean `loop_sweep`, duplicate-key refusal), fail-closed `full/selected`, `abi/selected`, and `full/runtimewire` (dissolve trailing tokens & local-ID match), and stale Haskell comment cleanup.

## Deferred Follow-Up Backlog (Post-Phase-22)
1. **Linearity of `Uninit<T>` over unbounded generic `T`** (`moves/types.tersus`): `Uninit<T>` inside unbounded generic `Drop` impls currently skips linearity obligations unless rechecked post-mono. Requires checking std's `Uninit` users and adding targeted post-mono `checkMovesFiltered` for functions mentioning `uninit param`.
2. **Interior-mutability flagging in `typeMayMutate` / `mutRefParamFnsOf`** (`analysis/types.tersus`): Enabling `holdsInteriorMutModeGo(mutRefIsMut=true)` breaks 25 valid ghost-accessor proofs (`Future::spec` on `Join2`/`Select2`/`AsyncCloseFuture`/`AsyncNotifiedFut` and `KeyView::eq` over `&Cell<Int>`). Needs an explicit ghost-function exemption before tightening.
3. **Replace `patguard.tersus`'s 55-method mangled guard-purity allowlist** with a verified `@guard_pure` declaration attribute trusted only on `std` imports (two-stage bootstrap).
4. **Structural trait-impl matching in `lib/mir/copies/calls.tersus`** (~700 lines): replace rendered spec-string matching (`specAtomMatchBinds` / `substSpecBindsStr` / `findGenericTraitCallee`) with structural token matching extending `matchSelfPatternSpan`, reporting ambiguity instead of first-wins ties.
5. **Unify `monoTypeName` and `renderCopyType`** (`lib/mir/full/names.tersus`) onto one renderer with explicit modes that fails closed on unknown tags.
6. **Small non-blocking review polish items:**
   - Replace hardcoded `t < 32` loop bound in `modelKindFromWord` with table count; add `@model` tags for `listFilled` and `sliceGetRefVal` (two-stage).
   - Extend structured refusal/fault statuses to the new `lib-build` paths (`units.tersus:1437`, `handoff.tersus:904`, `validate.tersus:1333–1374`) and make `framesAt` return an error on out-of-range indices.
   - Add `scripts/test_perf_guard.py` to CI alongside `scripts/test_run_integration.py`.
   - Consider `checkCoroSpecDecl` tracing through `Addr<&mut T>`, and remaining `consteval.tersus` `String`/`Str` intercepts.
