# Dev-Only Split Backend & Private `stack-exec` Self-Rebuild Probe

`dev/split-backend/` advances the dev-only cold-rebuild pipeline for unmodified
`dev/stack-exec/stack-exec.tersus` from the certified-validator verdict through
the ordinary production split backend (`withoutGeneric`/ABI/storage scope guards
→ `E0 pass erase` → `mergeErased` → `E0 pass link prune` → `expand`/`storage`
decision → `E0 pass ownership` → `restoreOwnership` → `E0 pass verify` → final
`E0 pass link prune` → plain `E0` LLVM emission → `seed-verify --link-seed` with
verified `runtime.ll` and checked entry shim) to a private audited static ELF
candidate, followed by behavioral verification (`dev/stack-exec/test.py`) and
self-substitution re-run replacing only `stack-exec` with its audited candidate.

It does not use fused `pass ownership-emit verify` as a substitute for the
split backend, does not publish to production caches, and does not change
production authority or bootstrap seed pins.

## Post-Proof `withoutGeneric` (`pass split-without-generic`)

`pass split-without-generic` mirrors `MirCopies.withoutGeneric` +
`Mir.completeInstances` (reusing `mir::instances::complete::completeInstances`
and `tupleArity`) over retained original linked MIR3 after certified validation:
- Removes validator-only `$generic` functions (including shared env lookup),
  `$Self` stubs (`parseImplCheckName`), `<$packcons>`, and `<$packslice>`.
- Removes derived generic/tuple types and re-completes needed instances via
  `completeInstances`.
- Strips gone `ghost function` markers and `$covered` / gone `const fn` env
  references across `fn.env`, `fn.loops`, and `ghost` statements (including
  shared env tables) while preserving all legitimate spec/block/loop data.
- Enforces an explicit fail-closed `abiView` identity gate (refusing `fnc`
  contract function types and boxed closures) before stopping prior to erase,
  storage lowering, or emission.

## Scoped Ghost Erasure (`pass split-erase-prep-generic`, `pass split-merge-erased-only`)

- `pass split-erase-prep-generic` keeps `abiView` identity, validator-only
  function refusal, bounded/instances refusal, `packclosure` refusal, and
  unsized-ref refusal fail-closed while permitting generics and `List`/`Box`
  protocol storage through `E0 pass erase` (emitting `storage` metadata per
  `MirData.writeProgramWithGhosts`).
- `pass split-merge-erased-only` mirrors `MirHousekeeping.mergeErased` (with
  `scrubGeneric` over `progGenerics`, `defensive-fixes` 1-to-1 function
  inventory + duplicate-decl checks, `erased-types-check` shared eraser
  `licensedTypes` projection, and `storage` metadata agreement) and outputs
  canonical erased-and-merged MIR3 before `prune`/`expand` or storage lowering.

## Storage Selection, List/Box Rewrite & Checked Storage Link (`split-prepare-storage-input`, `split-plan-storage`, `split-complete-erased-instances`)

- `pass split-prepare-storage-input`: mirrors `MirHousekeeping.prepareStorageInputWith`
  (ABI-checked `checkEraseScope` + `hasExpandableWrites` → `pass prune-expand` or
  `pass link\nprune`).
- `pass split-restore-prune-expand`: mirrors `MirPass.runPruneExpandPassWith`
  (`monoReceipt` split of pruned MIR3 receipt + expanded MIR2, `checkEraseScope`,
  storage agreement, and `MirOwnershipData.restoreOwnership`) when `hasExpandableWrites`
  dispatched `pass prune-expand`.
- `pass split-plan-storage <progL> <preStorL> <erasedStorL>`: mirrors
  `MirLists.planListLowering` + `MirHousekeeping.coreStorageUnits` using live
  physically-proved pre-erasure `std::core` storage and its ghost-erased unit.
  Computes `wantsLists`/`wantsBox`, checks protocol provenance and all required
  storage helpers, verifies exact `Drop` body equality against both pre-erasure
  (`ownerSourceId`) and erased `std::core` (failing closed on unauthorized Drop
  substitutions or missing helpers), and emits `NO_STORAGE` or `STORAGE_PLAN`
  (`selectedCore` + `preRewrite` for existing `dev/mir-lists/driver.tersus`
  `pass lower-lists`).
- `pass split-complete-erased-instances`: mirrors `Mir.completeErasedInstances`
  (scrubbing `TBlock` permission fields and reusing `mir::instances::complete::completeInstances`)
  before and after checked `E0 pass link` (`merge-copies 2 1 record`) + `link-receipt`
  + `mir-moves` (`check-spawns`).

## Specialization/Ownership, MIR Verify & Final Prune (`split-mono-ownership-prep`, `split-restore-mono-ownership`, `split-verify-prep-owned`)

- `pass split-mono-ownership-prep`: mirrors `MirHousekeeping.monomorphizeOwnershipWith`
  with fail-closed `checkEraseScope` (dispatches pinned `E0 pass mono-ownership`
  when generic functions are present, else `E0 pass ownership`).
- `pass split-restore-mono-ownership`: mirrors `MirPass.runMonoOwnershipPassWith`
  (`monoReceipt` split, MIR3 receipt parse + `checkVerifyScope`, MIR2 parse with
  strict `ownership`/`owned` row validation, `MirPass.agreeing` storage & checked-facts
  verification, and `MirOwnershipData.restoreOwnership`).
- `pass split-verify-prep-owned`: mirrors `MirHousekeeping.verifyProgram`
  (`checkVerifyScope` + `MirData.writeProgram` including `storage` metadata) for
  pinned `E0 pass verify` (`OK\n`) prior to final `E0 pass link prune`.
- `pass split-emit-prep-owned`: mirrors `Bootstrap.llvmOfOwned` /
  `MirData.writeOwnedProgram` (`checkVerifyScope` + `checkedMeta` + `forNative`
  MIR v1 emission) for plain pinned `E0` LLVM emission.

## Scope Guards (`backend.tersus`)

Fails closed before omitting any transformation:
- Refuses non-empty `generics`/`instances`/`bounded`, generic functions, or
  validator-only functions (`withoutGeneric`/`monomorphize`).
- Refuses `closure`/`closuremut` boxed signatures, `fnc` contract function
  types, `packclosure` capture effects, and unsized `&Array<T>` references.
- Refuses `List`/`Box` protocol storage or `makelist`/`makebox`/`unbox`/`const list`
  (`MirLists` + `std::core::storage`).

## Verification (`split-backend-test`)

```sh
stack run split-backend-test -- /abs/runtime.ll /abs/tersus_entry_checked.ll /abs/traces-dir
```
