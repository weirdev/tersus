# Tersus Metaprogramming & Conditional Compilation — Work Context & Handoff

## Governing Plan & Companion Design Docs
All documents in this directory are synced to Revision 3 (incorporating two rounds of independent adversarial reviews):
- [`tersus-metaprogramming-master-plan.md`](./tersus-metaprogramming-master-plan.md) — **Governing Master Plan (Revision 3)**: 8 phases, 47 slices (`MP-D1a`..`MP-D8f`).
- [`metaprogramming.md`](./metaprogramming.md) — Language design & literature review (v3).
- [`by-example.md`](./by-example.md) — Worked examples (v3): serialization overrides, state-machine module generation, typed SQL, AST visitors.
- [`syntax-review.md`](./syntax-review.md) — Second syntax ergonomics review.

---

## GitHub Handoff Branches & Commit SHAs

| Work Item | GitHub Branch | Head SHA | Base SHA | Status |
|---|---|---|---|---|
| **MT-584 (`MP-D1a` + `MP-D1b` Car)** | `handoff/mt/MT-584-car-mp-d1a-d1b` | `9225eb764c579878bbda7e6a96d586f134478a13` | `d9e60aeea45afc427b174ad0ab876b7b56c9a936` | **Fully certified & reviewed**; ready to rebase onto latest `master` and merge |
| **MP-D1c (static evidence retention)** | `handoff/work/69df2706/mp-d1c-static-evidence` | `84a6abc08db9f3f77ed96fd15b4a16d512b74675` | `9225eb764c579878bbda7e6a96d586f134478a13` (3 commits above `d9e60aeea45a`) | **Implemented (code + tests + integration harness registration)**; needs bootstrap fixpoint, `static_evidence.py` run, 2 independent reviews, and rebase onto `master` after `MT-584` merges |
| **Plans & Work Context** | `handoff/context/metaprogramming` | *(this branch)* | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` | Complete Revision 3 docs + handoff state |

---

## Detailed Status by Phase 1 Slice (`MP-D1a`..`MP-D1e`)

### 1. `MP-D1a` + `MP-D1b` (`MT-584` — `handoff/mt/MT-584-car-mp-d1a-d1b`)
Two clean commits on `d9e60aeea45a`:
- **Commit 1 (`9cc68efd7` — `MP-D1a`, 8 files):**
  - Enforces fixed-size `Array<E, N>` length evidence for `Array::fromList` and `newArray` across `lib/mir/encode/composites.tersus`, `lib/mir/verify/intrinsics.tersus`, `lib/mir/abi/layout.tersus`, and `lib/mir/emit/operations.tersus` (`emitFromList` using `seqOffsetsIn`, owned-list + byte-overflow + runtime length trap checks).
  - Corpus & integration tests in `tests/corpus/{arrays,assoc_consts,gat}.tests` and `tests/integration/mir_passes_and_cli.tersus`.
- **Commit 2 (`9225eb764` — `MP-D1b` + combined converged seed pin `14c16772ffd96d78`, 16 files):**
  - New request-local `lib/elaborate/staticquery.tersus` (0 new `St` fields): `StaticQueryStatus { Known, Residual, Error }`, `StaticQueryResult { status, val, err, hasPrecond }`, full reachable call-graph & untaken-branch audit, cycle-safe `sqTypeHasUserDrop(st, t0, skipString, &mut seen)` (no depth cutoff; deduplicated `checkfn::typeMayHaveUserDrop`), `sqCtorHasUserDrop`, exact `ev.unboundVar` `Residual` split.
  - Refactored `lib/elaborate/consteval.tersus` (`&mut ConstEvalSt` / `&mut St`, lexical frames with `ceDeclare`/`ceAssign`, `ConstEvalSt.unboundVar`, exact constructor identity in `is`/`cast` without rendered `<...>` stripping).
  - Canonical typed `enum ConstHelper { SliceGetByte, StrEq, StringFromStr, StringNew }` + `constHelperFromWord`/`mirConstHelper` in `lib/data/defs/defs.tersus`. `std::core::storage::sliceGetByte` dispatches via `ModelKind::SliceGet`; `std::string` const helpers (`String::new`, `String::fromStr`, `String::eqStr`, `String::eqStrShort`, `Str::same`, `Str::sameShort`) carry `@constHelper(...)`, gated strictly to trusted `std` in `lib/elaborate/checkdecls.tersus:recordDeclAttrs` (covering top-level & `impl` methods, with negative corpus tests for both).
  - Wired all `evalConstExpr` callers (`checkfn`, `traitimplassoc`, `elaborate`, `exports`, `traits`, `patbase`) through `queryConstExpr`; `traits.tersus` & `exports.tersus` reject precondition-bearing `const fn` calls (`ConstFnInfo.hasPrecond`) in constraints/folding.
- **Certification results on `d9e60aeea45a`:**
  - `perf_guard.py lint --base d9e60aeea45a --strict-base`: PASS (0 anti-patterns).
  - Bootstrap fixpoint `T0 -> T1 == T2`: PASS (`14c16772ffd96d7849049700fc49888ecf1bb307743da6f7b371d6a8640518c7`).
  - `perf_guard.py check-ir`: PASS (4/4 units OK, 0 `clone.*` — `compiler` 18.5/21.9 MiB, `frontend` 56.6/56.9 MiB, `emitter` 59.7/59.9 MiB, `tersus` 134.8/138.6 MiB). Note: `master` later merged `+890 KB` of additional `frontend.ll` headroom (`a49e9c5de6`).
  - `perf_guard.py check-alloc`: PASS (19/19 phases OK).
  - Fresh `validate-self`: PASS (`VALIDATOR_SELF_CHECK_OK b7308f7d7a329307`).
  - Corpus: **1,155/1,155 PASS** (`arrays` 202, `assoc_consts` 73, `assoc_phase1` 15, `checked_arith` 112, `gat` 31, `linear_coroutines` 46, `linear_future` 14, `patterns` 612, `phase2a_assoc_nondrop` 36, `impl_headers r42` 14).
  - Integration: `mir_passes_and_cli.tersus` PASS, `protected_payload_units.tersus` PASS (`PROTECTED_PAYLOAD_UNITS_OK`).
  - All 3 Codex Precheck threads (`PRRT_kwDOJixl5c7K4Rxy`, `PRRT_kwDOJixl5c7K4Rxz`, `PRRT_kwDOJixl5c7K-v6S`) resolved and independently verified with 0 remaining P0/P1 findings.
  - Note: Rebases cleanly (zero conflicts!) onto `b9fe90f42882` / latest `master` — just re-pin `tersus.sha256` after rebase.

### 2. `MP-D1c` (`handoff/work/69df2706/mp-d1c-static-evidence`, commit `84a6abc08d`)
Implemented on top of `9225eb764` (10 files, `+301/-50`):
- `tersus/lib/elaborate/checkfn.tersus`: tags every `$const_init$` proof root in `emitConstInitFn` with `DeclAttr { name: "$proof_root", ... }` (preserving unique AST node IDs per parent — AST arenas are strict trees).
- `tersus/lib/mir/link/fused.tersus`: `addPackContractRoots` retains both `FnKind::PackContract` and `hasMirAttr(..., "$proof_root")` (checking `f.meta.attrs` and `DefEntry.attrs`) across both direct (`fusedLinkDirect`) and framed (`fusedLinkReplyPruned`) link paths, without making them public exports.
- `tersus/lib/mir/link/link.tersus`: standalone `link prune` retains `$proof_root` and `PackContract` roots via `addPackContractRoots` + `pruneProgramWithRoots` (leaving post-validation native emission pruning untouched).
- `tersus/lib/mir/copies/finish.tersus` & `tersus/lib/mir/encode/request.tersus`: retain `$proof_root` alongside `exact_eq_check` through bounded-copy retention and validation monomorphization.
- `tersus/compiler/pipeline.tersus`: `hashFullFunction` hashes `f.defId`; `hashFullProgram` destructures `FullProgram` exhaustively via `match p { FullProgram { ... } => ... }`, hashes `selected: List<SelectedBinding>` completely (`hashSelectedBinding`), and bumps hash tag to `"prog-sha-v2\n"`.
- `tersus/tests/integration/static_evidence.py`: standalone integration test exercising cold & warm caches on both direct (`TERSUS_INPROC_WORKERS=1`) and framed (`TERSUS_INPROC_WORKERS=0`) paths for unused top-level/inherent/trait consts with generics present, imported library-package consts (used and unused) under `prune-libs`, and warm-cache invalidation on mutation.
- `tersus/scripts/run_integration.py` & `tersus/scripts/test_run_integration.py`: registered `static_evidence` in `integration-proof-helper` (`Lane(1)`).
- `tersus/tests/corpus/assoc_consts.tests`: +2 unused-const proof-fail cases with generic functions present.

**Next steps for `MP-D1c`:**
1. Rebase `84a6abc08d` onto `master` (once `MT-584` lands, or on top of rebased `MT-584`).
2. Verify `PYTHONPATH=scripts python3 -m unittest scripts/test_run_integration.py`, `perf_guard.py lint --strict-base`, `T0 -> T1 == T2`, `check-ir` (4/4 OK), `check-alloc`, fresh `validate-self`, `python3 tests/integration/static_evidence.py <compiler>`, and full 16-shard corpus.
3. Also verify whether user code can spoof `$proof_root` (unparseable as a user `@attr` identifier because of `$`, and double-check `checkdecls.tersus` + `recordDeclAttrs` just to be certain), and verify whether `lib/elaborate/exports.tersus` / `elaborate.tersus` need any additional scalar evidence ID / provider edges before folding as specified in Plan Revision 3 § Phase 1 `D1c`.
4. Complete 2 independent reviews (including 1 cross-family diff-only adversarial & `AGENTS.md` review) before submission.

### 3. `MP-D1d` (Not yet implemented — Scouted)
**Goal:** Unify names, projections, array constructors, proof sizes, `statenorm`, type sizes, and bound RHSs through `queryConstExpr`; refuse unsupported non-strict equalities instead of omitting them; allow closed arithmetic & same-module calls in type sizes.
**Verified file/line targets:**
- `tersus/lib/parser/syntax/types.tersus:122-200,805-825` (`sizeArgument`, `Array<T, N>`).
- `tersus/lib/elaborate/expcalls.tersus:1364-1408` (`arraySize`, `constantInt`).
- `tersus/lib/elaborate/proofs.tersus:1838-1849` (`proofSize`, `constantProofInt`).
- `tersus/lib/elaborate/statenorm.tersus:1144-1316` (`matchAssocConstList`, `lookupImplAssocConst`, `namedSizeValue`, `normalizeSizeIn`).

### 4. `MP-D1e` (Not yet implemented — Scouted)
**Goal:** Incremental aggregate/tag/payload/field/element/byte/compressed-repeat proof witnesses (`emitConstValProofIn`) + weak-contract bounded proof-only ground instance preserving `mk()` (`tests/corpus/assoc_consts.tests:426-435`); if `proofMirVersion` (`lib/data/codec/codec.tersus:5486-5487`, currently `"4"`) changes, split 2-step reader-first (+seed) → writer-second.
**Verified file/line targets:**
- `tersus/lib/elaborate/consteval.tersus` (`emitConstValProofIn` currently handles only `CVInt`/`CVBool`/`CVByte`/`CVWord`/`CVU64`).
- `tersus/tests/corpus/assoc_consts.tests:426-435` (`mk()` weak-contract regression test).

---

## Hard Engineering Invariants & Pitfalls Learned
1. **Zero new fields on `St`:** Adding a field to `St` breaks the frontend `loopNeedsRefFixpoint` slice cap. Keep `StaticQuery` state strictly request-local.
2. **AST arenas are strict trees:** Never reuse an emitted AST node ID (e.g. `emptyIns`, `emptyExports`, `fsNode`, `cIns`) in two parent slots — `fullAt` rejects DAG-shared nodes with `ownership handoff: could not read lowered proof MIR`. Always emit fresh nodes per slot.
3. **`perf_budgets.json` one-way ratchet:** Never raise `max_*` ceilings without explicit owner approval. Keep new `consteval`/`staticquery` helpers on `&mut ConstEvalSt` / `&mut St`, use `match` over repeated `if x is ...` chains, and put `@noinline` on cold error helpers (`ceFailStr`, `sqFailStr`) to keep `frontend.ll` lean.
4. **`AGENTS.md` / Codex P1 hygiene:**
   - Zero `std$` string matching, zero rendered `<...>` stripping, zero English diagnostic prefix matching, zero `depth > N` silent fallback cutoffs (use cycle-safe `seen: HashSet<Int>`), zero `..st` large-struct updates, zero `clone.*` helpers.
   - Always dispatch compiler-known stdlib helpers via canonical typed identities (`ModelKind`, `LangItem`, `ConstHelper` in `lib/data/defs/defs.tersus`) and enforce trusted-`std` restrictions in `recordDeclAttrs` (`lib/elaborate/checkdecls.tersus`) so both top-level and `impl` methods are covered.
