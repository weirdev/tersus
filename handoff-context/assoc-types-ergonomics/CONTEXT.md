# Workstream Handoff Context: Associated Types, Lifetime Rebinding & Codebase Ergonomics Adoption

## 1. Completed & Merged to `master` (18 PRs)
All work from the earlier language features and Phases 0–12 adoption plan has landed on `master`:
- **Phase 11 — Lending GATs:** PR #587 (`17fec6a62765`, 46/46 `lending_gat.tests`)
- **Phase 12 — Proof-Gated Lifetime Rebinding:**
  - PR 1: PR #611 (`a466a57a91fd`, 50/50 `lifetime_rebind.tests`)
  - PR 2 (Phases 12.4–12.5: lifetime preconditions, `&'a mut T` exclusivity-token rebinding, `affirm live(r);` call witnesses): PR #635 (`d565083f6747`, 114/114 `lifetime_rebind.tests`)
- **Phases 0–12 Adoption Plan (`tersus-phases0-12-adoption-plan.md`, 100% landed):**
  - PRs 1–8: PR #603, #604, #605, #607, #608, #612, #620, #627
  - PR 10a (`adopt-pr10a-compiler-lifetimes-consts`): PR #686 (`fdfd7ccb7b8b`)
  - Car A (PR 9 + PR 10c-1 + PR 10e + PR 10d): PR #742 (`f02a07fb1b9b`)
  - Car B (PR 10b + PR 10c-2): PR #747 (`d21a3437c8ef`)

---

## 2. Option 1 Adoption Plan (`tersus-option1-adoption-plan.md`) — Active Branches on GitHub

Base `master` when certified: `d9e60aeea45afc427b174ad0ab876b7b56c9a936`.

### Ready / Certified & Reviewed (5 PRs backed up on `handoff/mt/*`)

| Slice | MT ID | GitHub Branch | Commit SHA | Seed Impact | Dependencies | Highlights & Certification |
|---|---|---|---|---|---|---|
| **PR 1** | `MT-602` | `handoff/mt/MT-602-adopt-opt1-pr1-bitset-iter-hotpath` | `b3a501aceaebf807f03a45496aae55dc89b81244` | Re-pinned (`9f2a4feb564b`) | None | Monomorphic zero-alloc `BitSetIter<'a>` + 19 hot `BitSet::toList()`/`bitSetAt()` eliminations (`validation/slice`, `lowercoroown`, `liveness`) + O(1) `findCoroOptionBase`. `ab`: **-2.8% wall**, **`val_encode` -19.2%**, `lower_erase` -7.1%, `9,555/9,555` corpus, 2/2 reviews PASS. |
| **PR 2** | `MT-600` | `handoff/mt/MT-600-adopt-opt1-pr2-into-entries-snapshot-elim` | `5cd870bb27b93c41bf7277a6b8751922e496347c` | Re-pinned (`3d6c02e1c1ae`) | `MT-532`, `MT-542`, `MT-490` | Zero-`Clone` `HashMap::intoEntries` & `HashSet::intoKeys`, strengthened `HashMap::valueMutAt` length-preservation postcondition, and elimination of remaining `.entries()`/`.elements()` snapshot clones (`request`, `merge`, `obligations`, `reader`, `reloc`, `writer`, `fused`, `arith`, `inline`). `ab`: **-3.9% wall**, **`link_merge` -9.1%**, `9,557/9,557` corpus, 2/2 reviews PASS. |
| **PR 4** | `MT-599` | `handoff/mt/MT-599-adopt-opt1-pr4-dyn-format-stdlib` | `4826598754a4f265a4a3beb05088f3844918f464` | **0-seed** (`T0 == T1 == T2`) | None | `formatIntoDyn` & `formatDyn` for heterogeneous `&List<DynRef<'b, Format>>` placed in `lib/std/dyn/dyn.tersus` (avoiding `@lang("dyn_*")` pollution into `std::prelude`), isolating canonical `VTable<Format>` via `formatDynArg`. `9,557/9,557` corpus (all 345 dyn/trait_objects/std_graph cases pass), 2/2 reviews PASS. |
| **PR 6** | `MT-605` | `handoff/mt/MT-605-adopt-opt1-pr6-native-tests-validation-mir-compiler` | `4a1e3325e27dd84ab2563e7bb9bed0268dd8fd50` | **0-seed** (`T1 == T0`, EOF-only) | `MT-536`, `MT-542` (`run_integration.py` only) | 27 EOF-only native `test`/`proof test`/`reject test` cases across `lib/validation/{valint,differences,relations,floatFacts,hull}.tersus` (22) and `lib/mir/support/cfg.tersus` (5), wired serially across 3 slack CI lanes (`unit-validation-a`, `unit-validation-b`, `unit-mir`). `21/21` `test_run_integration.py`, 2/2 reviews PASS. |
| **PR 5** | `MT-606` | `handoff/mt/MT-606-adopt-opt1-pr5-native-tests-parser-data` | `43c7f17bcc63a7adeb9d74ba54abdcab9c0e4784` | **0-seed** (`T1 == T0`, EOF-only) | `MT-605` (`run_integration.py` only) | 40 EOF-only native `test`/`proof test`/`reject test` cases across 15 files in `lib/parser/` (23 — rescuing all 8 orphaned unrun `tests/integration/formatter_*.tersus` suites + 789-LOC UTF-8 lexer) and non-codec `lib/data/` (17), retiring 9 orphaned files (`-603` lines) and wired serially across 3 slack CI lanes (`unit-data`, `unit-parser-core`, `unit-parser-fmt`). `20/20` `test_run_integration.py`, 2/2 reviews PASS. |

### Remaining Option 1 Slices (Not Yet Submitted)

1. **PR 3a (`adopt-opt1-pr3a-stdlib-iter-collection-matrix` — CERTIFIED, READY FOR 2x REVIEW):**
   - **GitHub Branch:** `handoff/work/aea72cad/adopt-opt1-pr3a-stdlib-iter-collection-matrix` (`d39770e85973cf1651e4f97cae337a90f7db61d2`, self-contained 3-commit stack off `d9e60aeea45a`: PR 1 + PR 2 + PR 3a)
   - **Dependencies:** `MT-451` (`phase6c-for-in`), `MT-542`, `MT-602` (PR 1 `BitSetIter`), `MT-600` (PR 2 `intoEntries`/`intoKeys`).
   - **Certification:** Exact `T1 == T2` (`7ee13e81dbca`), `R0 == R1 == R2` unchanged, `check_format.py` 4/4 OK, fresh `validate-self` OK, `0` `clone.*` defs, `perf_guard lint --strict-base` 0 anti-patterns, `check-ir` 4/4 OK, `check-alloc` 19/19 OK, **`9,572/9,572` 16/16 corpus shards PASS** (12 new collection-matrix cases including genuinely non-`Clone` types, `No assumptions`, and 3 borrow-rejection `check-fail` cases). Needs 2x independent review before submitting to the next merge train.
   - **Empirical compiler constraints documented during PR 3a:**
     - `ghost fn listIntoIterAt` kept `T: Clone` (`at(it.blk, i)` is contract-only; `Addr::get` and `*Addr::getRef` are rejected by `MirMoves` inside `ghost fn`).
     - `IntoIterator for List<T>` kept `System`-only (`processImplAssocTypes` at `lib/elaborate/traitimplassoc.tersus:916-1000` does not bind impl-level `a: Alloc` into `st.regionScope` for assoc-type RHS, and `Slice<'a, T>` / `listAsSlice` are `System`-only).
     - Pre-existing `validationmono` limitation on size-parameterized `FiniteIterator` impls (`ArrayIter<T, n>`, `ArrayRefIter<'a, T, n>`) inside generic adapters (`Filter`/`Map`/`fold`).
2. **PR 3b (`adopt-opt1-pr3b-stdlib-lending-and-rev-iters`):**
   - **Status:** Not yet started (depends on PR 3a + PR 2's strengthened `HashMap::valueMutAt` postcondition).
   - **Scope:** First real stdlib `LendingFiniteIterator` impls (`SliceMutIter<'m, T, r>`, `HashMapValuesMutIter<'m, K, V>`, `MutWindow<'a, T, r>` + `WindowsMut`/`ChunksMut`, plus non-HRTB `LendingTake`/`LendingSkip`/`LendingEnumerate`), and `DoubleEndedFiniteIterator` + `Rev<I>` + provable adapters/consumers (`Copied`, `Cloned`, `TakeWhile`, `SkipWhile`, `StepBy`, `Inspect`, `Peekable`, `Empty`, `Once`, `RepeatN`, `position`, `advanceBy`, `tryFold`, `partition`, `IndexedIterator::collectListExact`). **0 B `tersus.ll` impact.**

---

## 3. Discovered Pre-Existing Bug Blocking Additional Native Unit Tests (PR 6b Follow-Up)
During PR 6 implementation, empirical runs uncovered a pre-existing `master` validation failure that blocks native `test --unit` on any module transitively importing `std::sync` or `std::async`:
1. **`tersus/lib/std/sync/obligations.tersus:32–49` (`OblDebt::add`):** Missing upper-bound precondition `affirm self.pending < 9223372036854775807;` causes `p + 1 <= 9223372036854775807` at line 46 to fail validation whenever `OblDebt::add` is not pruned.
2. **`tersus/compiler/nativetests.tersus:222,247`:** Passes `usedCatalog = false` (`pruneLibs = false`), forcing native `--unit` runs to validate every uncalled function in every transitively loaded `std` module (and loading full directory-module sibling closures such as `mir::emit` or root `compiler/`).
3. **Controlled verification:** Adding `affirm self.pending < 9223372036854775807;` to `OblDebt::add` immediately unblocked all 8/8 native tests in `compiler/testrunner/testrunner.tersus` and `compiler/fixtures/fixtures.tersus`.
4. **Recommended follow-up PR (`PR 6b`):** Fix `OblDebt::add` (and evaluate `pruneLibs = true` in `compiler/nativetests.tersus`), then land native unit tests for the 5 deferred files: `lib/mir/opt/cfg.tersus`, `lib/mir/emit/floats.tersus`, `compiler/cliargs.tersus`, `compiler/testrunner/testrunner.tersus`, and `compiler/fixtures/fixtures.tersus`.

---

## 4. Planned Post-Wave Adoption Sweep (Plan-Only Once Remaining Feature Stacks Land)
Once the remaining wave items merge to `master` — specifically **`MT-226`–`MT-228` / `MT-546`** (`USize` / `I64` / `U8` numeric migration), **Static Generics** (`MT-262`, `MT-295`, `MT-338`, `MT-397` closed `impl Trait`, `MT-448`, `MT-466`), **HRTBs** (`MT-446`, `MT-454`, `MT-508`, `MT-526`), and **Linear Futures** (`MT-480`, `MT-492`) — run a **plan-only** adoption sweep of `compiler/` and `lib/` covering:
1. `FiniteIterator` / `LendingFiniteIterator` (now including HRTB `for<'a>` closure adapters) / `IndexedIterator` + `for ... in` (`MT-451`)
2. `DynRef` / `DynRefMut` / `DynBox` (including lifting C1 `~` witness restriction for `ThreadPool` and C1–C4+C7 for `Write`/`Read`) & closed `impl Trait` (`MT-397`)
3. Static generics (`MT-219`/`MT-238`/`MT-262`/`MT-295`/`MT-338`)
4. HRTBs (`MT-431`/`MT-438`/`MT-446`/`MT-454`/`MT-508`/`MT-526`)
5. Linear futures (`MT-541`/`MT-480`/`MT-492`)
6. Native `test` / `proof test` / `reject test` follow-ups (`PR 6b` after `OblDebt::add` + `nativetests.tersus` pruning)

Write the plan, run an independent adversarial review of the plan, and present it for approval before implementing.

---

## 5. Files in This Directory
- `CONTEXT.md` — this handoff summary
- `tersus-option1-adoption-plan.md` — revised Option 1 adoption plan (PRs 1, 2, 3a, 3b, 4, 5, 6)
- `tersus-phases0-12-adoption-plan.md` — completed Phases 0–12 adoption plan (all PRs landed)
- `tersus-proof-gated-lifetime-rebinding-plan.md` — completed Phase 12 design & implementation plan (all PRs landed)
