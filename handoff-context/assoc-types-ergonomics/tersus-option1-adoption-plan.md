# Tersus Option 1 Adoption Plan (Revised After Adversarial Review)
**Base:** `master` @ `d9e60aeea45afc427b174ad0ab876b7b56c9a936`

## Scope & Peer-PR Isolation
Adopts already-landed features on live `master` (`FiniteIterator` / `LendingFiniteIterator` / `IndexedIterator`, `DynRef`, and native `test` / `proof test` / `reject test` declarations) while isolating from active Track 1/2 peer PRs:
- **Excluded Track 1/2 adoption peers:** `MT-548` (`lower/{lower,lowerexpr,lowerout}`, `mir/{moves,encode/contracts,mono,pack}`), `MT-571` (`data/codec`, `std/async/{fs,locks}`, `mir/copies/*`, `elaborate/{dyn*,load,resolve,...}`), `MT-533` (`std/io`, `std/fs`), `MT-451` (`std/iter/iter.tersus`).
- **Active Track 1 overlap edges tracked explicitly:** `MT-536` (`prune.tersus`, `proofbatch.tersus`, `run_integration.py`), `MT-542` (`prune.tersus`, `map.tersus`, `set.tersus`, `request.tersus`, `fused.tersus`, `iter.tersus`, `run_integration.py`), `MT-532` (`earlydrop.tersus`, `arith.tersus`), `MT-490` (`request.tersus`, `linear.tersus`). (`MT-541` and `MT-552` are already merged.)
- **Mandatory gates on every PR:** `python3 scripts/check_format.py`, `python3 scripts/perf_guard.py lint --base <base> --strict-base` (`0` anti-patterns), `check-ir` (`0` `clone.*` defs, `0` `perf_budgets.json` raises), `check-alloc`, fresh uncached `validate-self`, `T1 == T2`, `R0 == R2`, `ab`, and 16/16 corpus shards + relevant `--unit`/integration suites.

---

## PR Breakdown (7 Strictly File-Disjoint PRs)

### PR 1 — `adopt-opt1-pr1-bitset-iter-hotpath` (`depends_on: none` — 0 Track 1 overlaps)
**Goal:** Add monomorphic zero-alloc `BitSetIter<'a>` and eliminate 19 hot-path `BitSet::toList()` / `bitSetAt()` heap allocations + 1 O(N) `ls.generics.keys()` scan across the validator, coroutine lowerer, and liveness analysis. *(Deliberately drops `prune.tersus` [`MT-536`/`MT-542`] and `earlydrop.tersus` [`MT-532` + inner-loop scan risk].)*
- **Files (7):**
  - `tersus/lib/std/bitset/bitset.tersus`: `BitSet::wordSlice<'a>(&'a self) -> Slice<'a, Int>` (`return.len <= 4539918979204`), non-generic `struct BitSetIter<'a> { words: Slice<'a, Int>, wi: Int, cur: Int, bit: Int }`, `BitSet::iter<'a>(&'a self) -> BitSetIter<'a>`, `BitSetIter::next(&mut self) -> Option<Int>` (zero-word skipping, 0 `~`, 0 assumptions).
  - `tersus/lib/validation/slice.tersus`: replace all 6 `BitSet::toList()` calls in `inContextOrder` (`:748-753`) with zero-alloc `BitSetIter` loops preserving ascending context order.
  - `tersus/lib/elaborate/lower/lowercoroown.tersus` & `tersus/lib/elaborate/lower/lowercorobase.tersus`: replace all 12 `bitSetAt(...)` / `toList()` sites with O(1) `bs.contains(...)` and zero-alloc `bs.iter()`, delete `bitSetAt`, and replace `findCoroOptionBase`'s `ls.generics.keys()` scan (`lowercoroown.tersus:1464-1474`) with O(1) `opt = "std$core$types$Option"; // perf-lint: allow` + `ls.generics.contains(&opt)`.
  - `tersus/lib/mir/analysis/liveness.tersus`: replace `bits.toList()` (`:113`) with `bits.iter()`.
  - `tersus/tests/corpus/bitset.tests`: corpus tests for `BitSetIter` (empty, single-bit, multi-word, 62-bit boundary, sparse sets).
  - `tersus/bootstrap/tersus.sha256`

### PR 2 — `adopt-opt1-pr2-into-entries-snapshot-elim` (`depends_on: [MT-532, MT-542, MT-490]`)
**Goal:** Add zero-`Clone` consuming `HashMap::intoEntries` & `HashSet::intoKeys`, strengthen `HashMap::valueMutAt`'s length-preservation postcondition (enabling PR 3b's `HashMapValuesMutIter`), and eliminate remaining non-peer `.entries()` / `.elements()` snapshot clones. *(Keeps `store.tersus` strict `\n` semantics untouched; skips `lib/elaborate/{dynbase,load}.tersus` for `MT-571`.)*
- **Files (14):**
  - `tersus/lib/std/map/map.tersus`: add `HashMap::intoEntries(self: Self) -> List<Entry<K, V>>` (O(1) move, zero `Clone`) and add `affirm size((*self).entries) = old(size((*self).entries));` postcondition on `HashMap::valueMutAt`.
  - `tersus/lib/std/set/set.tersus`: add `HashSet::intoKeys(self: Self) -> List<K>` (O(1) move, zero `Clone`).
  - `tersus/lib/mir/encode/request.tersus:470`: replace the last cloning `reg.rules.entries()` in `lib/`+`compiler/` with `reg.rules.entryList()`.
  - `tersus/lib/mir/link/merge.tersus:288-294`: consume dying `table: HashMap<String, List<Token>>` via `table.intoEntries()`, eliminating per-element key/value `clone(...)` calls at `:292`.
  - `tersus/compiler/nativeabi/obligations.tersus:1208-1219`: switch all 6 dying `HashSet<String>` locals from `.elements()` to `.intoKeys()`.
  - `tersus/lib/mir/reader/reader.tersus:1775,1778`: switch 2 temporary `HashSet<String>` `.elements()` to `.intoKeys()`.
  - `tersus/compiler/elf/reloc.tersus:352`, `tersus/lib/mir/writer/writer.tersus:343,349`, `tersus/lib/mir/link/fused.tersus:217`, `tersus/lib/mir/opt/arith.tersus:1166`, `tersus/lib/mir/opt/inline.tersus:320`: replace read-only `.elements()` snapshots with `elementRef` / `keyList()`.
  - `tersus/tests/corpus/hashmap.tests` & `tersus/tests/corpus/hashset.tests`: non-`Clone` `intoEntries`/`intoKeys` tests.
  - `tersus/bootstrap/tersus.sha256`

### PR 3a — `adopt-opt1-pr3a-stdlib-iter-collection-matrix` (`depends_on: [MT-451, MT-542, PR 1, PR 2]`)
**Goal:** Close all remaining `IntoIterator` / `Iterable` / `IndexedIterator` collection & view gaps in `lib/std/iter/iter.tersus` (no blanket `impl<I: FiniteIterator> IntoIterator for I` — rejected by coherence at `traitimplhead.tersus:1311`).
- **Files (5):**
  - `tersus/lib/std/slice/slice.tersus`: empirically verify if `ghost fn listIntoIterAt` accepts non-`Clone` `at(it.blk, i)` under `MirMoves`/`MirOwnership`; keep `T: Clone` if required, otherwise drop it.
  - `tersus/lib/std/interner/interner.tersus`: add `Interner::itemSlice<'a>(&'a self) -> Slice<'a, K>`.
  - `tersus/lib/std/multimap/multimap.tersus`: add `MultiMap::keysIter<'a>(&'a self)` helper (`heads.entrySlice()`).
  - `tersus/lib/std/iter/iter.tersus`: `FiniteIterator for BitSetIter<'a>` + `Iterable for BitSet`; `IntoIterator for HashMap`/`HashSet`; zero-`Clone` `ArrayRefIter<'a, T, n>` + `Iterable for Array<T, n>`; allocator-generic `IntoIterator for List<T, a>`; `BoxSlice`, `Interner`, `MultiMap`, `String`/`Str`/`Slice`/`Cow`/`CowStr` (`BytesIter<'a>`), `Option`/`Result` (`OptionIter`, `ResultIter`, ref variants); `IndexedIterator` for `HashMapKeysIter`, `HashMapValuesIter`, `Windows`.
  - `tersus/tests/corpus/iteration.tests`: corpus coverage for all new collection impls.

### PR 3b — `adopt-opt1-pr3b-stdlib-lending-and-rev-iters` (`depends_on: [PR 3a]`)
**Goal:** Ship the first real stdlib `LendingFiniteIterator` implementations + `DoubleEndedFiniteIterator` (`Rev`) & provable adapters/consumers in `lib/std/iter/iter.tersus` (**0 B `tersus.ll`**).
- **Files (2):**
  - `tersus/lib/std/iter/iter.tersus`:
    1. **First stdlib `LendingFiniteIterator` impls:** `SliceMutIter<'m, T, r>` (holding `xs: &'m mut List<T, r>`, `Item<'a> = &'a mut T`), `HashMapValuesMutIter<'m, K: Hash, V>` (using PR 2's strengthened `HashMap::valueMutAt`, `Item<'a> = &'a mut V`), `MutWindow<'a, T, r>` + `WindowsMut` / `ChunksMut` (clean lifetime-parameterized mutable window view without touching `core/types.tersus` or `core/storage.tersus`), plus non-HRTB `LendingTake`, `LendingSkip`, `LendingEnumerate`.
    2. **`DoubleEndedFiniteIterator` + `Rev<I>`** (for `RangeIter`, `CountUp`, `Iter<'a, T>`, `ArrayIter`/`ArrayRefIter`, `HashMapIter`/`Keys`/`Values`, `HashSetIter`, `Windows`, `Chunks`, `OptionIter`/`ResultIter` — omitting `ListIntoIter::nextBack` to keep `IndexedIterator::endIndex` immutability untouched) + provable adapters (`Copied`, `Cloned`, `TakeWhile`, `SkipWhile`, `StepBy`, `Inspect`, `Peekable`, `Empty`, `Once`, `RepeatN`) & consumers (`position`, `advanceBy`, `tryFold`, `partition`, `IndexedIterator::collectListExact`).
  - `tersus/tests/corpus/iteration.tests`: `run-eq` + borrow-rejection `check-fail` tests.

### PR 4 — `adopt-opt1-pr4-dyn-format-stdlib` (`depends_on: none` — 0 Track 1 overlaps, 0 B `tersus.ll`)
**Goal:** Add the first real stdlib `DynRef` consumer (`formatIntoDyn` / `formatDyn`) for runtime-arity heterogeneous formatting over `&List<DynRef<'b, Format>>`, placed in **`lib/std/dyn/dyn.tersus`** (NOT `std::string`, so `std::prelude` never imports `@lang("dyn_*")` and all ~43 custom-`@lang` corpus tests + compile-time alloc budgets stay completely untouched!).
- **Files (2):**
  - `tersus/lib/std/dyn/dyn.tersus`: import `std::string { String, Str, Format }`, add `formatIntoDyn<'b>(tmpl: Str<'_>, out: &mut String, args: &List<DynRef<'b, Format>>) -> Int writes(out)` and `formatDyn<'b>(tmpl: Str<'_>, args: &List<DynRef<'b, Format>>) -> String` using object-safe `Format::toFormattedString`.
  - `tersus/tests/corpus/trait_objects.tests`: end-to-end heterogeneous `List<DynRef<Format>>` formatting tests (`Int`, `Bool`, `Str`, `String`, `Byte`, custom `Format` struct, empty args, extra/missing `{}` placeholders).

### PR 5 — `adopt-opt1-pr5-native-tests-parser-data` (`depends_on: [MT-536, MT-542]` for `run_integration.py` only — 0 B `tersus.ll`)
**Goal:** Adopt native `test` / `proof test` / `reject test` declarations at EOF of `lib/parser/` and non-codec `lib/data/` — rescuing all 8 orphaned, unrun formatter test files (561 LOC, routing `formatter_trivia.tersus` to `lib/parser/format/source.tersus`) and giving the 789-LOC UTF-8 lexer its first direct unit tests, with **verified 0 B `tersus.ll` / `runtime.ll` diff** (`tersus.sha256` untouched).
- **Files:**
  - `tersus/lib/parser/lexer/lexer.tersus`, `tersus/lib/parser/marker/marker.tersus`, `tersus/lib/parser/format/{conditionals,contracts,headers,imports,lists,marker,source,formatter}.tersus` (use runtime `test` for `~` functions like `maskRejectBodies`/`spansLines`; use `proof test`/`reject test` on pure helpers).
  - Delete orphaned `tersus/tests/integration/formatter_{conditionals,contracts,headers,imports,lists,marker,source,trivia}.tersus` + `tersus/scripts/check-formatter-integration.sh`.
  - `tersus/lib/data/{validator/{verdict,decimal},pathnames/pathnames,patternkeys/patternkeys,meta/meta}.tersus` (excludes `lib/data/codec/` for `MT-571`).
  - `tersus/scripts/run_integration.py` & `tersus/scripts/test_run_integration.py`: wire `unit-parser` and `unit-data` with exact `--package-root` flags (verified via `python3 -m unittest scripts/test_run_integration.py`, preserving exact bucket count `<= 20` and worker counts) and remove deleted `formatter_*` from `manual`.

### PR 6 — `adopt-opt1-pr6-native-tests-validation-mir-compiler` (`depends_on: [PR 5]` — 0 B `tersus.ll`)
**Goal:** Adopt native `test` / `proof test` / `reject test` declarations at EOF of `lib/validation/`, non-`MT-548` `lib/mir/` modules, and lean `compiler/` modules — **verified 0 B `tersus.ll` / `runtime.ll` diff** (`tersus.sha256` untouched). *(Drops `linear.tersus` [`MT-490`], `proofbatch.tersus` [`MT-536`], and 71-module `testselection.tersus`.)*
- **Files (100% file-disjoint from PRs 1–4; shares only `scripts/{run_integration,test_run_integration}.py` with PR 5):**
  - `tersus/lib/validation/{valint,differences,relations,floatFacts,hull}.tersus` (`test` + `proof test`/`reject test` on pure helpers like `floatStatusFromConst`, `HullLinks`).
  - `tersus/lib/mir/{support/cfg,opt/cfg,emit/floats}.tersus` (`test` for `~` functions `intSetInsert`/`findGlobalConstBools`; `proof test`/`reject test` for pure `makeBools`/`makeInts`/`foldBinary`/`floatPredicate`).
  - `tersus/compiler/{cliargs,testrunner/testrunner,fixtures/fixtures}.tersus` (`test` for `~` `parseProofQuery`; `proof test` for pure `readBlob`/`trapDiagnostic`; pass `--package-root data=lib/data` for `cliargs.tersus`).
  - `tersus/scripts/run_integration.py` & `tersus/scripts/test_run_integration.py`: wire `unit-validation`, `unit-mir`, and `unit-compiler` with exact `--package-root` flags and matching `test_run_integration.py` lane assertions.
