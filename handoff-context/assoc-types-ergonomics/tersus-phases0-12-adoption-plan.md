# Tersus Phases 0–12 Feature Adoption Plan (Compiler & Standard Library)

**Status:** Revised after 2 independent adversarial reviews (`6b5f841c` Correctness/Semantics/TCB + `ad13b698` ROI/Perf/Sequencing) against `master` `17fec6a62765` (Phases 0–11 on `master`; `MT-126` Phase 12 PR 1 & `MT-152` Phase 12 PR 2 queued in Merge Train Track 2).
**Scope:** High-ROI, independently landable adoption of Phases 0–12 features across `tersus/lib/mir/`, `tersus/lib/elaborate/`, `tersus/compiler/`, `tersus/lib/data/`, and `tersus/lib/std/`.
**Key Finding:** **PRs 1–8 need only Phase 10 (already on `master`)** and target 100% of the top self-hosting allocation hotspots without waiting on Phase 12 or colliding with queued stdlib Merge Train PRs.

> **Iteration Handoff (Out of Scope Here):** All `Iterator` / `LendingIterator` trait design, `Iter<'a, T>` zero-`Clone` migration, `Lines<'a>`/`Split<'a>`/`Windows<'a, T>`/`Chunks<'a, T>`/`SplitStr<'a, 'b>`, `HashMap`/`HashSet`/`MultiMap` iterators, lending-cursor abstractions (`AstListIter<'a>`, `TokenCursor`), and `lib/std/slice/slice.tersus:255-363` (`sliceGetRef<'a, T>` + dropping `T: Clone` on `Slice` comparison/view methods via `firstRef`/`lastRef`, gated on a Seed-1 `Addr::getRef` lifetime-propagation fix in `lib/elaborate/expr.tersus` and post-`MT-124`) belong to the dedicated iteration workstream (*Tersus iteration improvements plan*).

---

## Measured Allocation Baseline (`bootstrap/perf_budgets.json`, post-`MT-148`/`MT-150`)

After `MT-148` (-38.4% on `link_copies`) and `MT-150` (-6.7% on `link_copies`), the self-hosting `llvm lib/validation/driver.tersus` allocation ranking is:

1. **`fe_elaborate:validation`**: **54.2M allocs / 3.63 GiB** (#1 by 3×)
2. **`emit_mono`**: **18.3M allocs / 979 MiB**
3. **`link_copies`**: **~17.3M allocs**
4. **`fe_lower:validation`**: **8.5M allocs / 925 MiB**
5. **`link_merge`**: **5.8M allocs / 293 MiB**

PRs 1–7 below attack these 5 phases directly before touching lower-ROI CLI or stdlib ergonomics.

---

## Non-Goals & Explicit Cuts (From Adversarial Review)

### Blocked / Impossible Without Separate Compiler or TCB RFCs
- **`DerefMut for Box<T, a>` (`lib/std/core/types.tersus:116-122`):** No `Addr::getRefMut` primitive exists; mutable writeback into ghost `Block<T, a>` requires new MIR + `lib/validation/` (TCB) modeling.
- **`SliceMut::splitAtMut` via `Block::split` (`lib/std/core/types.tersus:68-72`):** `SliceMut<T, r>` already exists (12 methods); `Block::split` consumes linear ghost `Block<T>` by value and cannot move out of `&mut List` or auto-`Block::join` on borrow end.
- **`Ref::map` / `RefMut::map` (`lib/std/cell/cell.tersus:460-515`):** `Ref<T>`/`RefMut<T>` carry typed `owner: &RefCell<T>` + `ghost perm: CellPerm<T>` (not type-erased). Keep `'a` parameterization standalone (or introduce a distinct `MappedRef<'a, Orig, U>` later).
- **`word`/`float` `const MIN/MAX`, `&'static RawWakerVTable`, and invariant `const` replacements:** `ConstVal` (`lib/elaborate/consteval.tersus:18-26, 182-229, 597-615`) lacks float variants, overflows/erases wide & typed ints (`U64`/`USize`/`I128`/`U128`, `I8`..`U32`), and has no fn-pointer / `&'static` struct promotion; `lib/elaborate/proofs.tersus` does not resolve `st.consts` inside `invariant [{ ... }]`. Requires a separate `consteval` + `proofs` compiler PR (2-seed bootstrap).

### Redundant / Over-Engineered / Negative ROI
- **`BorrowView` Lending GAT + 9 `*View` methods on `HashMap`/`HashSet`/`Interner`:** Duplicates shipped `Q: Hash + Equivalent<K>` + `ToOwned<K>` (`map.tersus:344-464`, `set.tersus:305-363`, `interner.tersus:59-98`). Retiring `*Str` + `internerstr` needs only `impl<'a> Equivalent<Str<'static>> for Str<'a>` (PR 9).
- **Phase 12 rebinding / `affirm live` in `lib/mir/encode/` (`splitNodeAt`) & `Cow::toMut`:** `splitNodeAt` (`encode/wire.tersus:211`) already receives disjoint `&penv.baseArena` and `extra` — plain Phase 10 `SplitNodeRef<'a, 'b>` / `id < size(base)` avoids Phase 12 dependency and `E1` validator proof overhead. `Cow::toMut` cannot use Phase 12 `&mut` rebind because `Cow<'a, T>` carries inner `'a` (plain Phase 10 works).
- **`ElfReader::readWindow<'a>` Lending GAT:** Only 2 impls (`File`, `SealedMemfd`); a 20-line concrete `BufferedElfReader<'r, R>` gets the same speedup with zero GATs (PR 8).
- **Stack-inlining `LangItems` (`lib/data/defs/defs.tersus:347-366`):** Collides with queued `MT-144`, saves ~30 trivial allocs, and risks 216-byte struct `llvm.memcpy` growth in `check-ir`.
- **Synthetic `lib/mir/` pass traits, `lib/validation/` (TCB) churn, `Context<'a>` (`std::task`), `std::sys::linux` `const` sweep, and `NoRef` thread/`async` boundary changes.**

### Already Landed / Stale (Verified on `master`)
- `HashMap::valueMutAt` (`map.tersus:302`) and `HashMap::lookupMut<Q>` (`map.tersus:369`) — already on `master` (unblocks PR 1 immediately).
- `lib/std/os/linux.tersus` `&Str` migration (merged in `MT-115` `33181a1e9`).
- `Slice`/`Str` by-value `Copy` sub-view decoupling (`self: Self` — superseded by queued `MT-124`/`MT-125`).
- `lib/mir/ownership/common.tersus:426` (`freshLocal` push loop), `lib/elaborate/state.tersus:845` (`protocolIs`, already zero-alloc), `lib/data/codec/codec.tersus:1282` (`intAt`, already borrows `&t.text`), `lib/data/reader/reader.tersus:2745` (`tokenizeStrictNumbersStr`, already single-pass over `&Str`), `compiler/compiler.tersus` `scanTokenTextStdMods` (no longer exists), `compiler/receipt/receipt.tersus:10` (`LinkUnit` no longer holds `FullProgram`/`mir`), and parser `tokSlice` (only 4–5 sites remain, not 28).

---

## Roadmap: 10 Small, Independently Landable PRs

### PR 1: `lib/mir/` Quick Allocation Wins (Phase 10 — Unblocked Today)
- **`lib/mir/link/merge.tersus:220, 226-229`:** Change `rowsOf` to return `&'a List<FullRecord>` and replace the inner-loop `MergeRows { origins: origins, ..out }` spread with in-place field mutation.
- **`lib/mir/copies/transform.tersus:142, 768, 776`:** Delete the 3 O(N²) `p4t* = clone((*st).*)` list-clone push loops.
- **In-place map mutations using existing `HashMap::valueMutAt` (`map.tersus:302`):** Convert ~25 hot `lookup → push → insert` sites across `moves/engine.tersus`, `reachability/prune.tersus:156, 159`, `link/merge.tersus`, `copies/finish.tersus`, and `encode/{analysis,checks,models,types}.tersus`.
- **Target:** `link_merge` (5.8M), `link_copies` (17.3M).

### PR 2: `lib/elaborate/` Arena Readers & `StrPair` Retiring `pairKey` (Phase 10 — Unblocked Today)
- **`StrPair<'a, 'b>` (`lib/elaborate/traits.tersus:331` + callers in `expr`, `callableargs`, `check`, `wire`, `checkghost`, `implchecking`, `exprmethods`, `state`):** Add a 15-line `struct StrPair<'a, 'b> { pub a: Str<'a>, pub b: Str<'b> }` implementing `Hash` (matching `(A, B)`'s `hashCombine(self.0.hash(), self.1.hash())` at `lib/std/ops/ops.tersus:239-251`) and `Equivalent<(String, String)>`. Retires all **46** `pairKey` double-`String` clones via existing `HashMap::lookupIndex<Q>` / `HashSet::contains<Q>` with zero `St` layout churn and zero nested maps. *(Coordinate `Str` by-ref vs by-value signatures if queued behind `MT-125`.)*
- **Zero-clone arena & AST readers:**
  - `lib/elaborate/state.tersus:764-779` & `lowerstate.tersus`: add `tyRef<'a>`, `nameStr<'a>`, `argsSlice<'a>`, `ltyRef<'a>`, migrating hot callers of `tyAt` (352 sites) and `tyOf` (23 sites).
  - `lib/elaborate/records.tersus:22-83` & `lowerbuild.tersus:11-44`: add `nodeRef<'a>`, `codecTypeRef<'a>`, `exprRef<'a>`, `stmtRef<'a>`, `nameStr<'a> -> CowStr<'a>` (513 `nameText` sites), and eliminate `clone(name)` inside `records.tersus:83`'s `while` loop.
  - `lib/elaborate/state.tersus:686-713`: eliminate `packTuples` full-list clone on push and `clone(name)` inside `packTupleVarLo`'s `while` loop.
- **Target:** **`fe_elaborate:validation` (54.2M / 3.63 GiB)**, `fe_lower:validation` (8.5M).

### PR 3: `lib/elaborate/` `St` Map Lookups & `Str` Helpers (Phase 10 — Unblocked Today)
- Convert read-only non-scalar `HashMap::lookup` clones (**218** sites: `traitFns`, `traitParams`, `traitSupers`, `templates`, `types`) to `lookupIndex` + `valueRefAt` / `lookupRef`.
- `lib/elaborate/core.tersus:707-763`: add `ctorInfoRef<'a>`, `typeCtorsRef<'a>`, `genericRef<'a>`.
- `lib/elaborate/state.tersus:837`: add `protocolStr<'a>` for the **96** `protocolName` call sites (`protocolIs` is already zero-alloc), plus `Str<'a>`/`Str<'static>` returns on `builtinKey`, `ownedParameter`, `baseNameOf`, `pathOf`, `functionOf`, `implFunctionPart`, and `CallView<'a>`.
- **Target:** **`fe_elaborate:validation` (54.2M / 3.63 GiB)**.

### PR 4: `lib/elaborate/` `&mut St` Direct Returns & `DeclTables` Split (Phase 10 — Depends on PRs 2–3)
- Incrementally convert hot helpers to take **`st: &mut St`** (never returning `(St, TE)` by value, which would copy 7,848-byte `St` and trip `frontend.ll`'s 128k `llvm.memcpy` ceiling!) and return `TE` / `List<TE>` / `FnSig` directly, removing the **289** `clone(st.{te,tes,fnSig,names})` scratch-register clones (`state.tersus:444`).
- Where `&mut St` conflicts with an active borrow of read-only declaration tables (`st.templates`, `st.traitFns`, `st.types`), split immutable `DeclTables` from mutable `InferSt` (field-splitting, not `affirm live`).
- Verify both `check-alloc` and `check-ir` (`llvm.memcpy` drop on `frontend.ll`).
- **Target:** **`fe_elaborate:validation` (54.2M / 3.63 GiB)**, `frontend.ll` IR size.

### PR 5: `lib/mir/copies/` + `lib/mir/mono/` Hot `TokenSpan<'a>` (Phase 10 — Unblocked Today)
- Introduce `struct TokenSpan<'a> { pub ts: &'a List<Token>, pub lo: Int, pub hi: Int }` in `lib/mir/full/tokens.tersus` (does not wait on `sliceGetRef`).
- Scope strictly to the two hot `check-alloc` passes first:
  1. `lib/mir/copies/types.tersus:9-239` (`substituteTypeInto` writing into `&mut List<Token>`, `collectRenames`), `copies/keys.tersus:55` (`copyLookupRef`), `copies/calls.tersus:338-520` (`Str<'a>`).
  2. `lib/mir/mono/functions.tersus:33-154` (`monoMatchWith<'a, 'b>`, `monoReturn`, `monoLocalIn`), `mono/tokens.tersus:7-50` (`monoLookup`).
- Defer cold `sliceTokens` passes (`validationmono/`, `pack/`, `reachability/`, `instances/`, `encode/analysis.tersus`, `moves/base.tersus`) unless `perf_guard ab` shows measurable gain.
- **Target:** **`emit_mono` (18.3M / 979 MiB)**, **`link_copies` (~17.3M)**.

### PR 6: `lib/mir/moves/` Borrow & Zero-Clone Cleanup (Phase 10 — Unblocked Today)
- Eliminate **~30+** `loopList* = clone(...)` clones across `moves/base.tersus` (`structFields`/`enumVariants`), `moves/engine.tersus` (`398, 511, 873, 1056, 1436, 1527, 1542, 1573, 2144, 2338, 2625, 3349`), and `moves/domain.tersus` (`735, 755, 930, 1091, 1176, 1271, 1284, 1312, 1471, 1510, 1999`).
- Add `localTypeRef<'a>` (`moves/base.tersus:2250`) and convert comparison-only `textAt` calls in `moves/engine.tersus` and `moves/liveness.tersus:229, 608, 633` to `textStrAt`.
- **Target:** `moves_check` runtime and allocations.

### PR 7: `lib/mir/encode/` + `lib/mir/emit/` Disjoint Views & `&mut` Threading (Phase 10 — Unblocked Today)
- **`lib/mir/encode/wire.tersus:211` (`splitNodeAt`, 77 sites):** Return plain Phase 10 `enum SplitNodeRef<'a, 'b> { Base { n: &'a AstNode }, Extra { n: &'b AstNode } }` (or `id < size(base)` fast-path) so `&penv.baseArena` borrows stay live across `splitAddPayload(&mut extra, ...)` with zero Phase 12 dependency and zero validator proof overhead in `E1`.
- Add `nodeRef<'a>` (`full/records.tersus:227`), `fieldsOfRef` (`encode/types.tersus:357`), `CtorView<'a>` (`verify/verify.tersus:234`), and scoped `peelClosureSig(ty: &Type) -> &Type from ty` (`ownership/rewrite.tersus:52`, `opt/copies.tersus:44` — scoped because `Deref::deref` returns `LScoped`).
- **`lib/mir/emit/{operations,values,functions,floats}.tersus`:** Thread `&mut Gen` to eliminate the **353** `clone(<g>.last)` calls (`operations.tersus` 281, `values.tersus` 38, `functions.tersus` 27, `floats.tersus` 7).
- **`lib/mir/encode/wire.tersus:720`:** Thread `&mut BuildState` + borrowed `ValidatorSymbol<'a>` key for `internSymbol`.
- **Target:** `val_encode`, `ir_fns`.

### PR 8: `compiler/` CLI & Wire-Codec Cleanups (Phase 10 + `const` — Unblocked Today)
- **`compiler/elf/elf.tersus:10, 120-147, 281-301`:** Add concrete `struct BufferedElfReader<'r, R: ElfReader>` (no Lending GAT) + `const ELF_NAME_CHUNK: Int = 4096;` eliminating ~40k `List<Byte>` allocs and ~20k `pread` syscalls per ELF audit.
- **`compiler/proof/proof.tersus:399-452` & `compiler/compiler.tersus:2338-2455`:** Add `EncodedFrameView<'a>` + `sha256Str` for text-pipe frame parsing/hashing, materializing owned `String` once at the `MpmcChannel<ValChunkWork>` `NoRef` boundary.
- **`compiler/bootstrap/bootstrap.tersus:476-581`:** Replace `fnBodies: List<String>` accumulation in `splitIrIntoChunks` with `(start, end)` / `Str<'a>` spans into `ir`.
- **`compiler/handoff/handoff.tersus:198, 551, 574, 594`:** Replace legacy `sliceReplyLines` with `Slice<'a, String>`.
- **`lib/data/codec/codec.tersus`:** Add `wordRefAt<'a> -> Parsed<Str<'a>>` + `&Str<'a>` `*FromWire` decoders where hot.
- *(Audit `StdLibCache` `sc.units` cold/text-path clones separately before adding `LinkUnitView<'a>`, since `finishLinkAndCheckSync` already moves `FullProgram` via `listPopValue`.)*

### PR 9: `lib/std/` Borrowed-Key Consolidation & `Str` Migration (After `MT-123`, `MT-124`, `MT-125`, `MT-131`, `MT-132`)
- Add `impl<'a> Equivalent<Str<'static>> for Str<'a>` (and `Equivalent<BoxSlice<T>> for Slice<'a, T>` if needed) — **zero Lending GATs, zero `*View` methods**.
- Migrate all callers of the 10 legacy `*Str` free functions (`map.tersus:752-859`, `set.tersus:652-701`, `prelude.tersus:14-15`) and `lib/std/internerstr/internerstr.tersus` to existing generic `HashMap`/`HashSet`/`Interner` `Equivalent`/`ToOwned` methods (taking by-value `Str<'a>` post-`MT-125`), then delete the legacy helpers.
- Migrate remaining `&String`-only wrappers in `lib/std/fs/fs.tersus` and `lib/std/process/process.tersus` to by-value `Str<'a>`.

### PR 10 *(Optional)*: Post-`MT-152` & Stdlib Ergonomics Polish (After `MT-117`, `MT-125`, `MT-135`, `MT-152`, `MT-153`)
- **`lib/mir/encode/lifetimes.tersus`** (lands in `MT-126`/`MT-152`): change `allocGhostEpoch` to `&mut BuildState, &mut List<EncStep> -> Int` + `Equivalent` lookup.
- **`lib/std/io/io.tersus:134`, `async/io.tersus:22`, `fs/fs.tersus:344`:** Add `sliceBytePtr` in `lib/std/core/storage.tersus` *(note: Side 1 of 3-side `validate-self`!)* and switch `Write::write` / `AsyncWrite::pollWrite` to by-value `Slice<'a, Byte>`. Add missing `'a`/`from self` annotations on `AsyncCursor`/`AsyncBufReader`/`AsyncBufWriter`.
- **`lib/std/cell/cell.tersus:460-625`:** Parameterize `Ref<'a, T>` / `RefMut<'a, T>` with explicit `'a` (without `map`).
- **Safe runtime `const` sweeps (no invariants, no `word`/`float`):** `lib/std/time/time.tersus` (`nsPer*`, `Duration::zero`), `sync/locks.tersus` (`maxLockReaders` runtime helper), `lib/mir/opt/arith.tersus:28-33` (`Int` caps), `lib/mir/copies/finishPack.tersus:19-22` (`const ...: Str<'static>`), `lib/elaborate/state.tersus` (`St.status` codes), and `lib/elaborate/consteval.tersus` caps.
- *(Optional follow-ups, each its own small PR)*: `MapEntry<'a, K, V>` (renamed to avoid colliding with existing `struct Entry<K, V>` at `map.tersus:17`), `Option`/`Result::{asRef, asMut}`, `Sequence::getMut` (explicitly migrating `examples/vec.tersus:39`, `tests/corpus/examples.tests:2848`, and 6 tests in `tests/corpus/sequence.tests`).

---

## Verification & Rollout Gates (Per PR)

1. **Hygiene & No Implicit Clones:** `python3 scripts/perf_guard.py lint --base origin/master` (0 anti-patterns, zero `..st` spreads) and `grep -c 'define .*@.*clone\.' tersus.ll == 0`.
2. **Performance & IR ceilings:** `python3 scripts/perf_guard.py check-alloc ./tersus`, `python3 scripts/perf_guard.py check-ir ./tersus` (verifying `llvm.memcpy` and IR-byte ceilings), and `python3 scripts/perf_guard.py ab --base-bin <master> --head-bin ./tersus` (matched hardware, `TERSUS_VAL_WORKERS=4`). Tighten `bootstrap/perf_budgets.json` when wins are significant.
3. **Self-hosting certification:** Cold build via `sh bootstrap/build.sh`, exact **`T2 == T3`** fixpoint, exact **`R2 == R3`** + `runtime.sha256` whenever `lib/std/sys/`, `lib/std/core/`, `lib/std/word/`, or `lib/std/prelude/` changes, and fresh uncached `validate-self` (required especially for any `lib/std/core/` Side-1 edit).
4. **Full test coverage:** All 16/16 corpus shards and dual-mode integration suites (`--freestanding-checked`, default freestanding, and hosted `os_threads_posix.tersus`).
5. **Merge Train discipline:** 2 independent adversarial subagent `APPROVE` reviews before Track 2 `SUBMIT`.
