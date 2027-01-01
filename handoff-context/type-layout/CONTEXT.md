# Tersus Type Layout & Soundness Fixes — Handoff Context

**Snapshot date:** 2027-01-01 (against `master` `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`)

All **10 steps of the Type Layout Plan (rev 2)** (see `PLAN.md` in this directory) and **5 prerequisite / related soundness fixes** are implemented, full Stage-A certified, and 2x independently cross-family reviewed (`PASS`) with zero new `assume`/axioms and zero `perf_budgets.json` budget raises. A 6th soundness fix (`mut-holder-lending-soundness`) is currently in progress.

---

## Design Principles & Hard Constraints

- **Strictly general rules — never keyed on type names (`Option`, `Box`, etc.):**
  - **Rule 1 (Step 5):** Non-`@repr(C)` structs, tuples, and enum payloads are packed by ascending field alignment (ties broken by declaration order). `@repr(C)` structs keep declaration order via `DefTable` (`defBaseHasAttrIdent`).
  - **Rule 2 (Step 6):** Enum tag width is `i8` for `<= 256` variants (0/1-variant enums keep `i8`), `i16` for `257..=65,536`, `i32` beyond. Each variant is packed separately right after the tag; tag comparisons and switches use native width without widening.
  - **Rule 3 (Steps 9–10):** Any 2-variant enum (1 empty variant, 1 payload variant with `>= 1` field) drops its explicit tag when a payload field (direct or nested through structs/tuples, first in declaration order) is guaranteed non-null (`&T` / `&mut T` in Step 9; top-level `affirm <field> != Addr::null();` on a direct non-ghost `Addr<T>` field recorded via compiler-private unforgeable `@$nonNullField` in Step 10) and the tagless layout is strictly smaller.
    - Excluded from niche eligibility: `Type::TUninit`, `@lang("raw_cell")`, `@sharedMutable`, `@$localInvariant` / `@$atomicInvariant`, inner enums (`Option<Option<...>>`), bare `Addr<T>`, `TBoxedClosure`, `TFn`.
    - Register passing preserves LLVM `ptr` provenance identically in `emit` and `nativeCallShape` via byte-level `markRegBytes`.
    - `recordStructNonNullFields` ignores fields shadowed by an earlier `define <field> = ...;` (`AssignProofVar`) in `invariant [{ ... }]` and deduplicates repeated `affirm` clauses.
- **Zero soundness shortcuts:** Zero new `assume` or axioms in compiler or stdlib; zero `perf_budgets.json` raises on any PR; `nativeFingerprint` bumped monotonically (`v2` Step 5, `v3` Step 6, `v4` Step 9, `v5` Step 10).
- **Seed policy:** `MT-589` changes `runtime.ll` (two-seed: `tersus.sha256` + `runtime.sha256`, `checkedFree(0)`). All other branches leave `runtime.ll` unchanged (`tersus.sha256` only).

---

## Complete Branch & Status Map (`weirdev/tersus`)

### Merged on `master`
| Scope | PR / Merge | Master Commit | Summary |
|---|---|---|---|
| **Layout Steps 1 + 2 + 3** (`MT-552`) | PR #818 | `cfac5589b63c` | Unified `FrameLayouts` offsets/tags (`lib/mir/abi/layout.tersus`), centralized all 7 enum tag IR sites (`lib/mir/emit/tags.tersus`), unified `LayoutGraph` + `Block::cast` (`lib/mir/erase/erase.tersus`) + memory-order `flattenRegWords`. `11/11` byte-identical IR, `22/22` green CI. |

### Ready & Backed Up on GitHub (`handoff/mt/*`)
| Train ID | GitHub Branch | Head SHA | Base SHA | Dependencies | Status & Highlights |
|---|---|---|---|---|---|
| **MT-542** (3-PR Car 1) | `handoff/mt/MT-542-car-repr-c-recursive-assoc-proved-code` | `96aa95a88fc739ae065416d900028b171f0a01ea` | `384153aa` | none | **Step 4 (`@repr(C)`) + `recursive-assoc-struct` + `prove-every-emitted-function`.** `9,890/9,890` corpus, `663 KB` `frontend.ll` headroom, `51 KB` `emitter.ll` headroom. Zero code conflicts on `e88b9a2e`; fast rebase onto `e88b9a2e` + final delta check currently finishing (will update branch when done). |
| **MT-589** (4-PR Car 2, PR #848) | `handoff/mt/MT-589-car-addr-eq-null-perm-uninit-circular` | `e2fe28d27f7bcf2c3015777aac595a71413c82e1` | `41daf553` | none | **`addr-equality-soundness` (`MT-519`) + Layout Step 8 (`MT-554`, non-null permissions, two-seed `checkedFree(0)`) + Layout Step 7 (`MT-520`, `Uninit` visibility) + `no-circular-proof-calls` (`MT-553`).** Two-seed `T1==T2 R1==R2`, all 28 delta corpus suites + member suites green, 3-round car-level adversarial review PASS (0 new findings). |
| **MT-594** (PR #851) | `handoff/mt/MT-594-extern-fn-not-pure` | `706aa10042ad736ecd22a4edcbf2e024dd50b29b` | `0d9b4cd7` | none | **`extern fn`, implicit `Drop`, `TVariant`, boxed `Closure` capture drops, `DynBox`, `Addr::dropValue`/`dropRange`, and custom `Allocator::free` (`Drop`/`Atomic*`) treated as impure in proofs.** `9,212/9,212` corpus (`64/64` new `extern purity` tests; `54/54` soundness exploits fail on base), `10/10` integration buckets, 2x PASS (4 rounds). |
| **MT-555** | `handoff/mt/MT-555-layout-step5-reorder-fields` | `3fda21cc10e7393746ead9716f92611c9d4998e2` | `240127f8` | `MT-542` (`MT-552` merged) | **Layout Step 5 (field reordering).** Note: branch currently has Step 4 commit `240127f8` beneath Step 5 commit `3fda21cc`; drop the Step 4 commit when rebasing after `MT-542` merges. `Header` `24 -> 16 B`, `(Byte, Int, Byte)` `24 -> 16 B`, `@repr(C)` stays `24 B`, `nativeFingerprint` v2, `9,245/9,245` corpus, 2x PASS. |
| **MT-556** | `handoff/mt/MT-556-layout-step6-narrow-tags` | `303873b132ca82024b83e2b0bf3e312a25d7` | `3fda21cc` | `MT-555` | **Layout Step 6 (narrow enum tags).** `Option<Byte>` `8 -> 2 B`, `Small3`/`Single` `4 -> 1 B`, `Wide`/`RevWide` `24 -> 16 B`, `tersus.ll` shrank, 256/260/65536/65537-variant enums verified with native-width switches, `nativeFingerprint` v3, `9,254/9,254` corpus, 2x PASS. |
| **MT-557** | `handoff/mt/MT-557-layout-step9-niche-tags` | `6a60b13dda7e418a8194223b8435d398de1ec073` | `c66e9f3c` | `MT-556`, `MT-589` | **Layout Step 9 (`&T`/`&mut T` non-null pointer niches).** Note: branch currently has Step 7 commit `c66e9f3c` beneath Step 9 commit `6a60b13d`; drop the Step 7 commit when rebasing after `MT-589` merges. `Option<&Int>` / `Option<&mut Int>` `16 -> 8 B` (`{ ptr }`), `Option<(Int, &Int)>` `24 -> 16 B` (`{ i64, ptr }`), byte-level `markRegBytes`, `castLayoutAtIn` ghost skipping, `nativeFingerprint` v4, `9,274/9,274` corpus, `ab -6.6%`, 2x PASS. |
| **MT-593** | `handoff/mt/MT-593-layout-step10-invariant-niches-box` | `cec364defdd500651299a024dfcab07be15e3539` | `6a60b13d` | `MT-557` | **Layout Step 10 (invariant niches + `Box<T>`).** `Option<Box<Int>>` / `Option<Box<Empty>>` / `Option<Handle>` `16 -> 8 B` (`{ ptr }`), `Option<(Int, Box<Int>)>` `24 -> 16 B`, `@$nonNullField` with `AssignProofVar` shadowing guard + dedup, `Box::new` trap-on-null + `sDynSingleSlotBlockClauses`, `nativeFingerprint` v5, `9,284/9,284` corpus, `ab -3.9%`, 2x PASS (0 findings). |


### In-Progress Work
- **`MT-542` rebase onto `e88b9a2e`:** Finishing strict Lean Stage B on `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` (0 code conflicts) + Round 6 delta check on the `384153aa` `invariantFree` merge. Will force-update `handoff/mt/MT-542-car-repr-c-recursive-assoc-proved-code` when complete.
- **`mut-holder-lending-soundness`** (target branch `handoff/work/type-layout/mut-holder-lending-soundness`, base `d9e60aee`): Fixing the two remaining pre-existing MIR-encoder soundness bugs not covered by any PR in the train:
  1. `View { p: &mut Pos } + kr(m)` struct-invariant bypass (`observedIgnoringExtractedMutLeaf`, `lib/mir/encode/references.tersus`).
  2. Lifetime-only `&mut` lending via wrapper structs/tuples/enums (`RefBox<'a>`) without a `from` clause.
  *(Note: the `lib/mir/opt/arith.tersus:340` `FromByte` range bug is already addressed by `MT-485`, and the non-generic `RawCell` lost-write bug is already fixed in `MT-542`.)*

---

## Exact Next Steps to Resume & Land Everything

1. **Land `MT-542` (Car 1)** and **`MT-589` (Car 2, two-seed)** onto `master` (in either order; both have zero remaining dependencies).
2. **Land `MT-594` (`extern-fn-not-pure`)** onto `master` (independent; zero dependencies).
3. **Fold Layout Steps 5 + 6 + 9 + 10 into one 4-PR Train Car** once `MT-542` and `MT-589` are on `master`:
   - Cherry-pick strictly the 4 single commits in order:
     1. Step 5 (`3fda21cc10e7393746ead9716f92611c9d4998e2` — drop its parent Step 4 commit `240127f8`, already in `MT-542`)
     2. Step 6 (`303873b132ca82024b83e2b0bf3e312a25d7`)
     3. Step 9 (`6a60b13dda7e418a8194223b8435d398de1ec073` — drop its parent Step 7 commit `c66e9f3c`, already in `MT-589`)
     4. Step 10 (`cec364defdd500651299a024dfcab07be15e3539`)
   - Drop `tersus/bootstrap/tersus.sha256` from commits 1–3; run `T0 -> T1 -> T2` (`T2 == T3` since compiler layout changes!) and pin bare 64-hex `tersus.sha256` on commit 4 only (`runtime.ll` unchanged).
   - Run full Stage A (`validate-self`, 16-shard corpus, 10 integration buckets, `check_format.py`, `perf_guard.py lint --strict-base`, `check-ir`, `check-alloc`, `ab`) + 1 cross-family car-level adversarial review, then land as one PR.
4. **Finish, review (2x cross-family), and land `mut-holder-lending-soundness`.**

---

## Optional Future Follow-Ups (Beyond Plan rev 2)

- **Tag-range / boolean niches:** Extend Rule 3 from null (`0`) on non-null pointers to invalid bit-pattern ranges (`Bool` `2..=255`, `N`-variant enum `N..=255`), shrinking `Option<Bool>` (`2 -> 1 B`), `Option<SmallEnum>` (`2 -> 1 B`), and `Option<Option<SmallEnum>>` (`3 -> 1 B`) with zero type-name special-casing.
- **0-byte tags on 1-variant enums:** Step 6 intentionally kept 1-byte tags on 0/1-variant enums; dropping the tag on single-variant enums is a small standalone follow-up.
- **`emit` vs `nativeCallShape` parity on pointer-bearing tagged enums:** Align the pre-existing fallback where `emit` uses `[N x i64]` while `nativeCallShape` uses `Indirect` on unflatten-able pointer-bearing tagged enums.
