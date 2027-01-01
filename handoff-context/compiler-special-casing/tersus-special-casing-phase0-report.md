# Tersus Special-Casing Removal — Phase 0 Report (Ordinary `List` Validation Spike)

**Date:** 2026-12-09
**Baseline:** `origin/master` `dec998e` (measured in an isolated Linux workspace, branch `sc-phase0-spike`)
**Parent plan:** `tersus-special-casing-removal-master-plan.md`

---

## Verdict: **RE-SCOPE PHASE 6 (Adopt `@model(sequence)` Validator Bridge Fallback)**

Validating user programs directly through an ordinary `OrdList<T>` struct's `Addr<T>`/`Block<T>` contracts (`l.len`, `at(l.blk, i)`) **fails both Phase 0 exit criteria**:

1. **Pass rate (`50.0%` direct vs `>=95%` gate):** Only **7 / 14** positive benchmarks validate directly as-is; **10 / 14** pass even after user-side contract/invariant/control-flow rewrites; **3 / 14** (`linked_list`, `stable_marriage`, `strings`) still fail due to validator/encoder limits; and **`impl Clone`**, **`impl Eq`**, and **`Sequence::getRef`** cannot validate or type-check at all on an ordinary `{ addr, len, cap, ghost blk }` struct. Soundness on negative tests holds (**6 / 6** rejected).
2. **RSS & runtime (`+23.3%` RSS / `+24.8%` wall time vs `+15%` gate):** Uncached user-code validation exceeds the `+15%` RSS and runtime budget on **13 / 14** benchmarks (`ghost-data` MIR grows **1.26x–1.33x**), and the 10-clause `Block` invariant saturates `goalSlice`'s `lastRung = 1024` budget on programs as small as 6 lines (`frame_facts`).

**Decision:** Re-scope Phase 6 to the master plan's fallback design — make `List<T>` and `Box<T>` 100% ordinary `Addr`/`Block` structs across elaboration, MIR, ownership, optimization, and LLVM emission (still deleting `Type::TList`, `Type::TBox`, `mir/lists`, `opt/collections`, `extractNativeStorage`, `Box<Array<T>>` conflation, and all 17 hardcoded `std$core$storage$*` names), add `Addr::getRef` + fix `proofs.tersus:774`, and introduce a single general **`@model(sequence)`** validator bridge attribute.

---

## 1. Baseline Measurements (`dec998e`)

| Target | Result | Wall Time | Peak RSS |
|---|---|---|---|
| `tests/corpus/examples.tests` (cold cache, incl. validator cert) | 138 passed, 0 failed | 8m58.30s (test: 476s) | 1,081,400 KiB (1.03 GiB) |
| `tests/corpus/sequence.tests` | 134 passed, 0 failed | 5m47.88s (test: 347s) | 148,316 KiB (145 MiB) |
| `tests/corpus/strings.tests` | 173 passed, 0 failed | 8m17.41s (test: 496s) | 146,608 KiB (143 MiB) |
| `tests/corpus/hashmap.tests` | 30 passed, 0 failed | 1m33.94s (test: 93s) | 152,916 KiB (149 MiB) |
| `./tersus validate-self` (uncached 3-side self-check) | `VALIDATOR_SELF_CHECK_OK` | 1m01.83s (74.6s user) | 1,082,612 KiB (1.03 GiB) |
| `OrdList<T>` module alone (20 storage fns + `Drop`, zero `List` magic) | **OK** | 3.56s | 152,648 KiB (149 MiB) |

---

## 2. Benchmark Results: `List<T>` vs `OrdList<T>` (Uncached User-Code Runs)

Both columns run `./tersus check` with stdlib/ordlist verdicts pre-warmed and zero user-code verdict cache.

### Positive Benchmarks (14 total)

| Benchmark | `List<T>` (Time / RSS) | `OrdList<T>` Direct | `OrdList<T>` Time / RSS (Delta) | After Tweaks / Isolation | Root Cause(s) |
|---|---|---|---|---|---|
| `build_list` | OK · 3.02s / 128.8 MB | **FAIL** | 3.83s / 159.7 MB (+26.8% / +24.0%) | **OK** w/ `affirm out.len = i;` (3.63s / 158.8 MB) | `loopInference` hardcodes `-13` |
| `update_list` | OK · 2.95s / 127.5 MB | **FAIL** | 3.75s / 161.1 MB (+27.1% / +26.4%) | **OK** w/ `affirm out.len = a.len;` (3.73s / 160.0 MB) | `loopInference` hardcodes `-13` |
| `safe_access` | OK · 3.06s / 127.2 MB | **OK** | 3.58s / 156.2 MB (+17.0% / +22.8%) | — | — |
| `element_facts` | OK · 2.96s / 127.9 MB | **OK** | 3.63s / 158.6 MB (+22.6% / +24.0%) | — | — |
| `forall_facts` | OK · 2.95s / 128.6 MB | **OK** | 3.62s / 159.9 MB (+22.7% / +24.4%) | — | — |
| `frame_facts` | OK · 3.06s / 128.7 MB | **FAIL** (`slice capped`) | 5.17s / 157.1 MB (+69.0% / +22.1%) | **OK** w/ `affirm c.len = 4;` (3.58s) OR `SlimList` (3.10s / 134.0 MB) | 10-clause `Block` invariant blows `lastRung=1024` |
| `list_methods` | OK · 2.98s / 128.4 MB | **OK** | 3.92s / 159.3 MB (+31.5% / +24.1%) | — | — |
| `generic_lists` | OK · 3.03s / 129.1 MB | **OK** | 3.78s / 161.3 MB (+24.8% / +24.9%) | — | (weakened postcondition; no `Clone` `=`) |
| `linked_list` | OK · 3.50s / 133.5 MB | **FAIL** (`slice capped`) | 4.42s / 164.3 MB (+26.3% / +23.1%) | **FAIL** even on `SlimList` (4.24s / 136.4 MB, 5th forall) | Invariant bloat + 5x `-30` ranges vs `-16`/`-17` writes |
| `stable_marriage` | OK · 14.21s / 195.8 MB | **FAIL** (`unmodeled op`) | 4.41s / 259.0 MB (aborts pre-val / **+32.3% RSS**) | **FAIL** (blocked in encoder on guarded `at()` forall) | `proofs.tersus:774` rejects `Assume` from `arraySizeSteps` |
| `vec` | OK · 3.39s / 140.0 MB | **OK** | 3.83s / 159.3 MB (+13.0% / +13.8%) | — | (without `Sequence`/`Growable` trait) |
| `hashmap` | OK · 3.26s / 133.2 MB | **FAIL** (`index.len >= 1`) | 4.13s / 163.2 MB (+26.7% / +22.5%) | **OK** w/ early-return rehash (4.11s / 164.4 MB) | `joins.tersus` doesn't hull struct `.len` across `if` |
| `strings` | OK · 3.04s / 133.8 MB | **FAIL** (`i <= b.bytes.len`) | 3.72s / 160.7 MB (+22.4% / +20.1%) | **FAIL** after `n = b.bytes.len` (`slice capped` on 5 pushes); **OK** on `SlimList` (3.04s / 131.4 MB) | Nested field invariant not assumed pre-projection + invariant bloat |
| `validation_fn` | OK · 3.36s / 134.6 MB | **OK** | 4.21s / 165.9 MB (+25.3% / +23.2%) | — | — |
| **Totals** | **14 / 14 (100%)** | **7 / 14 (50.0%)** | **Med. +24.8% time / +23.3% RSS** | **10 / 14 (71.4%)** w/ tweaks; **0/3** on `Clone`/`Eq`/`getRef` | |

`ghost-data` MIR size grows **1.26x–1.33x** (`build_list`: 920 KB → 1,222 KB; `frame_facts`: 916 KB → 1,211 KB; `validation_fn`: 1,198 KB → 1,507 KB).

### Negative Soundness Tests (6 / 6 Rejected)

All 6 ported negative tests (`get_out_of_range`, `first_of_empty`, `forall_invariant_gap`, `frame_changed_index`, `push_size`, `set_out_of_range`) were cleanly rejected with the expected contract violations.

### Core Trait / Language Feature Checks on `OrdList<T>`

| Feature | Result | Failure |
|---|---|---|
| `impl<T: Clone> Clone for OrdList<T>` (`affirm return = self;`) | **FAIL** | `Could not prove: return = self` |
| `impl<T: Eq> Eq for OrdList<T>` (`affirm return = (self = other);`) | **FAIL** | `Could not prove: return = (self = other)` |
| `Sequence<T>::getRef(&Self, Int) -> &T from self` | **FAIL** | `&Addr::get(...)` refused (`& is to a place`); local temp refused (`not a reference from self`) |
| `for x in xs` | **OK** only with inherent `size`/`get` (`T: Clone`) | No `&T` iteration without `getRef` |
| Structural `shrinks xs` (`drain(ordPop(xs))`) | **FAIL** | Must write `shrinks xs.len` explicitly |
| Field move out of `Drop`-holding struct (`bytes = a.bytes;`) | **FAIL** | Must destructure (`OrdString { bytes: bytes } = a;`) |

---

## 3. Root-Cause Breakdown

`at(blk, i)` already lowers to `-14(blockcontents(blk), i)` and `forall j in lo..hi: at(a.blk, j) = at(b.blk, j)` lowers to `-30` (`sequencefacts.tersus:169`), which is why 7/14 benchmarks passed immediately. The remaining failures fall into three categories:

1. **Fundamental semantic blockers (cannot be fixed by solver tweaks):**
   - **Structural vs. extensional equality:** `=` on a struct checks equality of all 4 physical fields (`addr`, `len`, `cap`, `blk`). `ordClone` allocates a fresh `addr`/`blk`, and equal lists can have different `addr`/`cap`, so `Clone` (`return = self`) and `Eq` (`return = (self = other)`) are semantically false in the physical `Addr`/`Block` model.
   - **In-place element borrowing:** `Addr::get(p, i, b)` returns `T` by value (`builtintable.tersus:623`), not `&T from b`. Without an `Addr::getRef` primitive, `Box::deref`, `Sequence::getRef`, `HashMap::lookupRef`, and `for x in &l` cannot borrow elements in place.
2. **Validator/encoder limits and invariant bloat:**
   - **10-clause `Block` invariant overflows `goalSlice` (`lastRung = 1024`, `execution.tersus:808`):** Controlled `SlimList` isolation (removing the 9 physical `Block` invariant clauses while keeping identical `at(blk, i)`/`-30` postconditions) immediately flipped `frame_facts` (FAIL 5.17s → OK 3.10s / 134 MB) and 5-push `strings` (FAIL 4.18s → OK 3.04s / 131 MB).
   - **Split `-30` ranges vs. native `-16`/`-17` writes:** Even on `SlimList`, `linked_list::insertAfter` hits `slice capped` because `ordPush`/`ordSet`/`ordSet` emit 5 `-30` ranges through `blockcontents(field:blk(...))`, exhausting `joins.tersus:91`'s `rangeTried < 2` cap.
   - **Encoder bug at `lib/mir/encode/proofs.tersus:774`:** `checkForallGuard` rejects `ExecutionStep::Assume` emitted by `arraySizeSteps` (`wire.tersus:510-520`) for `at(blk, i)` inside guarded `forall`/`=>` proofs, aborting `stable_marriage` before validation.
   - **Hardcoded `-13` (`size`) assumptions:** `loopInference.tersus` (`26, 48, 199, 239, 261`), `differences.tersus:340`, `linear.tersus:141`, `joins.tersus:743-772`, `evaluation.tersus:327-398`, and `context.tersus:482` recognize `-13` rather than struct `.len` fields.
3. **Ergonomic gaps:** `at(l.blk, i)` leaks the internal ghost `blk` field into every user contract and error message.

---

## 4. Phase 6 Re-Scope Recommendation

Adopt the fallback architecture in `tersus-special-casing-removal-master-plan.md`:

1. **Ordinary `List<T>` and `Box<T>` everywhere in elaboration, MIR, ownership, opt, and LLVM emission:**
   - Add `Addr::getRef(p: Addr<T>, i: Int, ghost b: Block<T>) -> &T from b` so both `Box<T>::deref` and `List<T>::getRef` borrow in place.
   - Fix `lib/mir/encode/proofs.tersus:774` (`checkForallGuard`) to accept `ExecutionStep::Assume` from `arraySizeSteps` (matching `templatenodes.tersus:60`).
   - Delete `Type::TList`, `Type::TBox`, `lib/mir/lists/`, `lib/mir/opt/collections.tersus`, `extractNativeStorage`, `Box<Array<T>>` conflation, and all 17 hardcoded `std$core$storage$*` names.
2. **General `@model(sequence)` validator bridge attribute:**
   - Inside its defining module (`std::core::storage`), `List<T>` validates physically against `Addr<T>`/`Block<T>`, proving each operation meets its sequence contract.
   - At callers, the encoder maps `@model(sequence)` operations to the validator's sequence theory (`-12..-18`, extensional `=`), keeping `size(l)`/`get(l, i)` ergonomics, `Clone`/`Eq` extensionality, zero `l.blk` leakage, and zero RSS/time regression.
