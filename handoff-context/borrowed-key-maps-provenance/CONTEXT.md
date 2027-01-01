# Borrowed-Key HashMaps & Checked Borrow Contracts — Handoff Context

**Date:** 2026-12-31  
**Base commit for code branches:** `e3795542bba811247079e0766fbc9875b67d79f1`  
**Context branch base:** `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`

## 1. Branch & Commit Mapping

| Branch | Commit SHA | Base | Status |
|---|---|---|---|
| `handoff/work/72bdc98f/t1-checked-borrow` | `7638d2eea534894768d297ef1fe6b50c861d16e8` | `e3795542bba8` | **Complete & certified** (inert T1; SPEC + QUALITY PASS; `T1 == T2` fixpoint; 9,246/9,246 corpus; 94/94 integration; `check-alloc` + 4-worker `ab` + `check-ir` + `check_format` + strict lint PASS) |
| `handoff/work/72bdc98f/t2-direct-provenance` | `1a4692eb5f9e317b942346717693357957d8caa1` | `7638d2eea534894768d297ef1fe6b50c861d16e8` | **WIP (T2 fix round 1)** — inert direct-return provenance; proves real `HashMap::valueMutAt`; 110/110 provenance tests; 5 scoped review items being fixed in round 2 |
| `handoff/context/borrowed-key-maps-provenance` | *(this branch)* | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` | Design spec, 6-task plan, C4 Python reference model, and this handoff context |

## 2. Problem & Validated Immediate Workaround (1BRC)

Goal: make chunk-local `HashMap<Str<'a>, Stats>` updates work without copying station names or probing twice on a hit.

- **Root cause:** General `MirMoves` call-boundary limitation (reproduced on a plain struct with `&mut Stats from self`, without a map). Nested loans of `self` (e.g., the backing chunk behind stored `Str<'a>` keys) are pooled into both lifetime dependencies and possible write targets.
- **Validated 1BRC workaround on current `master`** (using landed `HashMap::setValueAt`, PR #754):
  ```tersus
  ix = m.lookupIndex(&key);
  if ix >= 0 && ix < m.size() {
      prev = *m.valueRefAt(ix);
      m.setValueAt(ix, add(prev, temp));
  } else {
      m.insert(key, one(temp));
  };
  ```
  Note: after PR #716 (checked `Int` arithmetic), `add` needs overflow proofs or explicit saturating/wrapping arithmetic.
- **Unrelated issue (out of scope):** `MapEntry::andModify` had a separate implicit-copy bug on `oldEntry` in `modifyValueAt`; MT-542 replaces `get(es, idx)` with `ghostEntryAt(&es, idx)`.

## 3. Six-Task Redesign Architecture

Separate three facts in `MirMoves`:
1. **Access target:** what a returned reference can actually modify.
2. **Exclusive ownership:** which owner remains locked against competing mutations.
3. **Lifetime dependencies:** which backing storage must remain alive.

| Task | Scope | Status |
|---|---|---|
| **T1** | Split internal borrow facts without changing acceptance (producer-time attribution, both generic store routes from one pre-call snapshot) | **Complete & certified** (`7638d2eea534894768d297ef1fe6b50c861d16e8`) |
| **T2** | Prove direct return storage provenance (`OwnStorage(formal, exclusive, result type)` vs `Unknown`) from completed non-stub MIR, still inert | **WIP** (`1a4692eb5f9e317b942346717693357957d8caa1`, fix round 2 underway) |
| **T3** | Deliver verified immutable contracts across module boundaries before consumer move checking, still inert | Not started |
| **T4** | Activate verified direct returns (first observable win: direct `HashMap::valueMutAt` on `HashMap<Str<'a>, Stats>`) with `InteriorStore`, `InvariantPair`, and `ReturnEscape` gates | Not started |
| **T5** | Track per-variant `Option<&mut T>` loans and verified discriminants (`ArmFacts`) | Not started |
| **T6** | Transfer owned carrier dependencies (`MapEntry`) and verified conditional store effects (`StoreContribution`) | Not started |

## 4. Task 1 Certified Details (`7638d2eea534894768d297ef1fe6b50c861d16e8`)

- **Model-first design:** Validated first in the standalone Python C4 reference model (`./oracle/`), which passed **157,091 ordered pairs** and **35,890,541 ordered triples** across 6 bounded closed families plus 4,287 route checks before native implementation.
- **Verification on `e3795542bba8`:**
  - Independent `SPEC: PASS` + `QUALITY: PASS`.
  - Bootstrap fixpoint `T1 == T2` byte-identical (seed SHA-256 `661d734b6feb649e56b6909099b2e58642421f0a49e4703b4b1419e5c639322c`); runtime pin unchanged (`80847128a4da080d75627f5eafa1441bcbbba59f1a9aacd90f640c2b06c34f91`).
  - `validate-self`: `VALIDATOR_SELF_CHECK_OK 32575c14ca16a85a`.
  - Full 16-shard corpus: **9,246/9,246** matching stock per-shard `(name, status, detail)`, zero verdict changes; focused borrow + map suites **569/569 + 70/70** in both default and `--freestanding-checked`.
  - Full default integration: **94/94** across **10/10** buckets; `mir_join_child` passes normal and forced (`TERSUS_INPROC_WORKERS=0`). Checked units 8/8, guide doctests 137/137, manifest 20/20, `No assumptions`.
  - Runtime perf: `check-alloc` PASS (13 driver + 6 corpus); matched 4-worker `ab` PASS (`59.13s -> 57.46s`, RSS `+0.3%`, `moves_check` `+8.5%`, allocs `+5.7%`).
  - Static emitter IR ceiling bump (owner-approved): `emitter.max_bytes` `62,809,702 -> 63,200,000` (measured `62,939,173`), `emitter.max_memcpy` `73,100 -> 74,000` (measured `73,603`), zero structural `clone.*` helpers. `check-ir`, `check_format.py`, and `perf_guard.py lint --base origin/master --strict-base` all PASS.
  - **Pre-existing unwaived stock failure:** Forced `TERSUS_INPROC_WORKERS=0` runs of `mir_passes_and_cli_p2:checked` and `mir_passes_cli_subproc:checked` fail at `check-spawns` on **both** pristine stock `e3795542bba8` and T1 head (1 MB MIR text-record limit).
  - **Deferred T1 minors:** unused `skip` parameter / discarded blocked deliveries in `borrowwalk.tersus`; avoid redundant slot-binding clones and block-offset scans in `borrowstore.tersus` / `borrowtransfer.tersus`; assert exact diagnostic multiplicity on swap/bare-take controls in `mir_join_child.tersus`.

## 5. Task 2 Current Status (`1a4692eb5f9e317b942346717693357957d8caa1`) & Remaining Fix-Round-2 Items

T2 adds `tersus/lib/mir/moves/provenance.tersus` (`directReturn`) and `tersus/tests/integration/mir_direct_provenance.{py,tersus}`.

- **Already verified in fix1 (`1a4692eb5f9e317b942346717693357957d8caa1`):**
  - Proves real completed `HashMap::valueMutAt` MIR: `OwnStorage(self, exclusive, mutref param "V" type)`.
  - **110/110** provenance checks pass in default and forced worker modes (74/110 on initial Stage 1).
  - **26/26** single-guard mutation builds detected; zero precision regressions across 46 std/data/mir units and 259 corpus units.
  - Closed 5 of 8 initial spec review findings: `swapRef`/destructive `listop` refusal, `forall` exclusion in `evidenced`, `specMutParams`/`specFrom` consistency checks, `const bool` forwarding args, and isolated negative controls.
- **5 remaining scoped spec-review items (in progress for T2 fix2):**
  1. **Blocker — Predecessor-order dependence in lent-view tracking (`provenance.tersus:368–445`):** Track must-agree return origin separately from monotone `mayLent` so joining two different exclusive formals (`xs` vs `ys` -> `-1`) does not erase lentness before a consuming `get` + `use`. Test both switch successor orders (`2 1` and `1 2`).
  2. **High — Destructuring takes (`provenance.tersus:360–394`):** Fail closed on non-Copy `readfield`/`tupleindex` from a `Destructure` local without waiting for a later `use`.
  3. **High — Lifetime-only generic fallback (`provenance.tersus:165–222`):** Require `!d.isGeneric` for the zero-arg nongeneric layout fallback (handles lifetime-only generics like `H<'a>` whose erased instance key equals their base key).
  4. **High — Unbound intermediate parameters (`provenance.tersus:113–257`):** Check instantiated intermediate field types (e.g. `Bag.items` `List` region) against the caller's binder environment so unbound `rparam`/`lparam` after `instantiateFieldsAt` returns `Unknown`.
  5. **Medium — Structural `Copy` for tuples/arrays (`provenance.tersus:311–393`):** Classify Copy tuples and arrays structurally (matching `lib/mir/moves/types.tersus:328–346`) without trusting the `copies` trailer alone for generic aggregates, restoring valid forwarding of `*o: (Int, Int)`; add a `for_source` read control.

## 6. Next Steps on Resumption

1. Finish the 5 T2 fix2 items above, run scoped SPEC re-review + independent QUALITY review, then run T2 rebuilt-head certification (repinning seed + fixpoint + 16-shard corpus + integration + `check-alloc`/`ab` + `check-ir` + strict lint).
2. Rebase T1 + T2 onto latest `master` as needed before starting **T3** (cross-module verified contract handoff) and **T4** (activating direct returns including `HashMap<Str<'a>, Stats>::valueMutAt`).
3. Continue **T5** (optional variant correlation) and **T6** (`MapEntry` owned carrier transfers & conditional store effects).

## 7. Files in This Context Directory

- `CONTEXT.md` — this handoff summary
- `design-spec.md` — authoritative `tenx/v1` design specification (REQ-001–004)
- `implementation-plan.md` — 6-task implementation & verification plan
- `oracle/` — standalone Python C4 reference model and `vectors.json`
