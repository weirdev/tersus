# Dynamic Types & Trait Contract Refinement — Handoff Context

## Overview

Implementation of the Tersus **Trait Contract Refinement & Constructive Interface Implication** plan (`trait-contract-refinement-plan-v6.md`, 28 review units: `1a`, `1b`, `2`, `3a`, `3b`, `4a`, `4b`, `5`, `6a`–`6c`, `7a`–`7b`, `8`, `9a`–`9c`, `10a`–`10h`, `11a`–`11b`).

Key finalized architectural choices (v6):
- Independently nameable refining subtraits (`fn override compute(...)`) with **complete contracts** at every level, substitutability on every edge (`P => P'`, `P /\ Q' => Q`), preservation of caller-visible `define` exports, and full-domain child definedness checks.
- **Alternative B (Constructive Interface Implication):** make logical interface implication `D: I` constructive for all valid dynamic views (including associated-type equality forgetting, e.g. `Producer<Out = Int> -> Producer`), using stable physical vtable ordinals with demand-driven slot population, canonical same-address weakening, `intrinsic::dynProjectTable`, compile-time `D != I` for `From` coherence, and ordinary ghost trait `Payload` (no new `LangItem`). Gate representation generalization on isolated end-to-end experiment **Unit 10c.1** before **Unit 10c.2**.
- **Identity separation:** `MethodRoot` = `(declaring method, receiver, normalized positional args)`; `QueryId` = `(declaring method, normalized positional args, method substitutions)`; `View` = static interface + equalities + predicates + contract; `Provider` = exact selected impl/adapter.

## Branch & Commit Mapping (base `master` = `e3795542bba811247079e0766fbc9875b67d79f1`)

| Unit | Status | GitHub Branch | Commit SHA | Notes |
|---|---|---|---|---|
| **1a** | Complete, 2/2 PASS, queued as `MT-566` | `handoff/mt/MT-566-unit-1a-baseline` | `d99f8fad752e8edaee93383a8fc5f28a571bb5f3` | 25 baseline behavior control tests across `tests/corpus/{traits,convert,subtraits,trait_objects}.tests` (562/562 pass). |
| **1b** | Complete, 2/2 PASS, Stage A certified (6/10 integration buckets passed so far; remaining 4 in flight) | `handoff/work/90af1a8e/unit-1b-assoc-owner` | `d79b2e67675c6ace3c1fb3dcd202b92fe912fe56` | Reproduces and fixes order-dependent inherited associated-type owner resolution across `lib/elaborate/{core,dynbase,dynref,state,statenorm,traitimplhead,traitresolve,traits}.tersus`, plus 40+ regression tests and pinned `bootstrap/tersus.sha256`. |
| **2** | Not yet started | — | — | Next unit in Phase 1 (see Next Steps below). |

## Unit 1b Verification Summary (`d79b2e67675c6ace3c1fb3dcd202b92fe912fe56`)

- **Pinned seed (`tersus/bootstrap/tersus.sha256`):** `ce46c46f60c84d5b640344a50c065fd9a6bc59dba0b62c9d365f9b30b58ef615` (`T1 == T2` fixpoint verified; `runtime.sha256` unchanged).
- **Self-check:** `validate-self` passed (`VALIDATOR_SELF_CHECK_OK e2119ba06cbc31d8`).
- **Bootstrap IR budgets (`perf_guard.py check-ir`):** all 4 units `OK` (`compiler` 19.2 MiB, `frontend` 56.9 MiB under 59,663,974 B ceiling, `emitter` 59.3 MiB, `tersus` 135.4 MiB; `0 clone.*`, `llvm.memcpy` 75,150 <= 76,800). No changes to `bootstrap/perf_budgets.json`.
- **Format & lint:** `check_format.py` passed for all 8 changed `.tersus` files; `perf_guard.py lint --base e3795542b --strict-base` passed (0 anti-patterns).
- **Allocation & A/B perf:** `perf_guard.py check-alloc` passed all 19 phases; `perf_guard.py ab` passed (`-1.0%` wall time, `0.0%` RSS, `+0.0%` allocs).
- **Tests:**
  - Full corpus (`tests/corpus -j 16`): **9,289 passed, 0 failed, 0 skipped**.
  - Guide doctests: **137 passed, 0 failed**.
  - Unit tests (`--freestanding-checked test --unit`): **8 passed, 0 failed**.
  - Integration buckets (`scripts/run_integration.py`): 6/10 passed (`integration-heavy-a`, `integration-heavy-b1`, `integration-heavy-b2`, `integration-proof-helper`, `integration-patterns-a`, `integration-patterns-b1`); remaining 4 (`integration-proof-cache`, `integration-patterns-b2`, `integration-runtime-a`, `integration-runtime-b`) running at handoff time (will update this file when they finish).
- **Independent reviews:** 2/2 cross-family diff-only adversarial reviews returned **PASS** on `d79b2e67`.
- **Important note on rebuilding Unit 1b on a fresh machine:** `bootstrap/tersus.sha256` is pinned to `ce46c46f60c84d5b640344a50c065fd9a6bc59dba0b62c9d365f9b30b58ef615`. Re-emit `tersus.ll` from `master` (`e3795542b`) seeds using `./tersus bootstrap --parallel --emit-seed` (or rebase onto newer `master` and re-pin `T1 == T2`).

## Key Compiler Hygiene & IR Budget Lessons (Preserve in Unit 2+)

- `frontend.ll` headroom on `master` is tight (~6.7 KB under `59,663,974` B). Never raise `bootstrap/perf_budgets.json` ceilings.
- Tersus's `opt_inline` inlines tiny helpers (`<= ~10–15` MIR stmts), which can grow `frontend.ll` when called at many sites; deduplicating 15–55 line multi-caller blocks reliably saves 5–25 KB each.
- Keep `St` field count unchanged where possible and avoid `..base` struct updates on large structs.

## Next Steps (Resuming Phase 1 -> Unit 2)

1. Confirm remaining 4 Unit 1b integration buckets (`integration-proof-cache`, `integration-patterns-b2`, `integration-runtime-a`, `integration-runtime-b`) pass (or re-run on the new machine after rebasing onto latest `master`).
2. Land **Unit 1a** (`d99f8fad`) and **Unit 1b** (`d79b2e67`) onto `master`.
3. Implement **Unit 2 (`Parse overrides and identify roots`)** per `trait-contract-refinement-plan-v6.md`:
   - Files: `lib/parser/syntax/decls.tersus`, `lib/parser/format/headers.tersus`, `lib/data/{ast/ast,arena/arena,reader/reader}.tersus`, `lib/elaborate/{rewrite,traits,exports,lower/loweriface}.tersus`, `lib/mir/full/{equality,records,write}.tersus`, `lib/mir/link/merge.tersus`, `tests/integration/{hrtb_ast_codec,native_interfaces}.tersus`, `AST_DATA.md`.
   - Contextually parse `fn override compute` (preserving `fn override(` as an ordinary name), store `AstTraitFn.isOverride` outside ordinary required-method/slot collections, reject bodies on trait-level overrides, keep marked declarations disabled outside internal checks until Unit 3b.
   - Note pre-existing gap in `lib/mir/full/equality.tersus`: `shapeTraitFn` currently returns `0` and `sameScalar` does not compare `AstTraitFn` boolean flags (`hasDefault`, `isGhost`, `isOverride`) — fix and test flipping each bit individually.
   - Separate `MethodRoot` identity from associated equalities (round-trip bound and unbound spellings of `Producer::count`, distinguish `Op<Int>` vs `Op<Bool>`), retain declaration-level cycle checks, and traverse explicit + `where Self:` supers without 16-level truncation.
   - Round-trip text, binary, formatter, relocation, compaction, and duplicate equality; reject malformed/truncated records and conflicting remapped relationships.
4. Continue sequentially through Phase 2 (Units `3a`, `3b`, `4a`, `4b`, `5`, ...) per `trait-contract-refinement-plan-v6.md`.
