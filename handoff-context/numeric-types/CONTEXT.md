# Numeric Types Roadmap — Handoff Context

Canonical roadmap in repo: `tersus/NUMERIC_TYPES.md`.

## Completed & Merged Phases

- **Phase 1–5**: Merged on `master`.
- **Phase 6 (`MT-225`, PR #716)**: Merged (`40dd32d03cdf`).
- **Phase 6 followup (`MT-500`, PR #783)**: Merged (`609d2324b955`).
- **Phase 6 followup 2 (`MT-514`, PR #795)**: Merged (`17d27da986aa`).

## In-Flight Branches (Handoff Snapshot)

| Item | Scope | Handoff Branch | Commit SHA | Base Commit | Status |
|---|---|---|---|---|---|
| **MT-226** (PR #819) | Combined Phase 7a+7b: retire `Int`/`Byte` -> `I64`/`U8` and migrate sequence/memory indexing to `USize` | `handoff/mt/MT-226-numeric-types-phase7` | `2714ede40843c96ff329ae2be43836e26626f5dc` | `83777cdcb95a` | Latest WIP; 0 type errors, 36/41+ submodules validated, final T1 bootstrap pass running |
| **Bridge V5** | Transitional compiler accepting both Phase 7a+7b source and building from `master` | `handoff/work/78e1a571/mt226-bridge-v5` | `780ca640f4fe048e3d9a304152fab4354740894c` | `4a18dca300b2` | Built & verified; includes fallback validation failure diagnostic when note worker returns empty |
| **MT-546** | Phase 7a-only split (retire `Int`/`Byte` -> `I64`/`U8`, pre-7b) | `handoff/mt/MT-546-numeric-types-phase7a` | `57d1f0af334c174f47eef596b679f447c8a42a9b` | — | Redundant once combined `MT-226` lands (withdraw after `MT-226` merges) |
| **MT-227** | Phase 8a: freestanding `sys` / ELF `USize`/`U8` cleanup | `handoff/mt/MT-227-numeric-types-phase8-sys-elf` | `1ff15eb38adf71298708924b535a7af66a1ae06c` | `f75c464cc037` | Blocked on `MT-226`; rebase & recertify after `MT-226` lands |
| **MT-228** | Phase 8b: compiler `USize`/`U8` cleanup | `handoff/mt/MT-228-numeric-types-phase8-compiler` | `529f054a1142c820100b95d3604e9740022ee018` | — | Blocked on `MT-226` & `MT-227`; rebase & recertify after `MT-227` lands |

## MT-226 Certification Details & Architecture Notes

### Why a bridge compiler is needed
`master`'s compiler still expects `Int`/`Byte` and `I64` sequence indexing, while `MT-226` retires `Int`/`Byte` and migrates `List`/`Slice`/`String`/`Array` indexing to `USize`. The bridge compiler (`handoff/work/78e1a571/mt226-bridge-v5`) compiles with `master`'s `tersus` binary and produces a bootstrap binary that parses, type-checks, lowers, validates, and emits `MT-226` directly.

### Key engineering findings already resolved in `MT-226`
1. **`std-cache-v2-*` is required for `std::map` `OccupiedEntry` validation**: all 37 `lib/std/` modules (including `std::iter` and `std::testing`) now type-check and build `std-cache-v2-*` cleanly.
2. **`lib/mir/encode/composites.tersus`**: do NOT add extra `literalBigInt(intKindMaxDecimal(IntKind::USize))` `assumeStep` lines on `List` `typeFacts` — `assumeReturnIntBounds` already supplies `USize` bounds on `size()` calls, and extra BigInt lines blow up validator saturation.
3. **`tblU2I(size(x))` vs native `USize`**: `tblU2I: USize -> I64` saturates at `I64::MAX`. Loop invariants after `n = tblU2I(size(xs))` must assert `n <= size(xs)` (not `=`), functions requiring exact length preservation (`size(return) = ...`) or `Lines` byte cursors (`ls.pos <= n`) must use native `USize`, and `[{ ... }]` proof contracts must use bare `size(...)` (mathematical integers), never `tblU2I(size(...))`.
4. **`data::codec` `Type::eq` & `ExactEq for Type`**: refactored with `typeListEq`, `genericArgTypeEq`, and `genericArgListEq` (each carrying `affirm return === (*a === *b);`, structural `shrinks`, and zero explicit `&(self as ...).field` borrows). `data::codec` validates cleanly (`OK`).
5. **`runtime.sha256`**: `lib/std/sys/runtime.tersus` is unchanged (`80847128a4da080d75627f5eafa1441bcbbba59f1a9aacd90f640c2b06c34f91`).
6. **Already validated cleanly (`OK`)**:
   - All 37 `lib/std/` modules + `std-cache-v2-*`
   - All of `lib/validation/` (3-side self-certified) + `lib/validation/inspect/`
   - All of `lib/data/` (`codec`, `defs`, `reader`, `ast`, `intrinsics`, `unicode`, `arena`, `meta`, `prof`, `validator`)
   - All of `lib/parser/` (`lexer`, `syntax`, `format`)
   - `elaborate::common`, `elaborate::lower`
   - All `compiler/*` submodules (`os`, `capture`, `elf`, `fixtures`, `handoff`, `receipt`, `stddeps`, `testrunner`, `bootstrap`, `backend`, `proofbatch`, `nativeabi`, `proof`)
   - 19/21 `mir/*` packages (`reader`, `full`, `support`, `analysis`, `writer`, `abi`, `verify`, `pack`, `reachability`, `instances`, `copies`, `link`, `origins`, `moves`, `ownership`, `opt`, `mono`, `validationmono`, `erase`)

## Next Steps to Finish & Land

1. **Build the bridge binary** from `handoff/work/78e1a571/mt226-bridge-v5` using `master`'s `tersus` binary:
   ```sh
   tersus-master bootstrap --parallel --emit-seed bridge.ll
   clang -O2 -nostdlib -static -Wno-override-module bootstrap/entry_fast.ll bridge.ll runtime.ll -o tersus-bridge
   ```
2. **Finish `T1` on `handoff/mt/MT-226-numeric-types-phase7`**:
   ```sh
   tersus-bridge bootstrap --parallel --emit-seed t1.ll
   clang -O2 -nostdlib -static -Wno-override-module bootstrap/entry_fast.ll t1.ll runtime.ll -o tersus-t1
   ```
   Fix any last 1–2 validation obligations in `compiler/*.tersus`, `lib/elaborate/*.tersus`, or `lib/mir/encode/` (the bridge prints the exact failing function/block/step even when `fetchFailureNote` returns empty).
3. **Certify fixpoint**: run `tersus-t1 bootstrap --parallel --emit-seed t2.ll` and verify `T1 == T2` (or re-pin `T2` and check `T2 == T3` if `T1 != T2`), plus `R1 == R2` if `runtime.tersus` changes.
4. **Rebase onto current `master`** (`e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` or newer; note `MT-226` currently sits on `83777cdcb95a`) and recertify `T1 == T2`.
5. **Run full verification gates**:
   - `tersus validate-self`
   - `python3 scripts/check_format.py ./tersus <master>`
   - `python3 scripts/perf_guard.py lint --base <master> --strict-base`
   - `python3 scripts/perf_guard.py check-ir ...` & `check-alloc` & `summarize-unit emitter` RSS check
   - `./tersus --freestanding-checked test --unit`
   - Corpus tests, integration suites, and Markdown doctests
6. **Land `MT-226`** (PR #819 was previously Codex-clean with 0 findings), then withdraw redundant `MT-546`, and rebase + certify + land `MT-227` followed by `MT-228`.
