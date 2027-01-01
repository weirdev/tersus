# Pattern Matching Workstream — Handoff Context

- **Base `master` SHA**: `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`
- **Base `tersus.sha256`**: `89513e36d7d4a54947da060034b114cbca9f8ced1fd291d0deebe084d5cd83b7`
- **Base `runtime.sha256`**: `80847128a4da080d75627f5eafa1441bcbbba59f1a9aacd90f640c2b06c34f91`
- **Companion design documents in this directory**:
  - `pattern-matching-implementation-plan.md`: original 9-PR pattern-matching architecture and implementation plan.
  - `followup-5-design.md`: Follow-Up #5 (PRs 10–13b) locked design and PR-by-PR specification.

---

## Completed & Merged PRs (26 PRs Merged into `master`)

| Workstream Item | Public GitHub PR | `master` Commit SHA | Scope Summary |
|---|---|---|---|
| PRs 1–5 (foundations, flat/nested ctors, tuples, `let`/`if let`/`let ... else`, exhaustiveness & decision DAG) | #551–#623 | `78194f9f` → `5393cb8a` | Core pattern AST/wire codecs, typed coverage matrix, decision DAG lowering, `let`/`if let`/`let ... else`, ownership/borrowing/linearity/proof-fact integration |
| Follow-Up #1 (`fix-obloneshot-send-flake`) | #665 | `4f475327bcdc` | Fixed `OblOneShot` send flakiness |
| Follow-Up #4 (Phase 1 dogfooding) | #666 | `2c1d8af15d64` | Initial pattern-matching dogfooding across compiler/libraries |
| PR 6 (`while let`) | #690 | `e4464aa42032` | `while let` statement lowering, loop-invariant/termination & borrow integration |
| PR 13a (`Addr::getRefAt` / `sliceGetRef`) | #691 | `f4a5ee61fab8` | Proven indexed reference primitive for slice/sequence patterns |
| PR 7 (scalar literals & ranges) | #701 | `555934f240dc` | `Bool`/`Int` literals and half-open range patterns with closed-interval coverage |
| PR 13b (sequence patterns) | #704 | `fcc3da8df47b` | `[first, ..rest, last]` sequence patterns on arrays, slices, and lists |
| PR 8 (or-patterns `\|`) | #705 | `74d5aa36d208` | Full or-patterns with consistent binder sets and leaf-commit DAG sharing |
| Follow-Up #2 (`Block<T>`/`CellPerm<T>` ghost-loan tracking) | #706 | `08371bca44a3` | Fixed ghost-loan tracking for `Block<T>` and `CellPerm<T>` |
| PR 9 + PR 10 + P2-1 (guards + `..=`/`Byte`/fixed-width ints + `lib/elaborate` dogfooding) | #723 | `0a868b0b0f21` | Match guards, inclusive ranges `..=`, `Byte`/fixed-width integer patterns (all 10 `<=64`-bit kinds), and `lib/elaborate` dogfooding |
| PR 11 + PR 12 + P2-2 (`Str`/`String` literals + `@` bindings + `lib/parser` & `lib/data` dogfooding) | #734 | `2232de2e7dce` | `Str`/`String` literal patterns, `@` subpattern bindings with fail-closed ownership/aliasing checks, and `lib/parser` + `lib/data` dogfooding |
| Follow-Up #3 (coroutine `$State` `Drop` preservation) | #739 | `3665822e4ffc` | Preserved coroutine `$State` `Drop` across `await` in loops + LIFO cancellation |
| P2-3 + P2-4 (`lib/mir` + `compiler/` + non-runtime `lib/std` dogfooding) | #737 | `5dab462ad1f4` | Pattern-matching dogfooding across `lib/mir`, `compiler/`, and non-runtime `lib/std` |
| 4-PR Follow-Up Car (const patterns + short-string tables + Phase 2b dogfooding + IR reclamation) | #807 | `9384882676e2` | `Str`/`String` `L <= 2` inline-byte threshold + 0-`assume` `sameShort`/`eqStrShort` + `leafPurity` single-source fallback + `@`/duplicate-binder polish + `L <= 2` short-string dispatch tables + Phase 2b dogfooding (`iter`/`codec`/`syntax`) + named `const` items & `PatConstRange` (AST tag `327`) + `-405 KB` `frontend.ll` IR reclamation |

*(Total: 26 PRs merged across the original 9-PR plan, Follow-Ups #1–#5 / PRs 10–13b, Phase 1 & Phase 2/2b dogfooding, and the 4-PR follow-up car.)*

---

## Remaining Unmerged Work

### 1. Ready-to-Certify PR: `handoff/mt/MT-533-followup-const-pat-std-dogfood-and-edge-polish`
- **Commit SHA**: `916eb61811dddf926badb4cd24c5081b7ec86813` (1 commit cleanly rebased atop `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`)
- **Files touched (5 files; 0 lines in `lib/mir/`, `lib/validation/`, `lib/std/sys/`, `perf_budgets.json`, `runtime.sha256`)**:
  - `tersus/lib/std/io/io.tersus`: Module-private Linux errno `const` items (`EPERM`, `ENOENT`, `EINTR`, `EAGAIN`, `EACCES`, `EEXIST`, `EXDEV`, `ENOTDIR`, `EISDIR`, `EINVAL`, `ENOSPC`, `EPIPE`, `ENAMETOOLONG`, `ENOTEMPTY`, `ELOOP`) and private `errnoKind(code: Int) -> IoErrorKind` using `match code` with named `const` patterns (`ENOENT`, `EACCES | EPERM`, `EINVAL | ENAMETOOLONG | ELOOP | EXDEV`, etc.); simplified `IoError::fromErrno` and removed unused `std::sys::linux` errno imports.
  - `tersus/lib/std/fs/fs.tersus`: Module-private `SIFMT`, `SIFDIR`, `SIFREG`, `SIFLNK` constants and `parseStatBuf` converted to `match kindBits` over named `const` patterns; removed unused `sIfmt`/`sIfdir`/`sIfreg`/`sIflnk` imports.
  - `tersus/lib/elaborate/patbase.tersus` & `tersus/lib/elaborate/patterns.tersus`:
    1. **Enum variant beats same-named inherent/trait `const`**: Added `isSlotEnumVariantPat` and checked it before `resolveConstPat` for zero-field `PatCtor`, so matching `E::A` against `E` (including `&E`, `&mut E`, `Box<E>`, `Self::A`) resolves to variant `E::A` first even when `impl E` defines `const A: Int` or `const A: E`, while matching `E::A` against `Int` still resolves the `Int` constant.
    2. **Accurate `&mut` diagnostic for `w @ "hello"` / `w @ S` on `&mut String`**: Distinguished root `&mut` parameter slots (`slotMode = 3`) from nested `&mut` slots (`slotMode = 2`) in `varSlotMode` / `childSlotMode` / `singleRootSlotMode` (restoring the `initializer` fallback across `prepareRichMatchPlan`, `checkLetPatternStatement`, and `compileTwoArmPatDag`), rejecting by-value non-`Copy` root `&mut` binding in `elaborateAtPat` with `"cannot bind non-Copy '&mut' value to '<name>' by value; match '&mut ...' to bind a '&mut' reference or use 'clone(...)'"`, while preserving `"lent (&T)"` for true shared `&T` slots (`slotMode = 1`) and keeping nested `&mut` views and `Copy` `&mut` bindings working.
    3. **Accurate package-order diagnostic for same-file `const` inside package `impl` methods**: Kept `byCategory` ordering (`ImplDef` before `ConstDef`, matching expression scoping and impl-header constant dependencies) and updated `elaboratePat` to emit `"constant '<name>' is not yet defined before this pattern (package impls are checked before own-module const definitions; use an associated const or import it from another module)"` when `st.implHeaders.packageOrder && size(&st.currentImplOwner.bytes) > 0`, while preserving `"declare the const earlier or in an imported module"` for true forward references.
  - `tersus/tests/corpus/patterns.tests`: Added `const_pat_enum_variant_beats_same_named_inherent_const`, `at_mut_ref_str_pattern_accurate_diagnostic`, and `at_mut_ref_const_str_pattern_accurate_diagnostic`; updated `const_pat_pkg_const_in_impl_method_rejected` and `const_pat_forward_match_rejected`.
- **Seed pin status**: **`tersus/bootstrap/tersus.sha256` is intentionally left unpinned** (still at base `89513e36d7d4a54947da060034b114cbca9f8ced1fd291d0deebe084d5cd83b7`) so the target machine can run final cold fixed-point certification (`T0 -> T1 -> T2 == T3 == unit-combine`), pin `tersus.sha256`, upload the `bootstrap-<12hex>` release asset, and open the PR.
- **Pre-handoff verification already completed on `e88b9a2eeb94`**:
  - `check_format.py`: PASS (4/4 changed `.tersus` files)
  - `perf_guard.py lint --base e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53 --strict-base`: PASS (0 anti-patterns)
  - `T0 -> T1` (`bf95793965a50c226ce0874d609157de646c8c970ea13fb919437c453cbfe6d7`): `BOOTSTRAP_OK`
  - `R0 == R1` (`80847128a4da080d75627f5eafa1441bcbbba59f1a9aacd90f640c2b06c34f91`): `BOOTSTRAP_UNIT_OK` (0 B runtime change)
  - Smoke tests on cold-built `tersus-t1`: `patterns.tests --filter const_pat_` (40/40 PASS), `patterns.tests --filter at_` (198/198 PASS), `fs.tests` (8/8 PASS), `io.tests` (9/9 PASS), `--freestanding-checked run tests/integration/fs_freestanding.tersus` (`FS_FREESTANDING_OK`).

#### Commands to Finish Certifying & Open PR on Target Machine
Run from `tersus/` with `TERSUS_SEED_FILE` and `TERSUS_RUNTIME_SEED_FILE` pointing at `e88b9a2eeb94`'s seeds (or current `master` after rebasing):
```sh
# 1. Cold-build T0 from base master seeds
sh bootstrap/build.sh /tmp/tersus-t0

# 2. Format & lint checks
python3 scripts/check_format.py /tmp/tersus-t0 origin/master
python3 scripts/perf_guard.py lint --base origin/master --strict-base

# 3. Cold bootstrap fixed-point (T0 -> T1 -> T2 == T3 == unit-combine, R0 == R1 == R2)
/tmp/tersus-t0 bootstrap --parallel --emit-seed /tmp/t1-tersus.ll
/tmp/tersus-t0 bootstrap --emit-unit runtime /tmp/t1-runtime.ll
sha256sum /tmp/t1-tersus.ll | awk '{print $1}' > bootstrap/tersus.sha256
TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll sh bootstrap/build.sh /tmp/tersus-t1

TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll /tmp/tersus-t1 bootstrap --parallel --emit-seed /tmp/t2-tersus.ll
TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll /tmp/tersus-t1 bootstrap --emit-unit compiler /tmp/t2-compiler.ll
TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll /tmp/tersus-t1 bootstrap --emit-unit frontend /tmp/t2-frontend.ll
TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll /tmp/tersus-t1 bootstrap --emit-unit emitter /tmp/t2-emitter.ll
TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll /tmp/tersus-t1 bootstrap --combine-seed /tmp/t2-compiler.ll /tmp/t2-frontend.ll /tmp/t2-emitter.ll /tmp/t2-combined.ll
TERSUS_SEED_FILE=/tmp/t1-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t1-runtime.ll /tmp/tersus-t1 bootstrap --emit-unit runtime /tmp/t2-runtime.ll
cmp -s /tmp/t2-tersus.ll /tmp/t2-combined.ll
cmp -s "$TERSUS_RUNTIME_SEED_FILE" /tmp/t2-runtime.ll

sha256sum /tmp/t2-tersus.ll | awk '{print $1}' > bootstrap/tersus.sha256
TERSUS_SEED_FILE=/tmp/t2-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll sh bootstrap/build.sh /tmp/tersus-t2
TERSUS_SEED_FILE=/tmp/t2-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll /tmp/tersus-t2 bootstrap --parallel --emit-seed /tmp/t3-tersus.ll
cmp -s /tmp/t2-tersus.ll /tmp/t3-tersus.ll

# 4. IR budgets, uncached validate-self, 16-shard corpus, integration, alloc & A/B
python3 scripts/perf_guard.py check-ir /tmp/t2-compiler.ll /tmp/t2-frontend.ll /tmp/t2-emitter.ll /tmp/t2-tersus.ll
TERSUS_SEED_FILE=/tmp/t2-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll /tmp/tersus-t2 --cache-dir "$(mktemp -d)" validate-self
for k in $(seq 1 16); do
  TERSUS_SEED_FILE=/tmp/t2-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll TERSUS_VAL_WORKERS=4 \
    /tmp/tersus-t2 test --shard "$k/16" tests/corpus
done
for b in integration-heavy-a integration-heavy-b1 integration-heavy-b2 integration-runtime-a integration-runtime-b integration-patterns-a integration-patterns-b1 integration-patterns-b2 integration-proof-helper integration-proof-cache; do
  TERSUS_SEED_FILE=/tmp/t2-tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll \
    python3 scripts/run_integration.py --compiler /tmp/tersus-t2 --bucket "$b"
done
TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll TERSUS_VAL_WORKERS=4 python3 scripts/perf_guard.py check-alloc /tmp/tersus-t2
TERSUS_RUNTIME_SEED_FILE=/tmp/t2-runtime.ll TERSUS_VAL_WORKERS=4 python3 scripts/perf_guard.py ab --base-bin /tmp/tersus-t0 --head-bin /tmp/tersus-t2

# 5. Amend bootstrap/tersus.sha256, upload bootstrap-<first12hex> release asset, push branch & open PR
```

### 2. Optional Deferred Follow-Up (Not Started; Documented for Target Machine)
1. **Remaining 4 `3 <= L <= 8` `lib/mir/` short-string dispatch tables** deferred out of PR #807 (now safe to convert because `master` `>= 9384882676e2` already uses the `L <= 2` inline-byte threshold):
   - `tersus/lib/mir/encode/scalarblocks.tersus`: `scalarListOp`
   - `tersus/lib/mir/encode/calls.tersus`: `modelCallProof`
   - `tersus/lib/mir/moves/operands.tersus`: `rvalueRoles`
   - `tersus/lib/mir/copies/transform.tersus`: `isNumericPrimAtom`
2. **Optional two-seed stdlib cleanup**: Promote the Linux errno and `st_mode` getters in `tersus/lib/std/sys/linux.tersus` to `pub const` and import them directly in `lib/std/io/io.tersus` and `lib/std/fs/fs.tersus` (note: touching `lib/std/sys/` changes `runtime.ll`, so this requires a two-seed `tersus.sha256` + `runtime.sha256` PR).

---

## Handoff Branch & SHA Mapping

| Branch | Base `master` SHA | Branch Head SHA | Status |
|---|---|---|---|
| `handoff/mt/MT-533-followup-const-pat-std-dogfood-and-edge-polish` | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` | `916eb61811dddf926badb4cd24c5081b7ec86813` | Ready for cold seed pin (`tersus.sha256` unpinned), release upload & PR |
| `handoff/context/pattern-matching` | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` | *(see `git rev-parse HEAD` of this branch)* | Context & sanitized design docs (`handoff-context/pattern-matching/`) |
