# Tersus Compiler Special-Casing Removal Master Plan

**Status (2026-12-19):** Phase 0 is complete and Phases 1–11 merged to `master`. Phases 12 (`MT-011`), 13 (`MT-023`), 14 (`MT-045`), 15a (submitted on `MT-045`), and 15b (`MT-043`, directly on `master` `ce5b778a9c1b`) are committed, certified, and queued on Merge Train Track 2. Only Phase 12 (`MT-011`) remains held on `review=pending`; Phases 13, 14, 15a, and 15b all passed independent review and full `T2 == T3` + `validate-self` certification.

**Original audit:** Drafted 2026-12-09 from a full compiler audit across 140+ source files. **Phase 0 done 2026-12-09** (`tersus-special-casing-phase0-report.md`). **Phase 1 merged 2026-12-11** ([PR #396](https://github.com/weirdev/tersus/pull/396) → `74e25cfd`). **Phase 2 merged 2026-12-11** ([PR #406](https://github.com/weirdev/tersus/pull/406) → `3dfbd0dc`). **Phase 3 merged 2026-12-12** ([PR #415](https://github.com/weirdev/tersus/pull/415) → `cf0d5346`). **Phase 4 merged 2026-12-12** ([PR #427](https://github.com/weirdev/tersus/pull/427) → `64a6b6e0`). **Phase 5 merged 2026-12-12** ([PR #429](https://github.com/weirdev/tersus/pull/429) → `4d553c7e`). **Phase 6 merged 2026-12-14** ([PR #439](https://github.com/weirdev/tersus/pull/439) → `a99f0d76`). **Phase 7 merged 2026-12-14** ([PR #447](https://github.com/weirdev/tersus/pull/447) → `a28ea52a`). **Phase 8 merged 2026-12-15** ([PR #448](https://github.com/weirdev/tersus/pull/448) → `266ae0bb`). **Phase 9 merged 2026-12-16** ([PR #459](https://github.com/weirdev/tersus/pull/459) → `4646ff82`, 14/14 CI, 0 unresolved review threads, seed [`bootstrap-c8f408936227`](https://github.com/weirdev/tersus/releases/tag/bootstrap-c8f408936227); **0 hits** for `std$` and `isStorageList|isStorageBox|isListStruct|isBoxStruct` across `tersus/lib/`, including both Codex P1 fixes). See the follow-up phases below for subsequent work. Those two searches did not cover all semantic exceptions.

**Code baseline:** `origin/master` `e97e52c` (2026-12-09), "Reseed unified tersus compiler for 0..32 tuples".

**Repository:** `github.com/weirdev/tersus`. Every phase is scoped strictly to this single repository and lands as its own PR with full corpus tests, `validate-self`, and unified 2-seed fixpoint verification (`T0 == T1 == T2`).

---

## Intent

Tersus is now fully self-hosted in Tersus with a 2-seed freestanding bootstrap (`tersus.ll` + `runtime.ll`), and `std` has begun moving toward ordinary package semantics via `package.tersus` protocol bindings. However, a full-compiler audit shows that special casing still spans every stage:

- The parser has no lexer or reserved-word table; every keyword is matched on raw bytes, `PackLoop` detection scans raw source text, and `impl Eq`/`Clone` derivation synthesizes source strings and re-parses them.
- There are no resolved declaration IDs across passes. Mangled strings (`<Owner as Trait>::m`, `Trait for Owner::m`, `pkg$modu$stem$local`, `extern `, `builtin::`, `..T#k`, `$list `, `$struct `, `$match`, `$Self`, `Tuple0..32`, `` `lower ``) are parsed and re-parsed by byte scanning across elaboration, MIR passes, optimization, proof encoding, and emission.
- `List` and `Box` carry a split logical/physical representation (`Type::TList`/`TBox`, `mir/lists`, `extractNativeStorage`, `Box<Array<T>>` → `List<T>` aliasing, and 17 hardcoded `std$core$storage$*` names duplicated across 5 files) even though `std::core::storage` already implements both over `Addr<T>` and `Block<T>`.
- Dozens of exact mangled stdlib symbols (`std$string$string$String`, `std$core$storage$listPushGrow<Byte>`, `<std$thread$thread$Thread>::spawn`, `std$prelude$prelude$sizedBoxed*`, `std$sys$runtime$rt*`, `cloneBoxedArray`, `eqBoxedArrays`) are hardcoded into moves, copies, optimizer, and LLVM emitter passes.
- The formal validator and proof encoder communicate over 24 magic negative integer builtin IDs (`-1..-19`, `-30..-34`), overloaded status/relation integers (`relation >= 10`, `status = 16 + hint`, `-2` sentinels), hardcoded negative local ID blocks (`-1M`, `-2M`, `-7M..-7.5M`), and raw string-matched bridge types in `driver.tersus`.
- Bootstrap combines `C1`/`F1`/`E1` by string-rewriting LLVM IR lines and detects hosted mode by scanning `declare ` lines.

This master plan systematically removes every piece of special casing that can reasonably be generalized, replacing ad-hoc string/name matching with standard compiler architecture (lexer, rustc-style `DefId`/`DefTable`, first-class `Tuple`, `@lang` + codegen attributes, ordinary `Addr`/`Block` `List` and `Box`, typed MIR/validator enums, and clean emitter namespacing).

---

## Goals

- Eliminate all dead special-casing residue (`tersuslib`, wire v1 / unchecked protocol fallbacks, legacy deserialization shims) and the bugs surfaced by the audit (`boundedByClone`, `" for "` `writes` bypass, raw source-text `PackLoop`, silent recursion cutoffs, 32-byte ELF symbol truncation).
- Replace lexer-less raw-text keyword matching with a real lexer and reserved keywords, and add a small, uniform `@attr` syntax for both `@lang("...")` hooks and general user-facing attributes (`@cold`, `@noinline`, `@export`).
- Adopt rustc-style `DefId` + `DefTable` end-to-end so mangling happens **once, one-way, at LLVM emission**, and no pass between name resolution and codegen ever parses a symbol or type string.
- Make `Tuple` a first-class `Type::TTuple` (removing `Tuple0..32` string synthesis) and make `List<T>` and `Box<T>` completely ordinary `Addr`/`Block` structs (retiring `Type::TList`/`TBox`, `Box<Array<T>>` → `List<T>` conflation, `mir/lists`, `opt/collections`, and all 17 hardcoded `std$core$storage$*` names).
- Replace hardcoded stdlib names (`String`, `Thread::spawn`, `Sequence`/`Growable`, `listPushGrow<Byte>`, `std$sys$runtime$rt*`, `sizedBoxed*`, `cloneBoxedArray`/`eqBoxedArrays`) with general language mechanisms (`Deref` returning `&T`, a compiler-checked no-reference marker trait, general 1–3 word struct register ABI, `@cold`/`@noinline`/`@export`, and prelude re-exports).
- Replace magic negative builtin IDs, overloaded status/relation integers, negative local-ID namespaces, and string-matched bridge types in `lib/validation/` and `lib/mir/encode/` with typed enums and a shared codec.
- Eliminate raw LLVM IR text rewriting and `declare ` string scanning in `compiler/bootstrap/`.

---

## Non-goals (What Intentionally Stays Built In)

- **Machine core primitives:** `Int` (64-bit checked), `Bool`, `Byte`, fixed-width words (`I8`, `I16`, `I32`, `U16`, `U32`), fixed-size `Array<T, N>`, `&T`/`&mut T`, `Addr<T>`, `Block<T>`, `Uninit<T>`, function pointers `fn(...)`, boxed closures, and `intrinsic::*` machine ops (`syscall0..6`, bitwise, narrow/widen, raw loads/stores, atomics, `runtimeState`).
- **Validator decision procedures:** Linear/modular arithmetic, 64-bit overflow bounds, congruence closure, and sequence/array theory are core solver semantics, not arbitrary special casing. Phase 7 cleans up their representation and wire encoding without weakening proof power.
- **Target platform ABI and freestanding audit:** Linux x86-64 syscall numbers/constraints, `@tersus_*` freestanding runtime entry ABI, and the static ELF64 security audit (`ET_EXEC`, no `PT_INTERP`/`PT_DYNAMIC`, forbidden libc symbol blocklist) are intrinsic to the freestanding target.
- **Bootstrap seed architecture:** Keep the 2-seed (`tersus.ll` + `runtime.ll`) cold build and `T0 == T1 == T2` fixpoint invariant. Do not add a package registry, plugin system, or general macro system.

---

## Architecture & Design Decisions

### 1. Identifier and IR Model (Rustc-Style `DefId` + `DefTable`)

Every stage between name resolution and LLVM codegen operates on resolved IDs and typed enums rather than parsed strings:

- **Per-unit `DefTable`:** Each elaborated unit assigns local declarations dense indices `DefIndex = 0..N-1` and emits a `DefTable` entry `{ kind: DefKind, displayName: String, span: Span, langItem: Option<LangItem>, attrs: List<Attr>, owner?: DefId, trait?: DefId, externSymbol?: String }`.
  - `DefKind`: `Entry`, `Fn`, `ExternFn`, `BuiltinWrapper`, `Struct`, `Enum`, `Variant`, `Trait`, `TraitMethod`, `TraitImpl`, `TraitCheck`, `TraitStub`, `ClosureStruct`, `ClosureThunk`, `FnTrait { kind: FnKind }`.
  - Cross-unit references in interfaces serialize as `(import_unit_idx, def_idx)`; linking flattens `(unit_idx, def_idx)` into a dense whole-program `DefId: Int`.
- **Structured types and generic parameters:** `Type` trees (`TInt`, `TByte`, `TBool`, `TWord(WordKind)`, `TTuple(List<Type>)`, `TArray(Type, Size)`, `TNamed(DefId, List<GenericArg>)`, `TVariant(DefId, List<GenericArg>)`, `TRef`, `TMutRef`, `TAddr`, `TBlock`, `TUninit`, `TParam(ParamId, ParamKind)`, `TFn`, `TBoxedClosure`) stay structured through MIR and LLVM emission. Generic parameter kind (`Type`, `Size`, `Pack`) is stored explicitly rather than inferred from ASCII `A-Z` vs `a-z` capitalization or `".."` prefixes.
- **Structured locals and intrinsics:** `MirLocal` carries `kind: LocalKind` (`User`, `Return`, `Temp`, `ForLoopSource`, `MatchScrutinee`, `Destructure`, `PackElement`, `OldSnapshot`, `Ghost`) instead of `$list `/`"$match"`/`$struct `/`"$tuple "`/`$old ` string prefixes. Raw `ListOp` integers (`0..87`) become a single shared `enum MirIntrinsic` in `lib/data/`, and the three duplicate primitive lists (`syntax.tersus`, `data/reader`, `elaborate/builtintable`) collapse into one canonical registry.
- **One-way mangling:** `lib/mir/emit/` is the sole place that formats `(DefId, GenericArgs)` into LLVM `@"..."` symbol strings.

### 2. Lang-Item Wiring (`@lang` Attributes + Thin `package.tersus`)

*(Defaulted on best judgment after prompt timeout; revisit before Phase 5 if you prefer keeping role bindings in `package.tersus`.)*

- Introduce `@attr` / `@attr(arg)` syntax on declarations (`@lang("...")`, `@cold`, `@noinline`, `@export`).
- Compiler-known stdlib items shrink to a minimal, explicit `LangItem` enum: `Copy`, `Clone`, `Drop`, `Deref`, `DerefMut`, `Eq`, `NoRef` (no-borrowed-references marker for `Thread::spawn`), `StringLiteral`, and `ListLiteral`.
- `DefTable` records `langItem: Option<LangItem>`, and linking builds one `LangItems: Map<LangItem, DefId>` (refusing duplicate definitions across loaded packages, while still allowing `--no-prelude` standalone files or custom `std` packages to supply their own).
- `std/package.tersus` drops all `role = path` bindings and retains only package-level settings (`noPrelude = true` and the list of eager core modules so non-core `std` modules like `std::map`/`std::sys`/`std::thread` remain lazily loaded).
- The 46-entry hardcoded prelude list in `elaborate/load.tersus` moves into `std/prelude/prelude.tersus` re-exports so the compiler imports one prelude module instead of hardcoding 46 stdlib identifiers.

### 3. Ordinary `List<T>` and `Box<T>` Over `Addr<T>`/`Block<T>`

- **`Deref<T>` returns `&T from self`** (with `DerefMut<T>` returning `&mut T from self`) and uses normal field-before-deref precedence (inherent fields of `W` resolve first; otherwise auto-deref to `T`). `Box<T>` implements `Deref<T>` directly over `Addr::get(self.addr, 0, self.blk)`, deleting all `Box` auto-deref bypasses and hardcoded `field != "addr" && field != "blk"` checks.
- **Retire `Box<Array<T>>` → `List<T>` conflation:** `Box<T>` is always a 1-word struct `{ addr: Addr<T>, ghost blk: Block<T> }`. Dynamically sized heap sequences use `List<T>` (or an ordinary `HeapArray<T>` struct over `Addr`/`Block`), eliminating `eqBoxedArrays`, `cloneBoxedArray`, `providerHelper`, `sizedBoxed{Size,Get,Set}`, and all `unsizedBoxed` special cases.
- **General `Drop` + linearity + ABI:** Any struct implementing `@lang("drop")` consumes its linear `Block<T>` fields in `drop` (no `List`/`Box`-only exemptions in `moves`/`ownership`); a `Drop` impl whose body only performs pure/free ops is memory-pure; the LLVM emitter generalizes register passing (`{ ptr, i64, i64 }` / `{ ptr }`) to any 1–3 word struct preserving `TAddr` fields as `ptr` and unwrapping single-field wrappers transparently (eliminating the `std$string$string$String` ABI special case).
- **Drop `Type::TList`, `Type::TBox`, `mir/lists`, and `opt/collections`:** Move `cap == 0` empty-list/static-literal guards and byte-append/`String::concat`/`String::slice` fast paths directly into `std/core/storage.tersus` and `std/string/string.tersus`. Delete `mir/lists/`, `opt/collections.tersus`, `extractNativeStorage`, and all 17 hardcoded `std$core$storage$*` helper names.

### 4. Bootstrap, Performance, and Compatibility Constraints

- **Self-hosting transitions:** Because `F0` and `E0` live inside pinned `tersus.ll`, wire-format changes (Phases 2, 3, 4, 6, 7) must either land as a clean single-PR reseed (verified by building `T1` with `T0`, then `T2` with `T1`, asserting `T1 == T2`, and running `validate-self` + all 8 corpus shards + integration suites) or use a one-step transitional loader only within that PR's bootstrap cycle, never persisted on `master`.
- **Memory & CI budget:** Self-build RSS currently peaks around 13.8 GiB against a 60-minute CI budget. Replacing string-keyed maps, repeated string parsing, and `Type`/`Mir` text round-trips with dense `DefId`s and typed enums is expected to *reduce* peak RSS and compile time; each phase will measure rebuild RSS and `tersus test` time before reseeding.
- **Alpha policy (`AGENTS.md`):** No legacy compatibility aliases or dual v1/v2 formats are preserved across phases.

---

## Implementation Phases

All phases live in `github.com/weirdev/tersus` (single repo per phase).

### Phase 0: Validation Feasibility Spike for Ordinary `List`

**Gate (pre-implementation, ships no production change).** Measure whether the formal validator can verify user programs directly through `List<T>`'s `std::core::storage` contracts (`l.len`, `at(l.blk, i)`) when logical `List` MIR ops (`makelist`, `listop push/get/set/pop`) are removed.

- Prototype ordinary `List` calls (bypassing `mir/lists` lowering) on a representative subset of sequence-heavy corpus suites (`examples`, `lists`, `hashmap`, `strings`) plus `validate-self`.
- Measure proof pass rate, validator per-frame time, and peak RSS.
- **Exit criteria:**
  - **Proceed to Phase 6 (full ordinary `List`):** `validate-self` and >=95% of representative sequence tests validate directly through `List`'s `Addr`/`Block` contracts (with remaining gaps solvable by small, general `Block`/`at` solver improvements), within +15% RSS and runtime.
  - **Re-scope Phase 6 (fallback):** If validating directly through `Block`/`at` blows up saturation or exceeds CI RSS/time budgets, keep `List` ordinary everywhere in MIR/codegen (still deleting `Type::TList`, `mir/lists`, `opt/collections`, and all 17 hardcoded helper names) and add a single general `@model(sequence)` bridge attribute for the validator.

### Phase 1: Dead Residue, Bugs, and Legacy Compatibility Removal

Clean out obsolete special cases, latent bugs, and dual v1/unchecked code paths before restructuring IRs.

- Delete stale `"tersuslib"` / `"lists"` / `"box"` linking rules (`lib/mir/link/fused.tersus:14`, `merge.tersus:20`), unused `hasCachedCore` (`compiler/receipt/receipt.tersus:83-92`), no-op `checkAbiIdentity` (`compiler/backend/backend.tersus:373-375`), and dead CLI flags (`--freestanding`, `mir --data`).
- Fix audit bugs:
  - `boundedByClone` (`lib/elaborate/expr.tersus:1874`): use `protocolName(st, "Clone")` instead of literal `"Clone "`.
  - `checkFunction` (`lib/elaborate/check.tersus:1185`): replace `name.contains(" for ")` `writes` exemption with an explicit flag on generated trait forwarding wrappers.
  - `forStatement` (`lib/parser/syntax/syntax.tersus:6851-6863`): replace raw source-text `sourceIs`/`sourceMentions` scan with AST inspection of the parsed `for` header.
  - `implementsMarker` (`lib/elaborate/expr.tersus:2689`): fail cleanly instead of returning `ok: true` when `depth > 16`.
  - `elf.tersus:9`: remove the 32-byte symbol-name read cap so arbitrarily long ELF symbol names are audited.
- Delete wire v1 (`tersus-elaborate 1`, v1 `Drop`+`Clone` branch, v1/v2 AST header split), all unchecked protocol string fallbacks (`!checked` / `size(protocols) = 0` raw `"List"`/`"Box"`/`"Clone"`/`"Eq"`/`"Sequence"`/`"Growable"` and `" as Drop>::drop"`/`" as Clone>::clone"` scans), legacy 8-token `PackLoop` (`data/reader`, `data/arena`), and legacy `"LocalBinding"` deserialization in `lib/validation/driver.tersus`.
- Unify `F0`/`E0` worker framing and `RLIMIT_STACK` setup in `compiler/os/os.tersus`.

### Phase 2: Real Lexer, Reserved Keywords, and General Attribute Syntax

Remove raw-text keyword scanning, parser text macros, and string-synthesized trait derivations.

- Implement a dedicated lexer (`lib/parser/lexer/`) producing typed `Token`s with spans; migrate `syntax.tersus` off `peekIs`/`keywordAt`/`eatKeyword`/`matchKwBytes`, unifying the duplicate metadata/decl-seed scanners (`metadataHeaderStart`, `startsSeedDecl`, `isFnCloneAt`).
- Reserve true language keywords in the lexer (updating any colliding identifiers in `lib/`, `examples/`, `tests/`).
- Add general `@attr` / `@attr(arg)` declaration attributes to the grammar and AST (`AstAttr`).
- Replace the parser-level `affirm whole(b)` text macro (`syntax.tersus:4966-5041`) with a standard proof predicate in `std::core`.
- Replace `impl Eq` / `impl Clone` source-string synthesis and re-parsing (`syntax.tersus:8635-9076`) with typed AST/elaborator derivation over resolved struct/enum fields.

### Phase 3: Rustc-Style `DefId` + `DefTable` and Structured IR End-to-End

Eliminate all mangled-string parsing, duplicate string-to-type re-parsers, and raw integer intrinsic opcodes across `lib/data/`, `lib/elaborate/`, `lib/mir/`, and `compiler/`.

- Introduce per-unit `DefTable` (`DefIndex`, `DefKind`, `LangItem?`, `Attrs`, `displayName`, `span`, `externSymbol?`) in `F0` interfaces and flatten `(unit_idx, def_idx)` into dense whole-program `DefId`s at MIR link time.
- Keep `Type` and `GenericArgs` structured through MIR and LLVM emission; delete `textTypeAt` string re-parsers (`mir/erase`, `mir/verify`, `elaborate/rewrite`), `readsPack` serialized-MIR re-parsing (`elaborate/lowerbuild`), ASCII-case type-vs-size param inference, and backtick `` "`" `` bare-lowercase escaping.
- Add `LocalKind` to `MirLocal` and explicit metadata flags on `MirFunction`, removing all `$`-prefix/suffix matching (`$list `, `$match`, `$struct `, `$tuple `, `$old `, `$local `, `$index `, `$lo `, `$hi `, `$pack`, `$opaque `, `$covered`, `$generic`, `$dispatch`, `$Self`, `$builtin`, `$contract`, `"extern "`, `"builtin::"`).
- Fix `renderAssumptions` (`compiler.tersus:979`) to report real source spans from `DefTable` instead of fabricated `"line 1:1:"`.
- Consolidate primitive/intrinsic tables into one canonical `enum MirIntrinsic` in `lib/data/`, replacing all raw `0..87` integer `ListOp` switches across `ownership`, `erase`, `verify`, `opt`, `moves`, `encode`, and `emit`.
- Move symbol mangling exclusively to `lib/mir/emit/` (one-way `(DefId, GenericArgs)` → LLVM symbol).

### Phase 4: First-Class `Tuple`, Structured `Fn` Traits, and General `NoRef` Bound

Eliminate the remaining structural type/syntax hacks that don't depend on `List`/`Box` unification.

- Make `Tuple` first-class (`Type::TTuple(List<Type>)`, `MakeTuple`, `TupleIndex(Int)`) across parser, codec, elaborator, MIR passes, and LLVM emitter; delete all `Tuple0..32` string synthesis and `"Tuple2"` pair hardcoding.
- Represent `Fn`/`FnMut`/`FnOnce` bounds structurally (`DefKind::FnTrait`) instead of `"Fn$"`/`"FnMut$"`/`"FnOnce$"` string prefixes; represent dot-methods as `AstExpr::MethodCall` (not `Var(".m")`) and proof implication as `AstProof::Implies` (not `Forall "$implies"`).
- Replace duplicated primitive-type name lists with a single `PrimitiveType` enum (removing silent `U32` fallback defaults).
- Add a compiler-checked `@lang("no_ref")` marker trait (no borrowed references anywhere in the type); bound `Thread::spawn` by it and delete `<std$thread$thread$Thread>::spawn` hardcoding in `lib/mir/moves/moves.tersus:177` and `std::thread` special casing in `compiler/receipt/receipt.tersus:93-100`.

### Phase 5: `@lang` Attributes, Thin `package.tersus`, and Stdlib Codegen Decoupling

Remove all remaining hardcoded stdlib names outside `List`/`Box` storage.

- Wire `@lang("...")` into `DefTable` / `LangItems`; delete `role = path` manifest parsing from `load.tersus:1281-1331`, leaving `std/package.tersus` with only `noPrelude` and eager core-module roots.
- Move the 46 hardcoded prelude imports out of `elaborate/load.tersus:263-328` into `std/prelude/prelude.tersus` re-exports.
- Decouple `"..."` string literals from hardcoded `"String"`/`"bytes"` in `syntax.tersus`: emit `AstExpr::StringLit(bytes)` and elaborate via `@lang("string_literal")`.
- Generalize register-passing aggregate ABI in `mir/emit/types.tersus:532-541` to any 1–3 word struct (preserving `TAddr` as `ptr` and unwrapping single-field wrappers), deleting `"std$string$string$String"` ABI special casing.
- Replace `std$core$storage$listPushGrow<Byte>` (`emit/functions.tersus:639`) with `@cold` + `@noinline`, and `startsWith("std$sys$runtime$rt")` (`opt/arith.tersus:988`) with `@export` in `std/sys/runtime.tersus`.
- Replace `elaborate.tersus:491` (`std::core` `storageCopies` exemption) with explicit `Clone` bounds (or retire once `std::core::storage` no longer needs it).

### Phase 6: Ordinary `List<T>` and `Box<T>` Over `Addr`/`Block` + `@model(sequence)` Bridge

*Re-scoped per Phase 0 (`tersus-special-casing-phase0-report.md`): `List<T>` and `Box<T>` become ordinary `Addr`/`Block` structs everywhere in elaboration, MIR, ownership, optimization, and LLVM emission, paired with a general `@model(sequence)` validator bridge so callers retain extensional `Clone`/`Eq` equality, `size(l)`/`get(l, i)` ergonomics, and baseline RSS/runtime.*

- Add `Addr::getRef(p: Addr<T>, i: Int, ghost b: Block<T>) -> &T from b` and fix `lib/mir/encode/proofs.tersus:774` (`checkForallGuard` accepting `ExecutionStep::Assume` from `arraySizeSteps`).
- Change `Deref<T>::deref` to return `&T from self` (add `DerefMut<T>`), enforce field-before-deref precedence, implement `Deref<T>` for `Box<T>` over `Addr::getRef`, and delete all `Box` auto-deref bypasses and `field != "addr" && field != "blk"` checks.
- Retire `Box<Array<T>>` → `List<T>` conflation (migrate callers to `List<T>` or an ordinary `HeapArray<T>` struct); delete `eqBoxedArrays`, `cloneBoxedArray`, `providerHelper`, `sizedBoxed{Size,Get,Set}` retention, and `unsizedBoxed` special cases.
- Generalize `Drop` linearity consumption and pure-drop analysis to any struct with `@lang("drop")`, removing `List`/`Box` exemptions in `moves`, `ownership`, and `opt/common`.
- Delete `Type::TList`, `Type::TBox`, `lib/mir/lists/`, `extractNativeStorage`, and all 17 hardcoded `std$core$storage$*` names (and magic counts `15`/`2`/`19`) across `backend`, `proof`, `mir/reader`, and `mir/verify`.
- Move `cap == 0` empty-list/static-literal fast paths and byte-list/`String::concat`/`String::slice` optimizations directly into `std/core/storage.tersus` and `std/string/string.tersus`; delete `lib/mir/opt/collections.tersus`.
- Delete `Sequence`/`Growable` `$builtin` stub magic (`elaborate/traits.tersus:3632`, `mir/copies/calls.tersus:144-150`, `elaborate.tersus:95-99`).
- Introduce the general `@model(sequence)` validator bridge attribute: inside the defining module (`std::core::storage`), `List<T>` validates physically against `Addr<T>`/`Block<T>`; at callers, the encoder lowers `@model(sequence)` operations to the validator's sequence theory (`-12..-18`, extensional `=`).

### Phase 7: Formal Validator & Proof-Encoder Hygiene

Clean up the validator/encoder boundary so no magic integers or raw strings leak across it.

- Replace the 24 negative builtin function IDs (`-1..-19`, `-30..-34`) with a shared `enum ValidatorBuiltin` across `lib/mir/encode/` and `lib/validation/`, deleting `if name = "bitAnd" { return -34 }` (`encode/wire.tersus:495`).
- Replace overloaded integer encodings in `lib/validation/`: explicit `quiet: Bool` (no `relation >= 10`), `ValidationOutcome` enum (no `status = 16 + hint` or `failedAt = -2`), `Option<Int>` loop header (no `header = -2`), `LoopVariantMode` enum (no `0..3`), and explicit `TermOrigin` / allocator counters (no sign-based ID namespaces, `-999`, `-999999`, or hardcoded `-1M`/`-2M`/`-7M..-7.5M` local ID blocks).
- Replace string-prefix symbol partitioning (`"field:"`, `"ctor:"`, `"call:"`, `"enum:"`, `"variant:"`, `"isvariant:"`, `"ghostop:"`) in `mir/encode/wire.tersus` with typed `ValidatorSymbol` variants.
- Replace the 44 raw string constructor checks in `lib/validation/driver.tersus` with a shared tagged wire codec in `lib/data/`.
- Move hardcoded auto-injected proof rules `"eqToLtPlus1"` and `"eqToGtZero"` (`mir/encode/contracts.tersus:164-205`) into `std::core` as ordinary proof rules.

### Phase 8: Bootstrap, Runtime Boundary, and Driver Cleanup

Remove the final string-manipulation hacks in the compiler driver and bootstrap pipeline.

- Add explicit `--symbol-prefix` and `--entry-symbol` options to `mir/emit` (with external `@tersus_rt_state` declaration for secondary units) so `combineUnifiedSeed` links `C1`/`F1`/`E1` directly without raw LLVM IR line rewriting (`bootstrap.tersus:352-405`).
- Emit a structured `hosted: Bool` fact from `DefKind::ExternFn` presence during emission/verification, deleting `irUsesForeignExtern` (`bootstrap.tersus:70-78`) raw `declare ` scanning.
- Replace hardcoded `@tersus_rt_state` slots `39`/`40` in `unifiedMainDispatcherIr` (`bootstrap.tersus:415-481`) with a named runtime helper (`@tersus_set_args`), and generate `entry_fast.ll` / `entry_checked.ll` from a single source of truth instead of duplicating `tersus/bootstrap/entry_fast.ll` inside `bootstrap.tersus`.
- Replace the hardcoded 22-function `runtimeDriverSource` string (`bootstrap.tersus:80-114`) with direct validation of `std::sys::runtime` via `@export` entry discovery.
- Remove the silent `checkPostValidateErase` skip (`compiler.tersus:1012-1013`) and verify full-pipeline end-to-end cleanliness with a final special-casing audit.

---

### Phase 9: Retire obsolete storage predicates

**Merged** in [#459](https://github.com/weirdev/tersus/pull/459) as `4646ff82`. The bulk-free analysis now accounts for implicit local drops, and move analysis visits the other struct fields as well as the container element.

### Phase 10: Resolve compiler roles through definitions

**Merged 2026-12-17** in [#466](https://github.com/weirdev/tersus/pull/466) as `31ef1389`. Corrected the `Box<Array<T, N>>` layout, centralized primitive and closure-mode tags, and replaced allocator, clone and thread name matching with definition lookups.

### Phase 11: Unify generic parsing, erasure and runtime exports

**Merged 2026-12-18** in [#472](https://github.com/weirdev/tersus/pull/472) as `323c8b731205`. List and Box now use the same optional trailing region rules as other generic types. Tuple erasure uses Deref metadata. Explicit C exports and structured chunk boundaries replace most runtime adapters and IR rewriting.

A user function verified to return `73` returned `0` when exported as `tersus_argCount`. Elaboration now rejects that collision and the emitter checks ownership before omitting a function body. Generated Clone and Drop calls honor the selected symbol. All 14 final CI checks passed, including the cold compiler and runtime fixpoint, with compiler seed `e7fe8dbf6a56` and runtime `79b5162a825c`. The earlier runner disconnect did not establish OOM: matched local F1 runs on Perf Wave 3 peaked near 14.65 GiB on both base and PR. The final Perf Wave 4 frontend CI job passed in 14m08s.

### Phase 12: Check reference lifetimes and runtime ownership

**Local only, MT-011, `9ae387a4`.** Resolve generic field types when checking references captured by `Thread::spawn`, use verified metadata for physical bridges, retire redundant MIR protocol records and remove obsolete unsized array operations. Restrict `@runtimeProvided` to named exports in the runtime module. Three invalid programs passed checking before this fix. All 10 Phase 12 and 5 inherited Phase 11 cases passed after it, and the runtime was byte-identical. Independent review did not return a verdict; keep promotion blocked until review passes. On promotion, reconcile the new TLS adapters, parallel emitter and standard-library pruning with the merged Phase 11 code.

### Phase 13: Use typed metadata and shared MIR helpers

**Local only, MT-023, `1a17c8ad` on `9ae387a4`.** Replace integer tags with `TyKind` and `AstRel`, share MIR name and operation helpers, and use definition metadata for generated methods. Independent review caught unvalidated input entering generated invariant declarations and inconsistent allocator lookup. Re-review passed after the fixes and positive parser regressions. Verified `T1 == T2 == T3` byte-identical (`8693cf9098f1`), `R1 == R0` byte-identical (`e74936a90af0`), uncached `validate-self` (`116aa19fd199ab02`), and 57 rawcell, 41 allocator and 4 runtime-ownership tests. Syscall tracing traced the earlier intermittent pre-Perf-Wave-4 `mono-ownership-emit` failure to `compiler/os/os.tersus:986`'s hardcoded 30m `poll()` timeout (`1,727.9s` emitter wait on the older base, well below timeout on current `master`).

### Phase 14: Replace remaining container name and shape shortcuts

**Local only, MT-045, `544b2bbc` on `1a17c8ad`.** Removed remaining `List`/`Box` dispatch in proof field lookup (`proofs.tersus`), unified recursive trait/impl and generic/projected bound matching (preserving allocator regions, trait arguments, shared-reference `Clone` in `elaborate` and `mir/copies`, plain function payloads in storage, and `st.ty` preservation across cached layout-only `ensureInstance` lookups), replaced structural `Addr, Int, Int` (`isListLayoutStruct`) matching with validated `@model(sequence)`/`@model(box)` role + exact physical-layout checks across reader/verifier/moves/optimizer/ownership/emitter, registered normalized canonical `DefId`s in `mir/mono/mono.tersus`, and removed literal `List`/`Box` rendering and dead `boxPayload`/`cloneElement`. Passed independent spec (`d176eb59`) and quality (`12067636`) reviews, `T1 == T2 == T3` (`eee07c642226`), `R2 == R0` (`e74936a90af0`), uncached `validate-self` (`d0343fda468d1232`), 13/13 integration suites, and 4,938/4,938 corpus cases (including 42 new `testPhase14` cases).

### Phase 15a: Verifier `@localInvariantGen` metadata, `LocalKind` dedup, and deep-clone optimization

**Local only, `83e5b593` on `544b2bbc` (`depends_on=MT-045`).** Replaced `::localOpenInternal`/`::localCloseInternal` suffix slicing in `lib/mir/verify/verify.tersus` with `DefTable` `@localInvariantGen(open)`/`(close)` lookup (following monomorphized `originDef` chains), consolidated duplicated `$local`/`$index`/`$list`/`$lo`/`$hi`/`$tuple`/`$struct`/`$element`/`$old` decoding onto `lib/data/meta/meta.tersus` helpers across `mir/encode/notes.tersus` and `elaborate/{lower,lowerbuild}.tersus`, and replaced `needsDropIn` with recursion-safe `fieldNeedsDeepClone` in `lib/mir/emit/{types,helpers}.tersus` (fixing non-`Drop` custom `Clone` and `BulkFree`/Arena element cloning while collapsing plain structs/enums to `@llvm.memcpy`). Passed independent review (independent review), `T2 == T3` (`a3b0f6d790d9`), `R2 == R0` (`e74936a90af0`), uncached `validate-self` (`afe0a815ac5d3544`), 13/13 integration suites (including compiled-in `testCloneHelperIr`), and 4,938/4,938 corpus cases.

### Phase 15b: Structured stdlib dependency pruning and shared TLS slot constants

**Local only, MT-043, `7247401d` on `master` `ce5b778a9c1b` (`depends_on=none`).** Replaced raw `scanTokenTextStdMods` (`findStr("std$")` + hardcoded `Slice`/`MutSlice`) in `compiler/compiler.tersus` with `compiler/stddeps/stddeps.tersus` (`StdModIndex` built from `StdLibCache` `FullProgram` defs/reverse impl-owners + structured MIR walker `collectProgramStdMods`, `0x1f` manifest separator), and shared `rtStateWordCount()` (`2048`) and `slotThreadsStarted()` (`1796`) from `std::sys::mem` into `compiler/bootstrap/bootstrap.tersus`. Passed independent review (`3a09b7a3`, 4 under-pruning bugs caught and fixed), `T1 == T2 == T3` (`d0c52331731b`, 14m01s–14m08s, 9.11 GiB RSS), `R1 == R0` (`6eb31b0f2ae6`), uncached `validate-self` (`cd060a82b57279a0`, 1m36s), 13/13 integration suites, and 5,064/5,064 corpus cases.

## Sequencing & Verification

```
Phase 0 (Validation spike for ordinary List)
   │
   ▼
Phase 1 (Dead residue, bugs, legacy v1/unchecked removal)
   │
   ▼
Phase 2 (Real lexer, reserved keywords, @attr syntax)
   │
   ▼
Phase 3 (DefId + DefTable, structured Type/Local/MirIntrinsic, one-way mangling)
   │
   ├──────────────────────────────┐
   ▼                              ▼
Phase 4 (First-class Tuple,    Phase 5 (@lang attrs, thin package.tersus,
         Fn traits, NoRef)              stdlib ABI/cold/prelude decoupling)
   │                              │
   └──────────────┬───────────────┘
                  ▼
Phase 6 (Ordinary List & Box on Addr/Block; drop mir/lists & opt/collections)
                  │
                  ├──────────────────────────────┐
                  ▼                              ▼
Phase 7 (Validator & proof-encoder        Phase 8 (Bootstrap IR emission,
         typed enums & codec)                      runtime boundary & driver)
```

Every implementation phase (Phases 1–8) must satisfy before merging:
1. `./tersus test tests/corpus` (all 8 shards green) and all 5 native integration suites under `tests/integration/`.
2. `./tersus validate-self` (uncached 3-side self-certification green).
3. `./tersus bootstrap --check-fixpoints` (`T0 == T1 == T2` byte-identical) with regenerated seed pins when the compiler/frontend/emitter/runtime changes, keeping peak rebuild RSS within CI limits.
4. Design docs (`LANGUAGE.md`, `MIR.md`, `DROPS.md`, `REFERENCES.md`, `POINTERS.md`, `AGENTS.md`) updated in the same phase whenever syntax, IR, or bootstrap contracts change.
