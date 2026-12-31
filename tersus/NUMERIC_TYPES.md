# Tersus Numeric Types & Operations Master Plan

**Status:** Approved 2026-12-13.
- **Phase 1 DONE (2026-12-13):** Hybrid `ValInt` (`Small(I64)` + `Big(Box<BigInt>)` base-$2^{30}$ limbs) across `lib/validation/` and `WBigInt` (`I <decimal>`) wire encoding in `lib/mir/encode/`. Merged to `master` as PR #434 (`1e0a4663`).
- **Phase 2 DONE (2026-12-14):** Unified 12-type integer matrix (`I8..I128`, `ISize`, `U8..U128`, `USize` with nominal `ISize`/`USize` distinction and `Int`/`Byte` aliases), Rust-style integer literals (`0x`/`0b`/`0o`, `_`, `i8..usize` suffixes, 128-bit contextual coercion), native-width LLVM codegen (`i8`/`i16`/`i32`/`i64`/`i128`), unified range-checked `intrinsic::cast*` + equal-width `intrinsic::bitCast*`, `std::word` & `Hash` impls, and freestanding pure-Tersus 128-bit division/remainder (`@__udivti3`/`@__umodti3`/`@__divti3`/`@__modti3`) + decimal printing. Merged to `master` as PR #437 (`afdecff2`).
- **Phase 3 DONE (2026-12-14):** Zig-style wrapping (`+%`, `-%`, `*%`, unary `-%`), saturating (`+|`, `-|`, `*|`), bitwise (`&`, `|`, `^`, `!` overloaded on `Bool` and all 12 int types, `<<`, `>>` via adjacent zero-whitespace `Gt`+`Gt` preserving nested generics `List<List<T>>`), and all 16 compound-assignment operators (`+=`, `-=`, `*=`, `/=`, `%=`, `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=`, `&=`, `|=`, `^=`, `<<=`, `>>=` across variables, `&mut` derefs, direct struct fields, and tuple parts); compile-time `0 <= rhs < width(T)` shift proofs; native LLVM intrinsics (`@llvm.{s,u}{add,sub}.sat`, overflow-mul saturating clamp, `ctlz`/`cttz`/`ctpop`/`bswap`/`fshl`/`fshr`, zero libcalls); `std::word` bit methods and `impl Hash` for `I128`/`U128`. - **Phase 4 DONE (2026-12-15):** Checked arithmetic (`+`, `-`, `*`, `/`, `%`, unary `-`) and ordering (`<`, `<=`, `>`, `>=`) on all 11 non-`I64` integer types (`I8`, `I16`, `I32`, `I128`, `ISize`, `U8`, `U16`, `U32`, `U64`, `U128`, `USize`) with compile-time no-overflow proof obligations (`MIN <= math_result <= MAX`, `b != 0`, signed `!(a = MIN && b = -1)`), unbounded mathematical integer arithmetic in proof contexts (`affirm`/`define`/`rewrite`/`invariant`/`shrinks`), `ValInt` interval multiplication/division/remainder bounds in `lib/validation/evaluation.tersus`, and trap-free native-width `nsw`/`nuw` + `ult`/`ugt`/`ule`/`uge` LLVM codegen. Verified on `4646ff82`: `T1 == T2` (`0f1adb33cb1c82ba6d8104b81db98c80619a5ae197f32621b6a64af3d1c93f65`), `R1 == R2` (`c019ac2a4222947fa72a35d2c3d780cd9f9532455fa6dcb8f5d5e3586b072c94`), `validate-self` OK (`e4ce270909b632f2`), `elf_audit_test` OK.
- **Phase 5 DONE (2026-12-16):** Floating-point types (`F32`, `F64`, `RawF32`, `RawF64`), compile-time `!isNan` proofs, native LLVM float/double codegen, freestanding Clinger decimal parser, and pure-Tersus `fmod`/`printFloat` runtime (zero libc/libm). Merged to `master` as PR #468.
- **Phase 6 DONE (2026-12-29):** Compile-time no-overflow proofs on checked `I64` (`Int`) arithmetic (`+`, `-`, `*`, `/`, unary `-`), complete retirement of runtime `@tersus_overflow` traps (`rtSymOverflow`, `rtFailOverflow`, `Gen.hasOverflow`, `intMin()`), uniform bounded-integer enforcement across runtime and ghost values (with exact mathematical integers in proof contexts and unnamed comparison/arithmetic temps inside `ghost fn` bodies via `computeExactGhostTemps`), proof-argument and sequence-cap soundness hardening across `lib/mir/encode/` (`typeFacts`, `proofCallFactsFor`, `exprProofCallFactsFor`, `checkProofArgBounds`, `proofCtor`, `proofPushSteps`/`proofArraySteps`, `proofSeqs` with `extracted` & `copyProofValueMeta`, `assumeReturnIntBounds`, `addMutPost`, and excluding unchecked runtime sequence growth from `inputReaders`) and `lib/validation/` (`isIndexedI64Bound`, monotonic `IntervalBounds`), and full migration of compiler, stdlib, examples, integration tests, and corpus. Seeds are pinned in `bootstrap/*.sha256`; soundness cases are in `tests/corpus/checked_arith.tests`.
**Baseline:** `master` `491db71d` (2026-12-12, unified 2-seed self-hosted compiler after Special-Casing Removal Phases 1–4 and `async`/`await` step 28b).
**Repository:** `github.com/weirdev/tersus`. Every phase is scoped strictly to this single repository and lands as an independently shippable PR verified by full corpus tests, integration suites, `validate-self`, and unified 2-seed fixpoint (`T1 == T2`, `R1 == R2`).

---

## Integer ergonomics

[Current surface rules](LANGUAGE.md#choosing-the-width-of-a-calculation) supersede the original restriction to literal coercion. Integer value conversion is implicit only when the source type's entire range is representable. A mixed pair has a symmetric join; a typed destination guides checked arithmetic, but never changes the width of an explicit wrapping, saturating or bitwise operation. An `as` conversion checks the range after evaluating its operand. Proof arithmetic stays mathematical. `T::fits` spells the two bounds without a runtime conversion.

The validator checks inferred accumulator bounds at entry and on continuing paths. For checked multiplication at the widest width it can use an observed floor quotient and the sign of the divisor to compare a product to a bound. It must not infer equality from a floor quotient alone.

## Intent

Tersus currently provides `Int` (64-bit signed, runtime overflow traps, alias `I64`), `Byte` (8-bit unsigned, alias `U8`), and five storage-only fixed-width integers (`I8`, `I16`, `I32`, `U16`, `U32`) that support only `from`/`toInt` and `=`/`!=`. There is no `U64`, `I128`, `U128`, `ISize`, `USize`, or floating-point type; arithmetic and ordering exist only on `Int`; wrapping and saturating operations do not exist; and bitwise operations are restricted to `intrinsic::bitAnd`/`bitOr`/`bitXor`/`shl`/`lshr` on `Int`.

This master plan establishes a complete, uniform, proof-checked numeric system:

- **Full Rust integer matrix**: `I8`, `I16`, `I32`, `I64`, `I128`, `ISize`, `U8`, `U16`, `U32`, `U64`, `U128`, `USize`, replacing `Int` and `Byte` completely, with `USize` for sequence lengths, indices, and memory offsets.
- **Compile-time no-overflow proofs** on all checked integer arithmetic (`+`, `-`, `*`, `/`, unary `-`), eliminating runtime overflow traps on proved code.
- **Zig-style operators** for wrapping (`+%`, `-%`, `*%`, unary `-%`), saturating (`+|`, `-|`, `*|`), and bitwise (`&`, `|`, `^`, `!`, `<<`, `>>`) operations across all 12 integer types.
- **Standard non-NaN floating-point types (`F32`, `F64`)** carrying a `!isNan` type invariant (allowing `±Inf`, proving every arithmetic op NaN-free, giving total ordering and reflexive `Eq`/`Hash`) paired with **bitwise-identical NaN-allowing counterparts (`RawF32`, `RawF64`)** for raw IEEE-754 computation and C FFI.

---

## Goals

- Replace `Type::TInt` / `Type::TByte` / `Type::TWord` with unified `Type::TInt { kind: IntKind }` and add `Type::TFloat { kind: FloatKind }` across `lib/data/`, `lib/parser/`, `lib/elaborate/`, `lib/mir/`, and `lib/validation/`.
- Upgrade `lib/validation/` to hybrid `I64` fast path + pure-Tersus `BigInt` fallback (`ValInt`) so `I64` overflow checks, `U64`, `I128`, `U128`, and Fourier-Motzkin coefficient scaling never lose soundness or precision to 64-bit solver overflow while preserving validation speed and RSS on `<= 64`-bit code.
- Support native-width LLVM IR codegen (`i8`/`i16`/`i32`/`i64`/`i128`/`float`/`double`), trap-free `nsw`/`nuw` arithmetic on proved integer ops, and pure-Tersus freestanding runtime support for 128-bit division/remainder and 128-bit/float formatting and parsing (preserving zero libc/`libm`/`libgcc` freestanding ELF64 binaries).
- Retire `Int`, `Byte`, and runtime `@tersus_overflow` traps cleanly once all compiler, stdlib, example, and corpus code is migrated.

## Non-goals

- Arbitrary-precision runtime `BigInt` or decimal fixed-point surface types (the validator's internal `BigInt` is an implementation detail of `lib/validation/`).
- `F16` / `F128` half/quad floats or SIMD vector types (future extensions over the same `FloatKind` / primitive architecture).
- Implicit narrowing, integer-to-float coercion and conversions justified only by path-dependent facts.
- Changing the freestanding 2-seed bootstrap architecture (`tersus.ll` + `runtime.ll`) or introducing libc/`libm`/`libgcc` dependencies.

---

## Architecture & Design Decisions

### 1. Unified Primitive Type System

`lib/data/codec/codec.tersus` defines two canonical primitive enums:

- `enum IntKind { I8, I16, I32, I64, I128, ISize, U8, U16, U32, U64, U128, USize }`
  - `ISize` and `USize` are distinct nominal types (64-bit on Linux x86-64, 8 bytes, align 8), never silently unified with `I64`/`U64`.
  - Exact C ABI layout: `I8`/`U8` = 1B (align 1), `I16`/`U16` = 2B (align 2), `I32`/`U32` = 4B (align 4), `I64`/`U64`/`ISize`/`USize` = 8B (align 8), `I128`/`U128` = 16B (align 16).
- `enum FloatKind { F32, F64, RawF32, RawF64 }`
  - `F32` / `RawF32`: IEEE-754 binary32 (`float`, 4B, align 4).
  - `F64` / `RawF64`: IEEE-754 binary64 (`double`, 8B, align 8).
  - `F32`↔`RawF32` and `F64`↔`RawF64` are bitwise identical in memory and registers; conversions `toRaw` and `fromRaw` emit zero runtime instructions.

### 2. Surface Syntax, Operators, Precedence, and Literals

- **Operators**:
  - Checked arithmetic: `+`, `-`, `*`, `/`, `%`, unary `-` (signed ints & floats).
  - Wrapping arithmetic (Zig-style): `+%`, `-%`, `*%`, unary `-%` (all 12 int types).
  - Saturating arithmetic (Zig-style): `+|`, `-|`, `*|` (all 12 int types).
  - Bitwise: `&`, `|`, `^`, `<<`, `>>`, unary `!` (overloaded with `Bool` NOT). `>>` is arithmetic right shift (`ashr`) on signed ints and logical right shift (`lshr`) on unsigned ints.
- **Precedence** (tightest to loosest):
  1. Unary: `-`, `-%`, `!`, `&`, `&mut`, `*`
  2. Multiplicative: `*`, `/`, `%`, `*%`, `*|`
  3. Additive: `+`, `-`, `+%`, `-%`, `+|`, `-|`
  4. Shift: `<<`, `>>`
  5. Bitwise AND: `&`
  6. Bitwise XOR: `^`
  7. Bitwise OR: `|`
  8. Relations: `=`, `!=`, `<`, `<=`, `>`, `>=`
  9. Logical AND: `&&`
  10. Logical OR: `||`
- **Lexer / parser disambiguation**:
  - Keep `>` as single `TokenKind::Gt` in the lexer; combine adjacent zero-whitespace `Gt` + `Gt` tokens into `>>` only in binary shift expression parsing. Nested generics (`List<List<I32>>`, `Box<Array<U8, 4>>`) remain unaffected.
  - `&` in prefix position is borrow (`&e`, `&mut e`); in binary position after a complete operand it is bitwise AND.
  - `.` starts a float fractional part only when immediately followed by an ASCII digit (`0-9`), preserving `0..n` range syntax and `1.toI64()` method calls.
- **Literals & coercion**:
  - Integer literals: decimal (`42`, `1_000_000`), hex (`0xff`), binary (`0b1010`), octal (`0o755`), optional suffix (`i8`, `i16`, `i32`, `i64`, `i128`, `isize`, `u8`, `u16`, `u32`, `u64`, `u128`, `usize`).
  - Float literals: decimal fraction and/or exponent (`3.14`, `1.0e-5`, `2e10`, `1_000.5`), optional suffix (`f32`, `f64`).
  - Unsuffixed integer literals coerce contextually to any expected `TInt` (checked against `[MIN(T), MAX(T)]` at elaboration) and default to `I64` when unconstrained. Unsuffixed float literals coerce to any expected `TFloat` and default to `F64`.

### 3. Integer Semantics & Validator Model

- **Hybrid `ValInt` in `lib/validation/`**:
  - `ValInt` stores an inline 64-bit signed fast path (`Small { v: I64 }`) and promotes transparently to pure-Tersus arbitrary-precision `Big { neg: Bool, limbs: List<U32> }` only when a constant (e.g., `U64 >= 2^63`, `I128`, `U128`) or intermediate arithmetic bound (difference-graph path weight, `I64` overflow check, Fourier-Motzkin coefficient elimination) exceeds signed 64-bit range.
  - Wire encoding between `lib/mir/encode/` and `lib/validation/driver.tersus` keeps compact integer tokens for `I64`-fitting constants and emits tagged decimal strings for out-of-`I64` constants.
- **Checked integer operations (`+`, `-`, `*`, `/`, `%`, unary `-`)**:
  - After contextual literal typing and lossless operand conversion, both operands of a checked integer operation share one `IntKind`.
  - Proof obligations in `lib/mir/encode/`:
    - `a + b`, `a - b`, `a * b`: prove `MIN(T) <= math_result <= MAX(T)`.
    - `-a` (signed only; refused on unsigned): prove `a > MIN(T)`.
    - `a / b`: prove `b != 0` and (signed) `!(a = MIN(T) && b = -1)`. Signed `/` and `%` use floor division (consistent across all signed widths); unsigned `/` and `%` use unsigned Euclidean division.
    - `a % b`: prove `b != 0`.
  - **Proof-context arithmetic**: inside `affirm`, `define`, `rewrite`, `invariant`, and `shrinks`, integer `+`, `-`, `*` evaluate in exact unbounded mathematical integers with no overflow obligation, so contracts like `affirm a + b <= I64::MAX;` and variants like `shrinks n - i` express bounds cleanly without circularity.
- **Wrapping (`+%`, `-%`, `*%`, unary `-%`)**:
  - Zero overflow proof obligations. Result is guaranteed in `[MIN(T), MAX(T)]`, constant-folded exactly mod $2^W$, and proved equal to the exact mathematical result whenever the validator knows the mathematical result is already in `[MIN(T), MAX(T)]`.
- **Saturating (`+|`, `-|`, `*|`)**:
  - Zero overflow proof obligations. Result is guaranteed in `[MIN(T), MAX(T)]`, constant-folded with clamping, satisfies monotonicity facts (`a +| b >= a` when `b >= 0`, `a -| b <= a` when `b >= 0`, `a -| b = 0` when unsigned `a <= b`), and equals the mathematical result when proved in range.
- **Bitwise (`&`, `|`, `^`, `!`, `<<`, `>>`)**:
  - Shift count (`<<`, `>>`) takes the same integer type (contextual literal coercion supports `x << 3`) and requires proving `0 <= rhs < width(T)`.
  - Validator knows type range, exact constant folding, `0 <= a & b <= min(a, b)` when either operand is non-negative, `a | b >= max(a, b)` for non-negative operands, and right-shift upper/non-negative bounds.
  - `std::word` provides bit operations. Import `std::num` for `checkedAdd`, `checkedSub`, `checkedMul`, `checkedDiv` and fallible integer conversions.

### 4. Floating-Point Semantics & Validator Model

- **Type invariant on `F32` / `F64`**: `!isNan(x)` (`±Inf` allowed).
- **NaN-freedom proof obligations on `F32` / `F64`**:
  - `a + b`: prove `!(isPosInf(a) && isNegInf(b)) && !(isNegInf(a) && isPosInf(b))` (discharged by `isFinite(a) || isFinite(b)` or same-sign facts).
  - `a - b`: prove `!(isPosInf(a) && isPosInf(b)) && !(isNegInf(a) && isNegInf(b))` (discharged by `isFinite(a) || isFinite(b)` or opposite-sign facts).
  - `a * b`: prove `!(a = 0.0 && isInf(b)) && !(isInf(a) && b = 0.0)` (discharged by `(isFinite(a) && isFinite(b))`, or one operand finite and non-zero).
  - `a / b`: prove `!(a = 0.0 && b = 0.0) && !(isInf(a) && isInf(b))` (discharged by `b != 0.0 && (isFinite(a) || isFinite(b))`, or `isFinite(a) && a != 0.0`).
  - `a % b`: prove `isFinite(a) && b != 0.0`.
  - Unary `-a`: always NaN-free (preserves `!isNan`, `isFinite`, flips `±Inf` sign).
- **Validator float fact layer** (strictly isolated from integer linear arithmetic):
  - Tracks `isFinite`, `isPosInf`, `isNegInf`, `isNan`, zero/sign facts, exact IEEE bit-pattern constant folding for literals, uninterpreted congruence, total-order closure (`<`, `<=`, `>`, `>=`) on `F32`/`F64`, and conservative bounded-magnitude finiteness propagation (`|a| <= B1 && |b| <= B2` with `B1 + B2 <= MAX_FINITE` ⇒ `isFinite(a + b)`, and analogous product/quotient bounds) so chained finite float arithmetic composes cleanly.
- **Equality, hashing, and `RawF*` bridge**:
  - Without NaN, IEEE-754 `fcmp oeq` (`-0.0 = +0.0`) is reflexive, symmetric, and transitive. `F32`/`F64` implement `Copy`, `Clone`, `Eq`, `Hash` (canonicalizing `-0.0` to `+0.0` bits), and `Format`.
  - `RawF32`/`RawF64` have no NaN-freedom obligations on arithmetic, use IEEE-754 `fcmp oeq/une/olt/ole/ogt/oge`, and do **not** implement `Eq` or `Hash`. They provide `totalEq`, `totalCmp`, `toBits`, `fromBits`, `isNan`, `isInf`, `isFinite`.
  - Conversions: `x.toRaw()` (`F64 -> RawF64`), `F64::fromRaw(r)` (precondition `affirm !r.isNan();`), `F64::tryFromRaw(r) -> Option<F64>`.

### 5. LLVM Codegen & Freestanding Runtime

- **Native-width LLVM registers**: emit `i8`, `i16`, `i32`, `i64`, `i128`, `float`, `double` directly in registers and memory (retiring the `i64`-widening register convention for narrower ints).
- **Trap-free checked arithmetic**: once the validator proves no overflow, checked `+`, `-`, `*` emit `add`/`sub`/`mul` with `nsw` (signed) or `nuw` (unsigned) directly, retiring runtime `@tersus_overflow` branches.
- **Saturating & bit intrinsics**: emit `@llvm.{s,u}{add,sub}.sat.iW`, overflow-intrinsic + clamped `select` for `*|`, `@llvm.{fshl,fshr,ctpop,ctlz,cttz,bswap}.iW`.
- **Freestanding zero-libc/libgcc runtime (`lib/std/sys/runtime.tersus`)**:
  - Pure-Tersus 128-bit division/remainder helpers (`@tersus_udiv128`, `@tersus_sdiv128`, `@tersus_urem128`, `@tersus_srem128`, and/or exported `__udivti3`/`__divti3`/`__umodti3`/`__modti3`) so x86-64 `-nostdlib -static` never pulls `libgcc`.
  - Pure-Tersus freestanding decimal formatting and parsing for `I128`, `U128`, `F32`, `F64`, `RawF32`, `RawF64` (zero `snprintf`/`strtod`/`libm`), preserving ELF64 static audit compliance.

---

## Implementation Phases

Every phase targets `github.com/weirdev/tersus` alone, ships with unit/corpus tests, and passes `validate-self`, all corpus shards, integration tests, and byte-identical bootstrap fixpoints (`T1 == T2`, `R1 == R2`).

### Phase 1: Hybrid `I64` + `BigInt` Validator Arithmetic
- **Scope**: `lib/validation/` (new `valint.tersus` plus updates to `model`, `differences`, `linear`, `evaluation`, `joins`, `relations`, `driver`) and `lib/mir/encode/` (big-int constant wire encoding).
- **Outcome**: All validator constants, difference bounds, constant folding, and Fourier-Motzkin linear arithmetic operate on `ValInt` (`Small(I64)` fast path + `Big(List<U32>)` fallback). Zero surface language changes; benchmark corpus validation time and peak RSS to confirm negligible overhead on the `Small` fast path.

### Phase 2: Unified Integer Matrix (`I8..I128`, `ISize`, `U8..U128`, `USize`), Native-Width Codegen & 128-bit Freestanding Runtime
- **Scope**: `lib/data/codec/`, `lib/data/intrinsics/`, `lib/parser/`, `lib/elaborate/`, `lib/mir/{verify,encode,opt,emit}/`, `lib/std/word/`, `lib/std/sys/runtime.tersus`.
- **Outcome**: Collapse `TInt`/`TByte`/`TWord` into `Type::TInt { kind: IntKind }` (keeping `Int`/`Byte` as temporary surface aliases for `I64`/`U8` through Phase 6). Add `U64`, `I128`, `U128`, `ISize`, `USize`; Rust-style integer literals (`0x`, `0b`, `0o`, `_`, suffixes, contextual coercion); native-width LLVM IR (`i8..i128`); pure-Tersus 128-bit freestanding div/rem/print helpers; and validator `[MIN, MAX]` invariants for all 12 integer types.

### Phase 3: Zig-Style Wrapping (`+%`, `-%`, `*%`), Saturating (`+|`, `-|`, `*|`), and Bitwise (`&`, `|`, `^`, `!`, `<<`, `>>`) Operators
- **Scope**: `lib/parser/{lexer,syntax}/`, `lib/data/`, `lib/elaborate/`, `lib/mir/{verify,encode,opt,emit}/`, `lib/validation/`, `lib/std/{num,ops,bitset,sys/sha256}/`.
- **Outcome**: Full support for wrapping, saturating, and bitwise operators (with adjacent-`Gt` shift parsing) across all 12 integer types, shift-range proof checks (`0 <= rhs < width`), validator range/constant/monotonicity/bitAnd facts, LLVM intrinsics, and `std::num` bit-manipulation + checked/overflowing helpers. Migrate `std::sys::sha256`, `std::bitset`, and `std::ops` hashing onto the new operators ahead of Phase 6.

### Phase 4: Checked Arithmetic, Ordering, and Compile-Time No-Overflow Proofs on Fixed-Width & Unsigned Integers
- **Scope**: `lib/elaborate/`, `lib/mir/{verify,encode,opt,emit}/`, `lib/validation/`.
- **Outcome**: Enable `+`, `-`, `*`, `/`, `%`, unary `-`, and `< <= > >=` on all 11 non-`I64` integer types (`I8`, `I16`, `I32`, `I128`, `ISize`, `U8`, `U16`, `U32`, `U64`, `U128`, `USize`) with compile-time no-overflow proof obligations (`MIN <= res <= MAX`, `b != 0`, signed `!(a = MIN && b = -1)`) and trap-free `nsw`/`nuw` LLVM codegen. Keep proof-context arithmetic mathematically unbounded.

### Phase 5: Floating-Point Types (`F32`, `F64`, `RawF32`, `RawF64`) with NaN-Freedom Proofs
- **Scope**: `lib/data/`, `lib/parser/`, `lib/elaborate/`, `lib/mir/{verify,encode,emit}/`, `lib/validation/`, `lib/std/{float,string,sys/runtime}/`.
- **Outcome**: Add `F32`/`F64` (with `!isNan` invariant, NaN-freedom proof obligations, total order, `Eq`, canonical `Hash`) and `RawF32`/`RawF64` (unrestricted IEEE-754, no `Eq`/`Hash`, `toRaw`/`fromRaw`/`tryFromRaw`). Add float literals/suffixes, isolated validator float fact layer with finiteness & bounded-magnitude propagation, LLVM `float`/`double` codegen, and freestanding pure-Tersus float formatting/parsing.

### Phase 6: Compile-Time No-Overflow Proofs on `I64`
- **Scope**: `lib/mir/encode/`, `lib/mir/opt/arith.tersus`, `lib/mir/emit/`, `lib/std/`, `lib/data/`, `lib/parser/`, `lib/elaborate/`, `lib/mir/`, `lib/validation/`, `compiler/`, `examples/`, `tests/corpus/`, `tests/integration/`.
- **Outcome**: Enable compile-time no-overflow proofs on `I64` checked `+`, `-`, `*`, `/`, unary `-`. Add bounds contracts or switch intentional wrap-around math (hashing, checksums, bit tricks) to `+%`/`-%`/`*%` across the compiler, stdlib, and corpus. Retire runtime `@tersus_overflow` trap emission and simplify `lib/mir/opt/arith.tersus`. Enforce the uniform bounded-integer rule across runtime, ghost, and proof calls (`proofCtor` checks field bounds and struct invariants, generic proof calls preserve unchecked return bounds and proof-sequence tracking, and erased ghost code cannot invoke aborting runtime sequence-growers or `intrinsic::trap` and proves the `2^48` sequence-length cap statically).

### Phase 7: `USize` Sequence/Memory Indexing & Retire `Int` / `Byte`
- **Scope**: Full repository (`lib/`, `compiler/`, `examples/`, `tests/`, `LANGUAGE.md`, `MIR.md`, `POINTERS.md`, `DATA_MODEL.md`, `README.md`, `bootstrap/`).
- **Outcome**: Switch `size()`, `get`/`set`, `Array<T, N>`, `Addr::alloc`/`offset`, `List.len`/`cap`, and `for` ranges to `USize`. Migrate all remaining `Int` → `I64`/`USize` and `Byte` → `U8` occurrences, remove the `Int` and `Byte` surface type names and legacy residue, reseed `tersus.ll` + `runtime.ll` with certified `T1 == T2` and `R1 == R2`, and bring all docs into sync.
