# Follow-Up #5: Next-Wave Pattern Matching in Tersus — Design & PR-by-PR Plan

**Date:** 2026-12-22  
**Codebase baseline:** `master` `5393cb8ae26a` (PRs 1–5 merged) + certified PRs 6–9 (`while let`, `Bool`/`Int` literals & half-open `a..b` ranges, nested `|` or-patterns, read-only `if` match guards; post-PR-9 AST record tag high-water mark: `308`).  
**Scope:**
1. Inclusive ranges (`a..=b`), `Byte` (`U8`) & fixed-width integer literals/ranges, and `Str`/`String` literal patterns
2. `@` bindings (`name @ Pat`)
3. Sequence patterns (`[]`, `[x]`, `[a, b]`, `[first, ..rest]`, `[..init, last]`, `[head, ..mid, tail]`) over `Array<T, N>`, `Slice<'a, T>`, and `List<T, a>`

---

## 1. Grounded Baseline Facts (Verified From Source)

Before designing new syntax or lowering, the following facts were verified directly against `5393cb8a` and the certified PR 6–9 patches:

| Area | Verified Source Fact | Design Consequence |
|---|---|---|
| **No `Char` type in Tersus** | Zero occurrences of `Char` across `tersus/lib/`. `lib/parser/lexer/lexer.tersus:634` uses `'` solely for `TokenKind::Lifetime` (`'a`, `'static`). Text is UTF-8 `Str<'a>` / `String` (`List<Byte>`). | Scope literal/range patterns explicitly to **`Byte` (`U8`) + fixed-width integers + `Str`/`String`**. Do not invent a `Char` type or `'a'`/`b'a'` lexer syntax in this wave. |
| **Integer types (`IntKind`)** | `lib/data/codec/codec.tersus:195–272`: `Type::TInt` (`I64`), `Type::TByte` (`U8`, `[0, 255]`), `Type::TWord { kind }` (`I8`, `I16`, `I32`, `I128`, `ISize`, `U16`, `U32`, `U64`, `U128`, `USize`). `lib/elaborate/exprnumeric.tersus:129–214`, `lib/mir/encode/scalarblocks.tersus:106–124, 254–294`, and `lib/mir/emit/operations.tersus:37–40, 109, 143` already model `Rel 0..5` (`=`, `!=`, `<`, `>`, `<=`, `>=`) on all 12 `IntKind`s with exact validator bounds and signed/unsigned LLVM `icmp`. | `Byte` and fixed-width integer patterns reuse existing `Rel` lowering and validator `ValInt` domain axioms with **zero validator TCB changes**. |
| **Lexer tokens** | `TokenKind::DotDot` (`19`) and `TokenKind::At` (`42`) exist (`lexer.tersus:24, 69, 558, 633`). **`TokenKind::DotDotEq` does not exist yet.** | PR 10 adds `TokenKind::DotDotEq` (tag `69`, after `Lifetime = 68`). PR 12 (`@`) needs **zero lexer changes**. |
| **`String` has no `Deref`** | `lib/std/string/string.tersus`: `Str<'a>` is `@lang("string_literal") struct Str<'a> { pub bytes: Slice<'a, Byte> }` (`Copy`); `String` is `struct String { pub bytes: List<Byte> }` with **no `impl Deref`**. Only `Box`, `Rc`, `Arc`, `Ref`, `RefMut` implement `Deref`. | `patterns.tersus` must recognize both `Str<'a>` and `String` directly as string scrutinees (after peeling `&`/`&mut` and `Deref` for `Box<String>`, `&String`, etc.). |
| **Post-PR-9 AST tags & ABI** | PR 6 adds `301` (`WhileLet`), `302` (`WhileLetPlan`); PR 7 adds `303` (`PatBool`), `304` (`PatInt`), `305` (`PatIntRange`); PR 8 adds `306` (`PatOr`); PR 9 adds `307` (`GuardedStmtArm`), `308` (`GuardedExprArm`). `AstNode` max variant payload is `AstInterface` (29 `Int`s = 232 B). `St` is 8,088 B. | Follow-Up #5 starts at **AST tag `309`**. All new pattern records live as `AstNode::Pat*` (kind `55`, `<= 6` scalar fields) with **zero new `AstStatement`/`AstExpression`/`St` variants** -> **+0 B ABI bloat** everywhere. |
| **`Slice<'a, T>` element borrowing gap** | `lib/std/core/storage.tersus:504–520`: `sliceGet` requires `T: Clone` (`clone(Addr::getAt(...))`). `Addr::getRef` (`builtintable.tersus:516`) requires `base(b) = p`, which rejects offset sub-slices where `addrIdx(s.addr) > 0`. | To uphold the **No Implicit Clones Invariant** (`AGENTS.md`) on non-`Clone` slices, PR 13 adds one verified builtin `Addr::getRefAt` (same contract as `cAddrGetAt` at `builtintable.tersus:548`, same 1-line LLVM emission as `AddrGetRef` at `emit/operations.tersus:257`) and `@model(sliceGetRef)` stdlib helper `sliceGetRef`. |
| **`Array<T, N>` ownership & drops** | `lib/mir/ownership/rewrite.tersus:103–138` (`takesField`) only tracks `ReadField` and `TupleIndex`. `lib/mir/ownership/drops.tersus:356` drops all `N` elements of `TArray` unconditionally (no per-index drop flags). Inline `Array<T, N>` has no `Block<T>`, so no zero-copy `Slice<T>` exists over a stack array. | Owned `Array<T, N>` sequence patterns bind `Copy` elements by value and non-`Copy` elements as read-only `Peek` views (no unsafe partial moves). Anonymous `..` works on `Array<T, N>`; named `..rest` is supported on `Slice`/`List` (and explicitly rejected on `Array` with a clear diagnostic, or deferred). |
| **`SliceMut<T, r>` & `MirMoves` aliasing** | `lib/std/core/types.tersus:68`: `SliceMut<T, r>` holds `xs: &mut List<T, r>` (whole-list exclusive loan). `lib/mir/moves/base.tersus:258–262`: `Step::SElem` distinguishes constant indices (`ea.idx = eb.idx`), but dynamic indices (`len - 1`) conservatively overlap all elements. | Matching `&mut List<T>`, `&mut Array<T, N>`, or `SliceMut` produces **read-only views** (same as `&mut Struct` / `&mut Enum` today), never aliasing `&mut` element or subslice splits. |

---

## 2. Detailed Design

### Feature 1A — Inclusive Ranges (`a..=b`) & `Byte` / Fixed-Width Integer Patterns (PR 10)

#### 2.1.1 Lexer & Grammar
- **Lexer (`lib/parser/lexer/lexer.tersus`):**
  - Add `TokenKind::DotDotEq` (tag `69`, right after `Lifetime = 68`).
  - At `b = 46` (`.`, line 557): check 3-byte `..=` (`i + 2 < n && nextB = 46 && nextB2 = 61`) before 2-byte `..` (`DotDot`) and 1-byte `.` (`Dot`).
  - **Interaction with expressions and loops:** In Tersus, `=` is never a unary prefix operator, so `..=` cannot collide with any valid `..` followed by `=`. Keep `..=` **pattern-only** in PR 10: `for i in a..=b` and `forall j in a..=b:` emit a targeted parse error (`"inclusive ranges (..=) are only supported in patterns; write a..(b + 1) in loops/quantifiers"`) so PR 10 stays tightly scoped without altering loop-bound proof encoding.
- **Parser (`lib/parser/syntax/syntax.tersus`):**
  - Extend `parsePatternIntText` into `parsePatternIntAtom` returning `(decText: String, suffixOpt: Option<IntKind>)`:
    - Accepts optional leading `-`, decimal / `0x` / `0b` / `0o` digits with `_` separators, and optional `IntKind` suffix (`u8`, `i8`, `i16`, `u16`, `i32`, `u32`, `i64`, `isize`, `u64`, `usize`, `i128`, `u128`).
    - Rejects negative unsigned literals (`-1u8`), malformed suffixes, and out-of-range suffixed literals immediately at parse time via existing `decimalInIntKindRange` (`lib/data/codec/codec.tersus`).
  - After parsing the first integer atom `lo`:
    - If next token is `TokenKind::DotDot`: parse `hi` and emit `AstNode::PatIntRange { lo, hi, line, col }` (half-open `lo..hi`, existing tag `305`).
    - If next token is `TokenKind::DotDotEq`: parse `hi` and emit `AstNode::PatIntRangeIncl { lo, hi, line, col }` (inclusive `lo..=hi`, new tag `309`).
    - Reject open-ended ranges (`a..`, `a..=`, `..b`, `..=b`) with exact diagnostics (consistent with PR 7).
  - For suffixed integer literals (`0u8`, `255u8`, `-128i8`, `10u32`):
    - Emit `AstNode::PatTypedInt { n, kind, line, col }` (tag `310`) or carry `kind: Option<IntKind>` on `PatTypedIntRange { lo, hi, kind, inclusive, line, col }` — even cleaner: store the raw suffix in the `Name` string OR add `PatIntLit` / `PatIntRangeIncl` with explicit `kind: Int` (`-1` for unsuffixed, `0..11` for `IntKind` tag). Let's check exact AST representation below (§4.1): keeping existing `PatInt` (`304`) and `PatIntRange` (`305`) byte-compatible for unsuffixed `Int` while adding `PatIntRangeIncl` (`309`, `lo: Int, hi: Int, line: Int, col: Int`) and `PatTypedInt` (`310`, `n: Int, kind: Int, line: Int, col: Int`) + `PatTypedIntRange` (`311`, `lo: Int, hi: Int, kind: Int, inclusive: Bool, line: Int, col: Int`) preserves 100% compatibility with existing PR 7 codec tests (`flat_pattern_codec.tersus`) and keeps every variant `<= 6` scalar fields (+0 B on `AstNode`)!
  - **Suffix consistency on ranges:**
    - `0..=255` (both unsuffixed): coerced to the scrutinee's `IntKind` (just like `0` in `b = 0` via `exprnumeric.tersus`).
    - `0u8..=255u8` (both same suffix): must match the scrutinee's `IntKind` (`Byte`/`U8`).
    - `0u8..=255` or `0..=255u8` (one suffixed, one unsuffixed): infer the unsuffixed endpoint to the suffix kind and check bounds against that kind.
    - `0u8..=10u32` (conflicting suffixes): reject with a type error at the range span.

#### 2.1.2 Exact Closed Domains & Overflow-Free Normalization
Every supported integer type maps to an exact closed interval `[domainMin, domainMax]`:

| Type | `IntKind` | Closed Domain `[domainMin, domainMax]` | Compiler Partition Representation | Exhaustive Without `_`? |
|---|---|---|---|---|
| `Byte` (`U8`) | `U8` | `[0, 255]` | Signed `Int` (`i64`) | **Yes** — e.g., `0..=127` + `128..=255` |
| `I8` | `I8` | `[-128, 127]` | Signed `Int` (`i64`) | **Yes** — e.g., `-128..0` + `0..=127` |
| `I16` / `U16` | `I16` / `U16` | `[-32768, 32767]` / `[0, 65535]` | Signed `Int` (`i64`) | **Yes** |
| `I32` / `U32` | `I32` / `U32` | `[-2^31, 2^31-1]` / `[0, 2^32-1]` | Signed `Int` (`i64`) | **Yes** |
| `Int` (`I64`) / `ISize` | `I64` / `ISize` | `[-2^63, 2^63-1]` | Signed `Int` (`i64`) | **Yes** — e.g., `I64_MIN..0` + `0..=I64_MAX` |
| `U64` / `USize` | `U64` / `USize` | `[0, 2^64-1]` | Unsigned `U64` (native in Tersus!) | **Yes** |
| `I128` / `U128` | `I128` / `U128` | `[-2^127, 2^127-1]` / `[0, 2^128-1]` | `I128` / `U128` (native in Tersus!) | **Yes** (optional: trivial to include with a tiny `PatScalarVal` helper, or explicitly defer 128-bit if we want zero extra arithmetic code — since Tersus natively supports `I128`/`U128` literals and comparisons, supporting all 12 `IntKind`s with one uniform `ScalarBound` struct `{ isUnsigned: Bool, lo: U64, hi: U64 }` or signed/unsigned dispatch for `<=64-bit` + `I128`/`U128` is clean; recommend **all 10 `<=64-bit` types (`Byte`/`U8`, `I8`, `I16`, `U16`, `I32`, `U32`, `Int`/`I64`, `ISize`, `U64`, `USize`) in PR 10** and `I128`/`U128` either included alongside or explicitly noted as a 50-LOC extension). |

- **Closed-interval normalization:**
  - PR 7 already stores `TPat::IntRange { lo, hi }` as closed `[lo, hi]` (converting `a..b` to `[a, b - 1]`).
  - `a..=b` maps **directly** to closed `[a, b]` with zero arithmetic adjustment — cleanly handling `hi = I64_MAX`, `hi = 255u8`, `hi = U64_MAX` with zero overflow.
  - **Empty/inverted rule:**
    - `a..=b` with `a > b` is **rejected** at elaboration time (`"empty or inverted inclusive range pattern a..=b"`), matching PR 7's rejection of `a..b` with `a >= b`.
    - `a..=a` is **accepted** and normalizes directly to `[a, a]` (equivalent to literal `a`).
  - **Out-of-domain endpoints:** Any endpoint outside `[domainMin, domainMax]` for the scrutinee's `IntKind` is rejected with an exact span and domain message (e.g., `256` against `Byte`: `"pattern literal 256 is out of range for Byte (0..=255)"`).
- **Maranget partitioning & witness synthesis:**
  - Generalize PR 7's `buildIntPartitions(starts0)` to `buildDomainPartitions(domainMin, domainMax, starts0)` (for signed `<=64-bit` via `Int` and unsigned 64-bit via `U64`).
  - Notice `Byte` (`[0, 255]`): if arms cover `0..=9`, `10..=254`, the complement partition is `[255, 255]`, synthesizing concrete witness `255u8` (or `255`). If arms cover `0..=127` and `128..=255`, zero uncovered partitions remain -> **exhaustive without `_`**!
- **Lowering (`emitScalarRangeTest`):**
  - Emit `AstValue::VTypedInt { n, kind }` (for non-`Int` kinds) or `AstValue::VInt { n }` (for `Int`).
  - For `lo == hi`: `Rel 0` (`x = lo`).
  - For `lo < hi`:
    - If `lo == domainMin && hi == domainMax`: constant `true` (unconditional edge — zero runtime checks!).
    - If `lo == domainMin`: single comparison `Rel 4` (`x <= hi`) — never evaluates `hi + 1`!
    - If `hi == domainMax`: single comparison `Rel 5` (`x >= lo`).
    - Otherwise: `And(Rel 4(lo, x), Rel 4(x, hi))` (`lo <= x && x <= hi`).
  - **Validator proof facts:** `scalarblocks.tersus:254–294` encodes every `Rel` comparison directly into `ValidatorRelation`, and `assumeDestIntRange` / parameter domain axioms already assert `domainMin <= x < domainMax + 1` for every `Byte`/`TWord` local. On the true branch, the validator learns `lo <= x && x <= hi` (and on `lo == hi`, `x = lo`); on the false branch, it learns the negated branch condition for single-comparison cases. **Zero validator TCB changes.**
- **`consteval.tersus`:**
  - Already handles `VTypedInt` (`CVByte` for `U8`, `CVInt` for others) and `Rel 0..5` on `CVInt` and `CVByte` (`consteval.tersus:188–196, 295–315`). Extend `ceEvalRel` to handle unsigned `U64`/`USize` comparisons (or carry `IntKind` on `ConstVal::CVWord`) so `const fn` matching on `Byte` and fixed-width integers works end-to-end.

---

### Feature 1B — `Str<'a>` & `String` Literal Patterns (PR 11)

#### 2.2.1 Syntax & AST
- Inside `parseAtomPattern`, when `atKind(sourceText, &st, lex::TokenKind::StringLit)`:
  - Reuse the existing string-literal unescaper (`syntax.tersus` already decodes escapes into byte lists / `String` text).
  - Emit `AstNode::PatStr { v: Int, line: Int, col: Int }` (kind `55`, tag `312`), where `v` is an `AstNode::Name` (kind `1`) holding the decoded UTF-8 text (or raw literal bytes as `VList` of byte ints — **crucial detail:** check how `AstExpression::StringLit { v }` stores its payload! In `ast.tersus:34` and `consteval.tersus:451`, `StringLit { v }` references an `AstValue::VList` or `AstName`; let's match `AstExpression::StringLit`'s exact child kind (`Name` kind `1`, or `Value` kind `4` — note `lowerout.tersus:377` shows `StringLit { v }` has child kind `4` (`Value::VList` of byte `VInt`s) so arbitrary bytes including `\0` and quotes round-trip losslessly through the text AST codec!).
  - Using `v: Int` referencing `AstValue::VList` (kind `4`, identical to `AstExpression::StringLit`) guarantees **lossless round-trip of `\0`, `\n`, `\"`, and arbitrary UTF-8** in `ast.tersus` / `reader.tersus`!
  - Reject string ranges (`"a".."z"`, `"a"..="z"`) explicitly at parse time (`"range patterns are only supported for integer types, not strings"`).

#### 2.2.2 Scrutinee Resolution & Deref
- Supported scrutinee types (after peeling `&`/`&mut` and iterating `Deref::deref` via `resolveSlotType` with `wantKind = 5` for strings):
  1. `Str<'a>` (`@lang("string_literal")` struct with `Slice<'a, Byte>` field — e.g., `Str<'a>`, `&Str<'a>`, `&mut Str<'a>`, `Box<Str<'a>>`, `Rc<Str<'a>>`).
  2. `String` (`std::string::String` / `struct String { pub bytes: List<Byte> }` — e.g., `String`, `&String`, `&mut String`, `Box<String>`, `Rc<String>`).
- Note: Because `String` does **not** implement `Deref`, `resolveSlotType` recognizes both `Str<'a>` and `String` directly. Matching an owned `String` (e.g., `match s { "ok" => 1, _ => 0 }`) does **not** consume `s` (uses `$match` peek, so `s` remains usable afterwards).
- Any other type (e.g. `List<Byte>`, `Int`) matched against `"foo"` fails with `"cannot match string pattern against <T>"`.

#### 2.2.3 Primitive Byte-Slice Equality Lowering (Bypassing User `Eq`)
String literal patterns never invoke trait `Eq::eq`. Instead, lowering builds a two-tier length-grouped Decision DAG:

1. Extract byte length once per slot into a canonical `$match` local `$len` (`s.bytes.len` for `Str<'a>`, `size(&s.bytes)` for `String`; both `O(1)`, zero allocation, and directly visible to the validator).
2. Emit an outer `DecisionSwitch` grouping literals by byte length `L` (reusing PR 7's exact integer equality test):

| Literal Length `L` | Lowered Match Test | Validator Facts & Budget |
|---|---|---|
| `L = 0` (`""`) | `$len = 0` only (zero byte loads) | Proves `s.bytes.len = 0` / `size(s.bytes) = 0`; 1 `DecisionCase` |
| `1 <= L <= 8` | Inline byte conjunction (`sliceGetByte(&s.bytes, i) = B_i` for `Str`, `get(&s.bytes, i) = B_i` for `String`) | Dominating `$len = L` discharges every `i < len` precondition automatically; proves `$len = L` and every byte `B_i`; LLVM folds constant byte checks into word loads |
| `L > 8` | Direct non-trait call to `std::string::Str::same(s, StaticBytes(lit))` or `std::string::String::eqStr(&s, StaticBytes(lit))` over `.rodata` `{ ptr, i64 }` | Proves `$len = L`; zero heap allocation; costs 1 `DecisionCase` in `patternEmissionBudget` (512) regardless of length |
| `--no-prelude` / custom `@lang("string_literal")` | Inline byte conjunction up to 64 bytes; targeted diagnostic above 64 bytes | Avoids hidden dependency on `std::string` |

For `const fn` support, `lib/elaborate/consteval.tersus` already evaluates `StringLit` as `ConstVal::CVStr { v: String }` and supports `ceEq` on `CVStr` (`consteval.tersus:154, 451`). Extending `consteval.tersus` to evaluate `.bytes`/`.len`/`AstPrim::Size`, `sliceGetByte`/`AstPrim::Get`, and `Str::same`/`String::eqStr` on `CVStr` makes `const fn` string matching work through the existing `ceEvalDecisionPlan` loop.

#### 2.2.4 Maranget Coverage, Redundancy & Witness Synthesis for `Str`/`String`
- **Infinite domain:** `Byte*` is countably infinite. A `Str`/`String` column is **never complete** without a wildcard/binder row.
- **Matrix specialization:**
  - Collect the distinct string literals `{s_1, ..., s_m}` appearing in column `col` (after lazy `|` expansion).
  - For usefulness `isUseful(P, q)`:
    - If `q[col]` is `TPat::StrLit { bytes }`: specialize `P` to rows matching `bytes` (either same `StrLit` or `Wild`/`Bind`).
    - If `q[col]` is `Wild`/`Bind`: check the **default matrix** `D(P)` first (since the domain is infinite, there is ALWAYS an uncovered string outside `{s_1, ..., s_m}`!) AND check every `s_i` specialization if `D(P)` is already covered (which can still have an uncovered inner column in a tuple like `("a", true)` vs `(_, false)`!).
  - **Witness synthesis (`pickStrWitness(seen: &HashSet<String>) -> String`):**
    - Try `""`, then single lowercase ASCII `"a"`..`"z"`, then 2-char `"aa"`, `"ab"`, ... (bijective base-26 over `a..z`), returning the first string not in `seen`, formatted with quotes (e.g., `""`, `"a"`).
    - Guaranteed to terminate in `<= |seen| + 1` iterations (typically 1–2 steps) and always produces a readable, valid Tersus string literal.
- **Interaction with `|` and guards:**
  - `"GET" | "HEAD" => ...` specializes lazily per literal; `"a" | "a"` flags the second alternative as redundant.
  - `"admin" if isAuth => ...` contributes zero coverage (PR 9 rule), so a subsequent `"admin" => ...` is reachable and non-redundant.

---

### Feature 2 — `@` Bindings (`name @ Pat`) (PR 12)

#### 2.3.1 Lexer, Grammar & Precedence
- **Lexer:** `TokenKind::At` (`42`) **already exists** (`lexer.tersus:69, 633`). Zero lexer changes.
- **Grammar (`lib/parser/syntax/syntax.tersus`):**
  - Parsed inside `parseAtomPattern`, **tighter than `|`**:
    ```
    pattern      := atom_pat ( '|' atom_pat )*
    atom_pat     := IDENT '@' atom_pat           // PatAt
                  | '_' | 'true' | 'false' | int_or_range | str_lit
                  | '(' ... ')' | '[' ... ']' | ctor_pat | IDENT
    ```
  - **Precedence examples:**
    - `x @ (A | B)` -> `PatAt(x, PatOr(A, B))`: `x` binds the matched `A` or `B`.
    - `x @ A | B` -> `PatOr(PatAt(x, A), B)`: rejected by PR 8's or-pattern binder consistency check with a targeted hint (`"binding 'x' is missing in alternative 2; wrap the alternatives as x @ (A | B)"`).
    - `x @ 1..=10` -> `PatAt(x, PatIntRangeIncl(1, 10))`.
    - `x @ y @ Pat` -> right-associative `PatAt(x, PatAt(y, Pat))`; duplicate name (`x @ x @ Pat`) rejected by `seenBinders`.
  - **Diagnostic guards:**
    - `_ @ Pat`: rejected at parse time (`"'_' does not bind a name; write the pattern directly without '_ @'"`).
    - `Some @ _` where `Some` is an enum variant of the scrutinee: rejected by existing `checkBareVariantOnBind` (`bareVariantError`).
- **AST node:**
  - `AstNode::PatAt { name: Int, pattern: Int, line: Int, col: Int }` (kind `55`, tag `313`), where `name` is `AstNode::Name` (kind `1`) and `pattern` is pattern (kind `55`). +0 B on `AstNode`.
  - Also update `syntax.tersus::flatBindsName` (for `for`/pack assignment-scope tracking) to check both `pa.name` and `flatBindsName(st, pa.pattern, var)`!

#### 2.3.2 Ownership & Borrowing Semantics (Verified Against `MirMoves` & `MirOwnership`)
This is the core soundness boundary of `@` bindings. Consider `w @ Pat` at slot `S` of resolved type `T_S`:

Let `innerBinders(Pat)` be the set of all `Bind` and `At` bindings strictly inside `Pat` (wildcards `_`, literals, ranges, and constructors without inner binders contribute nothing).

| Slot `S` Mode | `innerBinders(Pat)` | Allowed? | Exact Semantics & Lowering |
|---|---|---|---|
| **Any** (owned, `&T`, `&mut T`, `Drop`, `linear`) | **Empty** (e.g. `w @ Wrap { g: _ }`, `w @ 1..=10`, `w @ E::A { x: 1 }`) | **Yes** | Inner pattern runs non-consuming `$match` tests only. `w` binds `S` with the exact normal mode of `S` (owned move/peek, `&T`, or `&mut T`). Zero conflict. |
| **`Copy` value** (e.g. `(Int, Int)`, `Option<Int>`, `Str<'a>`, `Byte`) | **Any** (all inner fields of a `Copy` type are `Copy`) | **Yes** | Both `w` and inner binders bind independent `Copy` values. |
| **Shared ref `&T`** (or deref'd through `Box`/`Rc`/`Arc` to shared view) | **Any** (including non-`Copy` / `Drop` inner fields!) | **Yes** | `w` binds `&T` (or shared view) and inner binders bind read-only `Peek` views through the same shared reference. Neither can move or mutate; `MirMoves` tracks all loans back to the root `&T`. |
| **Owned non-`Copy` / `Drop` / `linear`** (e.g. `Wrap { id: Int, g: Guard }`) | **All `Copy` (and non-ref-borrowing from `S`)** (e.g. `w @ Wrap { id, g: _ }`) | **Yes** | **Critical ordering rule:** emit all inner `Copy` field bindings (`let id = $match.id;`) **BEFORE** binding `w` (`let w = $match;`). Because `id` is `Copy` with no loan on `$match`, moving `w` afterwards causes zero double-move and zero disturbed views. |
| **Owned non-`Copy` / `Drop` / `linear`** | **Contains any non-`Copy` binder** (e.g. `w @ Wrap { g }`) | **NO — Compile Error (Fail-Closed)** | Moving both `w` and `g` is a double-move; keeping `g` as a view of `w` breaks if `w` is moved/dropped. Reject at elaboration with exact span: `"cannot bind both '<w>' and non-Copy inner binding '<g>' from an owned value; match '&...' for shared views or replace '<g>' with '_'"`. |
| **Mutable ref `&mut T`** | **All `Copy` (and non-ref-borrowing from `S`)** (e.g. `w @ Wrap { id, .. }`) | **Yes** | **Critical ordering rule:** emit inner `Copy` reads (`let id = (*$match).id;`) **BEFORE** reborrowing/moving `$match` into `w: &mut T`. `id` holds no loan, so `w` retains exclusive mutable access. |
| **Mutable ref `&mut T`** | **Contains any non-`Copy` binder** (e.g. `w @ Wrap { g }`) | **NO — Compile Error (Fail-Closed)** | `w: &mut Wrap` and inner view/borrow `g` would **alias the same mutable place**. Reject at elaboration with exact span: `"cannot bind '&mut' value '<w>' alongside non-Copy inner binding '<g>' (mutable borrow aliasing); match '&...' or wildcard '<g>'"`. |

**Why this unified rule is airtight:**
1. Zero hidden clones (`AGENTS.md` No Implicit Clones Invariant preserved 100%).
2. Zero double-moves and zero `&mut` aliasing — verified statically at elaboration before MIR lowering, AND double-checked independently by `MirMoves` and `MirOwnership`!
3. Zero special-case changes required in `MirMoves`, `MirOwnership`, or the validator!

#### 2.3.3 Coverage, Decision DAG, Or-Patterns, Guards, Control Forms & Proof Facts
- **Typed representation:** `TPat::At { name: String, nameNode: Int, ty: Int, isGhost: Bool, inner: Int, line: Int, col: Int }`.
- **Maranget coverage & usefulness:** `At { inner, .. }` is **transparent** to coverage — it matches the exact same values as `inner`!
  - `inspectCol`, `isStructuredPat`, `isOrPat`, `rowMatches*`, `expandRow*`, `specializeMatrix*`, `findWitness` simply unwrap `TPat::At` to its `inner` pattern!
  - Therefore `match x { n @ 0..=127 => ..., n @ 128..=255 => ... }` on `Byte` is exhaustive, and `match x { a @ true => 1, b @ true => 2, _ => 0 }` correctly detects arm 2 as redundant!
- **Decision DAG binding (`compileDagMatrix`):**
  - When a column holds `TPat::At { name, inner, .. }` at slot `slot` (BEFORE deref-peeling if `slot` is `&T`/`&mut T`, so `w @ Wrap { .. }` on `&Wrap` binds `w: &Wrap` while `inner` derefs through `w`! — **check carefully:** record `ArmBinder { name, slot: preMatSlot }` on the `DagRow` right before unwrapping `At` to `inner`, so `w` gets the exact pre-deref slot type `rawSlotTy`!).
  - **Binding commit ordering in `emitArmBindings`:** Record outer `At` binders in **post-order** (append `At` binder AFTER recursing into `inner` binders, or sort inner-before-outer by `pathKey` depth descending). That guarantees `let id = $match.id;` is ALWAYS emitted before `let w = $match;`!
- **Interaction with `|`:**
  - `x @ E::A { v } | x @ E::B { v }`: Both alternatives bind `{x: E, v: Int}`; `PatBinderSig` verifies matching type/borrow/ghostness and `commitOrArmLeaf` commits both into shared `$local`s.
  - `x @ (E::A { v } | E::B { v })`: Outer `At` is recorded on the `DagRow` before `expandDagRowsOrCol` splits the inner `Or`, so both expanded rows carry `x` and commit it once at the winning leaf!
- Interaction with `let`, `let ... else`, `while let`, and guards (`if`):
  - `let p @ (a, b) = pair;`, `let o @ Option::Some { value } = opt else { return 0; };`, `while let o @ Option::Some { value } = next() { ... };` work through the shared pattern pipeline.
  - In `x @ Pat if guard(x)`, PR 9's `emitGuardViewBindings` binds `x` as a read-only `$match` guard-view local alongside inner binders, checks read-only guard rules (rejecting moves, writes, and `&mut` borrows of `x`), closes guard views on both edges, and commits `x` only when the guard evaluates to `true`.
  - If `slotGhost || isGhostTy(resolvedTy)`, `x` is marked ghost; matching a runtime `inner` test on ghost data stays rejected by PR 3's per-slot ghost check.
  - On `x @ E::A { v }`, `x` is bound directly to the canonical `$match` slot `S` after `isvariant(S, E::A)` and `v` is projected from `S`. In the validator's congruence closure, `x === S`, so both `x is E::A` and `(x as E::A).v === v` hold automatically inside the arm body with zero validator TCB changes.

---

### Feature 3 — Sequence Patterns (`Array<T, N>`, `Slice<'a, T>`, `List<T, a>`) (PR 13)

#### 2.4.1 Syntax & AST
- **Parser (`lib/parser/syntax/syntax.tersus`):**
  - Inside `parseAtomPattern`, when `atKind(sourceText, &st, lex::TokenKind::LBracket)`:
    - Parse zero or more comma-separated items until `]` (optional trailing comma):
      - `..` -> anonymous rest (`hasRest = true`, `rest = AstOptName::NoName`)
      - `..ident` -> named rest (`hasRest = true`, `rest = AstOptName::SomeName { n }`); reject `.._` with hint `"write '..' instead of '.._'"`
      - Any other token -> recursive `parsePattern` (allows `|`, `@`, nested `[...]`, ranges, constructors inside elements!)
    - **At most ONE rest per sequence pattern:** a second `..` or `..name` in the same `[...]` fails at parse time (`"a sequence pattern can contain at most one '..' rest pattern"`).
    - **Canonical Tersus rest syntax (`..` / `..rest`):** Matches Tersus's existing prefix-`..` spread convention (`..base` in struct updates, `(e, ..t)` in pack tuples, `..T` in pack params). If a user writes `rest @ ..` inside `[...]`, emit a targeted parse error (`"write '..rest' instead of 'rest @ ..' in sequence patterns"`).
    - Items before the rest populate `prefix`; items after the rest populate `suffix`.
- **AST node:**
  - `AstNode::PatSeq { prefix: Int, rest: Int, suffix: Int, hasRest: Bool, line: Int, col: Int }` (kind `55`, tag `314`):
    - `prefix`: `PatItem` list (kind `59`)
    - `rest`: `AstOptName` (kind `19`)
    - `suffix`: `PatItem` list (kind `59`)
    - `hasRest: Bool`, `line: Int`, `col: Int`
  - Total fields: 5 `Int` + 1 `Bool` = 48 B -> **+0 B on `AstNode`**.
  - Update `flatBindsName` to inspect `prefix`, `rest`, and `suffix`.

#### 2.4.2 Supported Scrutinee Types, Element Types & Subslice Ownership
After peeling `&`/`&mut` and `Deref` (e.g. `Box<List<T>>`, `Box<Array<T, N>>`, `Rc<List<T>>`):

| Scrutinee Type | Length Kind | Element Binder `a` (`T: Copy`) | Element Binder `a` (`T` non-`Copy`) | Named `..rest` Type & Provenance | Anonymous `..` |
|---|---|---|---|---|---|
| **`Slice<'a, T>`** (and `&Slice`, `&mut Slice`) | Dynamic (`s.len`) | `T` (copied via `Addr::getAt`) | `&'a T` (via `sliceGetRef`, `from s` — **zero clone**, works on non-`Clone` & `Drop`!) | `Slice<'a, T>` (`from s`, via `sliceSub(s, k_pre, s.len - k_suf)`) | Supported |
| **`List<T, a>`** / **`&List<T, a>`** / **`&mut List<T, a>`** | Dynamic (`size(&l)`) | `T` (copied via `get(&l, i)`) | `&T` (via `listGetRef(&l, i)`, `from l` — **zero clone**, works on non-`Clone` & `Drop`!) | `Slice<T>` (`from l`, via `sliceSub(listAsSlice(&l), k_pre, len - k_suf)`) | Supported |
| **`Array<T, N>`** / **`&Array<T, N>`** / **`&mut Array<T, N>`** (`N` constant `Size::SConst`) | **Static `N`** | `T` (copied via `get(&a, i)`) | `&T` (via `&get(&a, i)`, `from a` — **zero clone**, no unsafe partial moves!) | **Rejected in V1** (`"named '..rest' is not supported on inline Array<T, N> (no backing Block<T> for Slice<T>); use '..' to ignore elements or match a Slice/List"`) — avoids implicit cloning or inventing a new array-slice type | Supported (`k_pre + k_suf <= N`) |
| **`Array<T, n>`** (`n` generic `Size::SParam`) | Dynamic (`size(&a)`) | `T` | `&T` | Rejected (same as constant `Array`) | Supported |
| **`SliceMut<T, r>`** | Dynamic (`(*m).len`) | Deferred (or read-only via `sliceSub(listAsSlice(&*(*m).xs), ...)`): recommend **explicit diagnostic** directing to `m.asSlice()` so mutable slice exclusivity is unambiguous | — | — | — |

**Key ownership & provenance decisions (verified against `MirOwnership` & `refs.tersus`):**
1. **Why `&T` for non-`Copy` elements (and `T` for `Copy` elements):**
   - For `Copy` types (`Int`, `Byte`, `Bool`, `Str<'a>`, `(Int, Int)`): binding `a: T` directly makes `[0x89, tag, ..rest] => tag + 1` completely frictionless.
   - For non-`Copy` types (`String`, `List<T>`, `Box<T>`, custom `Drop` structs): binding `a: &T` via `sliceGetRef` / `listGetRef` / `&get(&arr, i)`:
     - Up-holds the **No Implicit Clones Invariant** (works even when `T` does NOT implement `Clone`!).
     - Preserves **`from` lifetime provenance** directly through `refs.tersus`, so `fn head<'a, T>(s: Slice<'a, T>) -> Option<&'a T> from s { return match s { [x, ..] => Option::Some { value: x }, [] => Option::None }; }` type-checks and proves `from s`!
     - Never partially moves out of `List<T>` (preserving `List`'s `forall j in 0..len: filled(blk, j) = true` invariant) or `Array<T, N>` (avoiding double-drop because `drops.tersus:356` has no per-index drop flags).
     - Note on **nested patterns inside non-`Copy` elements** (e.g., `[Option::Some { value: v }, ..]` on `Slice<'a, Option<String>>`): `a` has slot type `&'a Option<String>`, which `resolveSlotType` / `variantView` already peels seamlessly so `Option::Some { value: v }` matches right through `&'a Option<String>`!
2. **Why `Addr::getRefAt` + `sliceGetRef` is required (and why it has zero TCB risk):**
   `lib/std/core/storage.tersus:504–520` currently has `sliceGet` (which clones) and `sliceGetByte` (Byte-only), while `Addr::getRef` requires `base(b) = p`. Adding `AstPrim::AddrGetRefAt` / `MirIntrinsic::AddrGetRefAt` closes this cleanly in four small touchpoints:
   - In `builtintable.tersus`, give `Addr::getRefAt` the exact preconditions of `cAddrGetAt` (`addrBase(p) = base(b)`, `addrIdx(p) >= 0`, `i >= 0`, `addrIdx(p) + i < cap(b)`, `filled(b, addrIdx(p) + i) = true`, `frac(b) > 0`) and postcondition `affirm *return === at(b, addrIdx(p) + i);`.
   - In `lib/mir/emit/operations.tersus:257`, add `|| op is MirIntrinsic::AddrGetRefAt` to the existing 1-line `AddrGetRef` branch (`slotAddress(...)`).
   - In `lib/mir/encode/models.tersus` and `calls.tersus`, register `@model(sliceGetRef)` alongside `seqGetRef` and `sliceGet` (~15 lines, zero changes to `lib/validation/`).
   - In `lib/std/core/storage.tersus`, add the verified stdlib wrapper:
     ```tersus
     @model(sliceGetRef)
     fn sliceGetRef<'a, T>(s: &Slice<'a, T>, i: Int) -> &'a T from s [{
         affirm i >= 0; affirm i < s.len;
     }] [{
         affirm *return === at(*s.blk, addrIdx(s.addr) + i);
     }] {
         return Addr::getRefAt(s.addr, i, *s.blk);
     };
     ```
3. **Owned `List<T>` temporaries:** When matching an owned temporary `match makeList() { [a, ..rest] => ... }`, `$match` holds the owned `List<T>` for the duration of the arm body (same as owned struct/enum matching in PR 2/3), `a` and `rest` borrow from `$match` (escape-checked by `refs.tersus` so neither can escape the function!), and `$match` drops cleanly at arm exit (or before `else` on `let ... else` mismatch, or at attempt end on `while let`).

#### 2.4.3 Maranget Coverage, Redundancy & Witness Synthesis for Sequences
We have two clean, mathematically complete specializations:

**Case A — Constant-length `Array<T, N>` (`Size::SConst { n: N }`):**
- Compile-time validation during `elaboratePat`:
  - Exact pattern `[p_0, ..., p_{k-1}]` (`!hasRest`): require `k = N`, else error `"array pattern has k elements, expected N"`.
  - Rest pattern `[p_0, ..., p_{a-1}, .., q_0, ..., q_{b-1}]` (`hasRest`): require `a + b <= N`, else error `"array pattern requires at least (a+b) elements, but Array<T, N> has length N"`.
- Normalize EVERY `Array<T, N>` pattern directly to an `N`-element fixed vector:
  `[p_0, ..., p_{a-1}, Wild, ..., Wild (N - a - b times), q_0, ..., q_{b-1}]`!
- Specialize identically to an `N`-arity tuple (`Tuple` column)!
- **Result:**
  - `let [a, b, c] = arr;` on `Array<Int, 3>` is **irrefutable**.
  - `match arr { [0, _, _] => ..., [_, 0, _] => ..., [_, _, _] => ... }` is **exhaustive without `_`**.
  - Missing witness formats as `[0, _, _]` (exact `N`-element array pattern).

**Case B — Variable-length `Slice<'a, T>` / `List<T, a>` / generic `Array<T, n>`:**
- Every sequence pattern `p` in column `col` has shape `(prefix: [p_0..p_{a-1}], hasRest: Bool, suffix: [q_0..q_{b-1}])`:
  - If `!hasRest`: matches **exact length `L = a`** (with `b = 0`).
  - If `hasRest`: matches **all lengths `L >= a + b`** (with `prefix` at `0..a`, `suffix` at `(L-b)..L`).
- **Length partitioning (exact, finite, zero false positives or false negatives!):**
  - Let `K_max` = maximum over all patterns in column `col` (including the candidate row `q`) of:
    - `a` for exact patterns, and
    - `a + b` for rest patterns.
  - Partition the infinite length domain `Z>=0` into `K_max + 2` disjoint, exhaustive length classes:
    1. **Exact lengths `L = 0, 1, ..., K_max`:**
       - For each exact length `L`, a pattern `p` matches length `L` iff:
         - `!p.hasRest && a == L`, OR
         - `p.hasRest && a + b <= L`, OR
         - `p` is `Wild`/`Bind`.
       - When `p` matches exact length `L`, expand column `col` into `L` element columns:
         `[p_0, ..., p_{a-1}, Wild (L - a - b times), q_0, ..., q_{b-1}]`!
       - (Optimization: only instantiate exact lengths `L` that are *distinguished* — i.e., `L` appears as an exact length or `L < K_max` where some pattern's `minLen` changes, grouping identical-behavior lengths! In practice `K_max` is tiny, e.g. `0..=4`, and budget-gated by `patternCoverageBudget = 8192`.)
    2. **Open tail `L >= K_max + 1`:**
       - Only `Wild`/`Bind` and `hasRest` patterns (all of which satisfy `a + b <= K_max < K_max + 1`) match the open tail!
       - Let `P_max = max(len(p.prefix))` and `S_max = max(len(p.suffix))` across all `hasRest` patterns in column `col`.
       - Notice that for every `L >= K_max + 1 >= P_max + S_max + 1`, the first `P_max` positions (`0..P_max`) and the last `S_max` positions (`(L-S_max)..L`) are **strictly disjoint** and have at least 1 gap element in between!
       - Therefore, specialize the open tail into `P_max + S_max` element columns:
         `[p_0..p_{a-1}, Wild (P_max - a), Wild (S_max - b), q_0..q_{b-1}]`!
       - **Theorem (Soundness & Completeness):** Because no pattern inspects any element in `[P_max, L - S_max)`, a vector of length `L >= K_max + 1` is uncovered iff the `(P_max + S_max)`-column specialized matrix has a missing witness `(w_0..w_{P_max-1}, u_0..u_{S_max-1})`, which lifts directly to the concrete witness `[w_0, ..., w_{P_max-1}, .., u_0, ..., u_{S_max-1}]` (or if `K_max + 1` suffices, `[w_0, ..., _, u_0, ...]`)!
- **Worked example proving completeness:**
  - `match s { [] => 0, [x] => 1, [_, _, ..] => 2 }`:
    - `K_max = 2`, `P_max = 2`, `S_max = 0`.
    - `L = 0`: covered by `[]`.
    - `L = 1`: covered by `[x]`.
    - `L = 2`: covered by `[_, _, ..]` (expanded to `[_, _]`).
    - `L >= 3`: covered by `[_, _, ..]` (expanded to `[_, _]` in `(P_max=2, S_max=0)`).
    - **Exhaustive without `_`!**
  - `match s { [] => 0, [x] => 1, [_, _, _, ..] => 3 }`:
    - `L = 0`: covered; `L = 1`: covered; **`L = 2`: UNCOVERED -> synthesizes exact witness `[_, _]`!**
  - `match s { [0, ..] => 1, [_, .., 0] => 2, [] => 3 }`:
    - `L = 1`: `[0]` covered by arm 1, `[1]` uncovered -> synthesizes `[1]` (or `[non-zero]`).
    - `L >= 2`: open tail (`P_max=1, S_max=1`) misses `[1, .., 1]`!

#### 2.4.4 Decision-DAG Lowering & Validator Bounds Elimination (Zero TCB Changes)
Generalize `SlotStep` (`patterns.tersus:937`, currently `isTuple`, `tupleIdx`, `ctor`, `field`, `ty`) with `stepKind: Int`: `0` = Ctor field (`ctor`, `field`), `1` = Tuple index (`tupleIdx`), `2` = Sequence front element at constant index `i`, `3` = Sequence back element at `len - k`, and `4` = Sequence subslice `[lo .. len - hi]`.

Sequence-column DAG compilation splits into two paths:
1. For constant `Array<T, N>`, emit zero runtime length checks and project elements `0..N-1` lazily (only slots tested or bound) via `get(&a, i)` (`Copy`) or `&get(&a, i)` (non-`Copy`). Because `0 <= i < N = size(a)`, the validator discharges every bounds check automatically.
2. For variable-length `Slice<'a, T>` / `List<T, a>`, materialize a canonical `$len` local once (`s.len` for `Slice`, `size(&l)` for `List`), then emit a `DecisionSwitch` over exact lengths (`$len = k`), minimum lengths (`$len >= k_min`), and a fallback edge. Inside each branch, front index `i` projects `sliceGet`/`sliceGetRef`/`get`/`listGetRef` at constant `i`, back index `k` projects at `$len - k`, and named `..rest` binds `sliceSub(s, k_pre, $len - k_suf)` (or `sliceSub(listAsSlice(&l), k_pre, $len - k_suf)`).

Inside the arm body, the validator automatically derives strong bounds-eliminating facts with zero TCB changes: `[]` proves `s.len = 0` (`size(l) = 0`); `[a, b]` proves `s.len = 2` and exact element equalities for indices `0` and `1`; and `[first, ..rest, last]` proves `s.len >= 2`, `rest.len = s.len - 2`, and `forall j in 0..rest.len: sliceGet(rest, j) === sliceGet(s, 1 + j)` via `models.tersus:1455`. Every `sliceGetRef`, `listGetRef`, `get`, and `sliceSub` precondition is discharged by the dominating `$len` switch edge.

For `const fn`, `consteval.tersus:274–283` already evaluates `AstPrim::Get` and `AstPrim::Size` on `CVArray`, so `Array<T, N>` sequence patterns work in `const fn` out of the box.

---

## 3. Cross-Cutting Invariants & Risk Register

### 3.1 Pass Audit Checklist (Required For Every New `AstNode::Pat*`)
Every new parsed-stage `AstNode::Pat*` variant (kind `55`) MUST be wired into all 9 frontend/data touchpoints (same checklist established by PRs 2–9):
1. `lib/data/ast/ast.tersus`: `enum AstNode`, `rawPatternNode`, `printNode`, `pushNode`
2. `lib/data/reader/reader.tersus`: `nodeKind` (kind `55`), `recordTagCode`, `scalarPatternNodeAt` (or `nextWavePatternNodeAt`), `nodeRefs`
3. `lib/data/arena/arena.tersus`: `nodeChildren`, `remapNode`
4. `lib/elaborate/records.tersus`: `patternLineCol`
5. `lib/parser/syntax/syntax.tersus`: `parseAtomPattern`, `flatBindsName` (for `for`/pack assignment scope check)
6. `lib/elaborate/patterns.tersus`: `elaboratePat`, `patKey`, `patHasOr`, `patPosOf`, `collectPatBinders`, `replacePatNode`, `firstLeafBind`, `inspectCol`, `isUsefulCol`, `findWitnessCol`, `compileDagMatrix`, `emitArmBindings`
7. `lib/elaborate/rewrite.tersus` & `check.tersus` & `lowerout.tersus`: verify `hasRawPattern` rejects any leaked raw pattern node before MIR emission; verify closure free-var / async / ghost / package rewrite visitors traverse `PatAt` and `PatSeq` (in particular, `PatAt` and `PatSeq`'s `..rest` introduce bound names that shadow outer variables in closure-capture and package-rename scans!).
8. `tests/integration/flat_pattern_codec.tersus`: round-trip & malformed-record rejection tests for every new AST tag (`309`–`314`).
9. Docs: `AST_DATA.md`, `LANGUAGE.md`, `examples/README.md`, and new checked examples.

### 3.2 AST Record Tag Allocation & ABI Budget Check

| Tag | AST Record | Enum | Kind | Fields | ABI Delta | PR |
|---|---|---|---|---|---|---|
| *(308)* | *(GuardedExprArm — post-PR-9 high-water mark)* | `AstNode` | 57 | 4 `Int` | — | PR 9 |
| **309** | `PatIntRangeIncl` | `AstNode` | 55 | `lo: Int, hi: Int, line: Int, col: Int` | **+0 B** | PR 10 |
| **310** | `PatTypedInt` | `AstNode` | 55 | `n: Int, kind: Int, line: Int, col: Int` | **+0 B** | PR 10 |
| **311** | `PatTypedIntRange` | `AstNode` | 55 | `lo: Int, hi: Int, kind: Int, inclusive: Bool, line: Int, col: Int` | **+0 B** | PR 10 |
| **312** | `PatStr` | `AstNode` | 55 | `v: Int, line: Int, col: Int` (`v`: kind `4` `VList` of bytes) | **+0 B** | PR 11 |
| **313** | `PatAt` | `AstNode` | 55 | `name: Int, pattern: Int, line: Int, col: Int` | **+0 B** | PR 12 |
| **314** | `PatSeq` | `AstNode` | 55 | `prefix: Int, rest: Int, suffix: Int, hasRest: Bool, line: Int, col: Int` | **+0 B** | PR 13 |

| Metric | Impact Across PRs 10–13 |
|---|---|
| `AstStatement` / `AstExpression` | +0 variants, **+0 B** |
| `AstNode` | +6 parsed-only variants, max payload 48 B << `AstInterface` (232 B) -> **+0 B** |
| `St` | +0 fields -> **8,088 B (+0 B)** |
| Validator TCB (`lib/validation/`) | **0 lines changed across all 4 PRs** |
| Perf budgets (`bootstrap/perf_budgets.json`) | Frontend IR baseline 58.3 MB (cap 67.1 MB, +15% headroom); each PR adds ~400–900 LOC to `patterns.tersus`. Run `perf_guard.py lint`, `check-alloc`, and matched-hardware `ab` per PR. |
| Large-struct mutation hygiene (`AGENTS.md`) | Mutate `St`/`LowSt`/`DagBuild` fields in place; never use `..st` struct-update syntax. |

### 3.3 Key Risks & Mitigations

| Risk | Severity | Concrete Mitigation |
|---|---|---|
| **Double-move or `&mut` aliasing in `w @ Wrap { g }`** | High | Enforce the unified fail-closed rule in `elaboratePat` (§2.3.2): owned non-`Copy` and `&mut T` slots reject non-`Copy` inner binders at elaboration time; emit `Copy` inner projections strictly before moving/reborrowing `w`. Add negative tests for owned `Drop`, owned `linear`, and `&mut T` aliasing, plus native drop-count `run-eq` tests. |
| **Implicit clone on `Slice<'a, T>` / `List<T>` element binders** | High | Never call `sliceGet` (which clones!) for non-`Copy` `T`. Use `sliceGetRef` (backed by new `Addr::getRefAt`) and `listGetRef` to bind `&T` with exact `from` provenance. Test with a deliberately non-`Clone` `Drop` struct in `Slice` and `List`. |
| **Partial-move double-drop on owned `Array<T, N>`** | High | Bind non-`Copy` elements of owned `Array<T, N>` as `&T` (never `TakeField`), leaving whole-array drop intact. Add native drop-count test verifying exact `N` drops. |
| **Variable-length sequence coverage explosion** | Medium | Gate `isUseful`/`findWitness` under `patternCoverageBudget` (8,192 steps) and DAG emission under `patternEmissionBudget` (512 steps); coalesce identical-behavior lengths in `DecisionSwitch`. Add stress test verifying deterministic budget diagnostic. |
| **Unsigned `U64` / `USize` interval overflow (`hi + 1` at `U64_MAX`)** | Medium | Use closed `[lo, hi]` with `lo <= x && x <= hi` (never `x < hi + 1`), and separate signed `Int` vs unsigned `U64` partitioners so `U64_MAX` (`18446744073709551615u64`) never wraps to `-1`. |
| **String literal escaping / `\0` loss in AST wire codec** | Medium | Represent `PatStr.v` as `AstValue::VList` of byte `VInt`s (identical to `AstExpression::StringLit`), not a quoted `AstName`. Add codec round-trip test with `""`, `"\0\n\"\\"`, and multi-byte UTF-8 `"café"`. |
| **Or-pattern + `@` / `..rest` binder shadowing in closures/packages** | Medium | Wire `PatAt` and `PatSeq` (`rest`) into `syntax.tersus::flatBindsName`, `rewrite.tersus` package renaming, and `check.tersus` closure free-variable capture scans. Add explicit `pkg-*` and closure-capture tests. |
| **Self-hosting bootstrap hygiene** | Low | Never use PR N's newly added surface syntax inside compiler/stdlib sources in PR N itself (`AGENTS.md`). Update `bootstrap/tersus.sha256` once per PR; keep `runtime.sha256` unchanged (zero runtime changes!). |

---

## 4. PR-by-PR Implementation Plan

Each PR is independently buildable, cold-certifiable (`T2 == T3`, `R1 == R2`, uncached `validate-self`, integration, 16-shard corpus, `perf_guard.py`), and requires 2 independent code reviews before merging.

### PR 10 — Inclusive Ranges (`..=`) & `Byte` / Fixed-Width Integer Patterns
- **Goal:** Ship `a..=b` inclusive ranges and full literal/range pattern matching for `Byte` (`U8`) and all `<= 64-bit` fixed-width integer types (`I8`, `I16`, `U16`, `I32`, `U32`, `Int`/`I64`, `ISize`, `U64`, `USize`; optionally `I128`/`U128`).
- **Files touched:**
  - `lib/parser/lexer/lexer.tersus`: add `TokenKind::DotDotEq` (`69`).
  - `lib/parser/syntax/syntax.tersus`: parse `..=`, suffixed integer pattern literals/ranges, reject `..=` in `for`/`forall` with clear hint, reject open-ended `a..=` / `..=b`.
  - `lib/data/{ast/ast,reader/reader,arena/arena}.tersus`: tags `309` (`PatIntRangeIncl`), `310` (`PatTypedInt`), `311` (`PatTypedIntRange`).
  - `lib/elaborate/{records,patterns,consteval}.tersus`: closed-domain bounds table for all `IntKind`s, signed (`Int`) & unsigned (`U64`) closed-interval partitioners, `lo <= x && x <= hi` lowering via `Rel 0..5` + `VTypedInt`, `consteval` support for `Byte`/fixed-int comparisons.
  - Docs & tests: `AST_DATA.md`, `LANGUAGE.md`, `examples/byte_range_patterns.tersus`, `tests/integration/flat_pattern_codec.tersus`, `tests/corpus/patterns.tests`.
- **Verification matrix:**
  - `pattern_int_inclusive_max`: `match x { -9223372036854775808..=-1 => -1, 0..=0 => 0, 1..=9223372036854775807 => 1 }` exhaustive without `_`, zero overflow.
  - `pattern_byte_exhaustive`: `match b { 0..=127 => 0, 128..=255 => 1 }` and `0u8..=255u8` exhaustive without `_`; missing `255` witness when `0..=254`.
  - `pattern_fixed_int_domains`: `I8` (`-128i8..=127i8`), `U16`, `I32`, `U32`, `U64` (`0u64..=18446744073709551615u64`), `ISize`, `USize` exhaustive & gap witnesses; reject mismatched suffix (`1u32` on `Byte`) and out-of-domain (`256` on `Byte`, `-1` on `U8`).
  - `pattern_inclusive_empty_rejected`: `5..=4` rejected; `5..=5` accepted.
  - `pattern_inclusive_proof_facts`: arm `10..=20` proves `x >= 10 && x <= 20` (and negative test rejecting `x >= 11`).
  - `pattern_byte_const_fn`, `pattern_inclusive_with_or_and_guard`, `pattern_inclusive_in_for_rejected`.

### PR 11 — `Str<'a>` & `String` Literal Patterns
- **Goal:** Ship string literal patterns matching `Str<'a>` and `String` (plus `&`/`&mut`/`Deref` wrappers) via primitive byte-slice equality (bypassing user `Eq`), with `const fn` support and infinite-domain witness synthesis.
- **Files touched:**
  - `lib/parser/syntax/syntax.tersus`: parse `TokenKind::StringLit` in `parseAtomPattern` -> `PatStr`; reject `"a".."z"` / `"a"..="z"`.
  - `lib/data/{ast/ast,reader/reader,arena/arena}.tersus`: tag `312` (`PatStr`, referencing kind `4` `VList` of byte `VInt`s).
  - `lib/elaborate/{records,patterns,consteval}.tersus`: `TPat::StrLit`, `wantKind = 5` in `resolveSlotType`/`materializeAndStabilizeSlot` recognizing `Str<'a>` and `String`, length-grouped `DecisionSwitch` + inline byte equality (`<= 8` bytes) / compiler-resolved `Str::same` & `String::eqStr` on `.rodata` `StaticBytes` (`> 8` bytes), `pickStrWitness`, `consteval` `CVStr` length/byte/equality support.
  - Docs & tests: `AST_DATA.md`, `LANGUAGE.md`, `examples/str_patterns.tersus`, `tests/integration/flat_pattern_codec.tersus`, `tests/corpus/patterns.tests`.
- **Verification matrix:**
  - `pattern_str_basic_and_empty`: `""`, `"GET"`, `"POST"`, multi-byte UTF-8 `"café"`, embedded `\n`/`\"`/`\0`.
  - `pattern_string_owned_and_borrowed`: owned `String` (remains usable after match — non-consuming!), `&String`, `Box<String>` via `Deref`, `Str<'a>`, `&Str<'a>`.
  - `pattern_str_never_exhaustive`: missing `_` rejected with concrete shortest-ASCII witness (`""`, `"a"`, etc.).
  - `pattern_str_bypasses_user_eq`: custom/shadowed `Eq` or non-`Eq` context still uses primitive byte equality.
  - `pattern_str_or_redundancy_and_guards`: `"a" | "b"`, duplicate `"a" | "a"` rejected, `"a" if flag => 1, "a" => 2` accepted.
  - `pattern_str_proof_facts`: arm `""` proves `s.bytes.len = 0`; arm `"abc"` proves `s.bytes.len = 3` and `sliceGetByte(&s.bytes, 0) = 97u8` (plus negative proof test).
  - `pattern_str_const_fn`, `pattern_str_long_literal_bounded_cfg` (64+ byte literals stay well under `patternEmissionBudget`).

### PR 12 — `@` Bindings (`name @ Pat`)
- **Goal:** Ship `name @ Pat` across `match`, `if let`, `while let`, `let`, and `let ... else` with unified fail-closed ownership/borrowing rules, full `|` and guard support, and automatic validator proof facts.
- **Files touched:**
  - `lib/parser/syntax/syntax.tersus`: `IDENT '@' atom_pat` in `parseAtomPattern` (tighter than `|`), reject `_ @ Pat`, extend `flatBindsName`.
  - `lib/data/{ast/ast,reader/reader,arena/arena}.tersus`: tag `313` (`PatAt`).
  - `lib/elaborate/{records,patterns,rewrite,check}.tersus`: `TPat::At`, unified owned/`&T`/`&mut T` inner-binder legality check (§2.3.2), post-order binder emission (`Copy` inner fields before outer `name @`), transparent coverage unwrapping, `|` binder signature unification, guard-view binding, closure/package rename awareness.
  - Docs & tests: `AST_DATA.md`, `LANGUAGE.md`, `examples/at_patterns.tersus`, `tests/integration/flat_pattern_codec.tersus`, `tests/corpus/patterns.tests`.
- **Verification matrix:**
  - `pattern_at_scalar_and_range`: `x @ 1..=10`, `b @ 0u8..=127u8`, `s @ ("GET" | "HEAD")`.
  - `pattern_at_precedence`: `x @ (A | B)` succeeds; `x @ A | B` fails with helpful parenthesization hint; `x @ y @ 1..=5` chains; `x @ x @ _` fails duplicate binding; `_ @ _` rejected.
  - `pattern_at_owned_copy_inner`: `w @ Wrap { id, g: _ }` (owned `Drop` `Wrap`, `Copy` `id: Int`) succeeds, `move(w)` works, exact 1 drop!
  - `pattern_at_owned_noncopy_inner_rejected`: `w @ Wrap { g }` on owned non-`Copy` `Wrap` fails closed at elaboration.
  - `pattern_at_shared_ref_noncopy_inner`: `w @ Wrap { g }` on `&Wrap` succeeds (`w: &Wrap`, `g` read-only view, `from` preserved!).
  - `pattern_at_mut_ref_aliasing_rejected`: `w @ Wrap { g }` on `&mut Wrap` with non-`Copy` `g` fails closed; `w @ Wrap { id, .. }` with `Copy` `id` succeeds and allows mutating `*w`!
  - `pattern_at_or_let_else_while_let_guard`: `x @ E::A { v } | x @ E::B { v }`, `let o @ Option::Some { value } = opt else { ... }`, `while let ...`, `w @ Wrap { id: 1..=5 } if check(&w)`.
  - `pattern_at_proof_facts`: `x @ E::A { v }` proves both `x is E::A` and `(x as E::A).v === v` inside arm body (plus negative test).
  - `pattern_at_closure_capture_and_pkg_shadow`.

### PR 13 — Sequence Patterns (`Array<T, N>`, `Slice<'a, T>`, `List<T, a>`)
- **Goal:** Ship `[a, b]`, `[first, ..rest]`, `[..init, last]`, `[head, ..mid, tail]`, `[]`, `[..]` over `Array<T, N>`, `Slice<'a, T>`, and `List<T, a>`, backed by zero-clone `Addr::getRefAt` / `sliceGetRef`, exact-length `Array` & length-partitioned `Slice`/`List` Maranget coverage, and bounds-eliminating validator proof facts.
- **Files touched:**
  - **Zero-clone slice element borrow prerequisite (kept minimal inside PR 13 or split as a 100-LOC PR 13a if preferred):**
    - `lib/data/intrinsics/intrinsics.tersus`: `AstPrim::AddrGetRefAt`, `MirIntrinsic::AddrGetRefAt`.
    - `lib/elaborate/builtintable.tersus`: `Addr::getRefAt` contract (`cAddrGetRefAt` = `cAddrGetAt` pre + `*return === at(b, addrIdx(p) + i)`).
    - `lib/mir/{emit/operations,verify/intrinsics,moves/engine,ownership/analysis,ownership/rewrite,encode/models,encode/calls,encode/specs,encode/notes}.tersus`: wire `AddrGetRefAt` + `@model(sliceGetRef)` alongside `AddrGetRef`/`sliceGet`.
    - `lib/std/core/storage.tersus`: add verified `@model(sliceGetRef) fn sliceGetRef<'a, T>(s: &Slice<'a, T>, i: Int) -> &'a T from s`.
  - **Sequence pattern frontend:**
    - `lib/parser/syntax/syntax.tersus`: `[...]` in `parseAtomPattern`, `..` / `..rest`, at most one rest, reject `rest @ ..` with hint, extend `flatBindsName`.
    - `lib/data/{ast/ast,reader/reader,arena/arena}.tersus`: tag `314` (`PatSeq`).
    - `lib/elaborate/{records,patterns,rewrite,check,consteval}.tersus`: `TPat::Seq`, `Array<T, N>` static-length validation & `N`-column normalization, variable-length `Slice`/`List` length-partitioned Maranget specialization + open-tail `(P_max, S_max)` witness synthesis, `SlotStep` front/back/subslice variants, length `DecisionSwitch` DAG lowering, `from` provenance propagation.
  - Docs & tests: `AST_DATA.md`, `LANGUAGE.md`, `examples/sequence_patterns.tersus`, `tests/integration/flat_pattern_codec.tersus`, `tests/corpus/patterns.tests`.
- **Verification matrix:**
  - `pattern_array_exact_exhaustive`: `let [a, b, c] = arr;` irrefutable; `match arr` over `Array<Int, 3>` exhaustive without `_`; wrong length `[a, b]` rejected at compile time; `[a, ..]` accepted; `[a, b, c, d, ..]` rejected.
  - `pattern_slice_exhaustive_and_witness`: `[]`, `[x]`, `[_, _, ..]` exhaustive; missing `[_, _]` synthesized when `[_, _, _, ..]` skips length 2; `[first, ..mid, last]` overlapping-pattern order preserved.
  - `pattern_slice_zero_clone_nonclone_drop`: non-`Clone` `Drop` struct in `Slice<'a, T>` and `List<T>` binds `a: &T` and `rest: Slice<'a, T>` with exact `from` return provenance and zero clones (`run-eq` verifying exact drop counts!).
  - `pattern_list_owned_and_borrowed`: owned `List<T>` (temporary & local, exact drop timing on `match`, `let ... else`, `while let`), `&List<T>`, `Box<List<T>>` via `Deref`.
  - `pattern_array_owned_noncopy_no_double_drop`: owned `Array<Guard, 3>` binds `&Guard` views and runs `Drop` exactly 3 times.
  - `pattern_seq_mut_ref_read_only`: `&mut List<T>` / `&mut Array<T, N>` matches read-only without aliasing.
  - `pattern_seq_bounds_proof_facts`: arm `[first, ..rest, last]` proves `s.len >= 2`, `rest.len = s.len - 2`, and discharges `s.get(0)` / `s.get(1)` inside the arm body with zero runtime checks (plus negative test rejecting `s.get(2)` when only `len >= 2` is known).
  - `pattern_seq_nested_with_at_or_range_guard`: `[0x89u8, ver @ 1u8..=3u8, ..body] if body.len > 0 => ...`, `["GET" | "HEAD", path, ..] => ...`.
  - `pattern_array_const_fn`, `pattern_seq_duplicate_rest_rejected`, `pattern_seq_budget_stress`.

---

## 5. Summary of Sequencing & Dependencies

```
PRs 1–9 (Baseline / Certified)
   │
   ▼
PR 10: `..=` inclusive ranges + `Byte` (`U8`) & fixed-width int literals/ranges  [tags 309–311]
   │
   ▼
PR 11: `Str<'a>` & `String` literal patterns (byte-slice eq, const fn, witnesses) [tag 312]
   │
   ▼
PR 12: `@` bindings (`name @ Pat`) (fail-closed owned/&T/&mut T rules, proofs)    [tag 313]
   │
   ▼
PR 13: Sequence patterns (`Array<T, N>`, `Slice<'a, T>`, `List<T, a>`)            [tag 314]
       (includes `Addr::getRefAt` + `sliceGetRef` for zero-clone non-Clone slices)
```

*(Note: PR 10, PR 11, and PR 12 touch disjoint `TPat` arms and can be drafted in parallel if desired, while PR 13 benefits from landing after PR 10–12 so `[0x89u8, ver @ 1u8..=3u8, ..rest]` and `["GET" | "HEAD", path, ..]` work seamlessly on day 1.)*
