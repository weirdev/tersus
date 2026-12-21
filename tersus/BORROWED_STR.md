# Borrowed `Str`, Userspace Fat Pointers, `'static` Lifetimes, and Trait Conversions (Design)

> **Status: Tracks 0–4 + Phase 7a + Phase 7b.** Follow-up to the stdlib containers optimization series (Phases 1–6a landed on `master`). Replaced the unverified post-validation `cap = 0` copy-on-write literal hack on `List<Byte>` with verified userspace fat-pointer views (`Slice<'a, T>`, `SliceMut<T>`, `Str<'a>`, `BoxSlice<T>`), a sound 2-state `'static` lifetime system (`&'static T`, `<'a>`, `NoRef` for `&'static`), multi-target trait conversions (`From`/`Into`/`AsRef`, including `From<Str<'a>> for String` and `From<Slice<'a, T>> for List<T>`), compact deduplicated `.rodata` `StaticBytes` string literals (`"..." : Str<'static>`), borrowed `HashMap`/`HashSet`/`Interner` lookups and conditional-owned inserts (`hashMapLookupStr`, `hashMapContainsStr`, `hashMapInsertIfAbsentStr`, `hashSetContainsStr`, `hashSetInsertStr`, `internerLookupStr`, `internerInternStr`), zero-copy cursors (`Iter<'a, T>`, `Lines`, `Split`), and verified `Cow<'a, T>` / `CowStr<'a>`. The `cap = 0` COW sentinel (`listMaterialize` and `if l.cap = 0` materialization branches) has been completely deleted from `lib/std/core/storage.tersus`, `lib/mir/opt/`, and `lib/mir/emit/`.

## Motivation

Native code already avoids `alloc + memcpy + free` for string literals, but it does so through an **unverified post-validation optimizer hack** (`MIR.md:664`, `lib/mir/opt/collections.tersus:12`, `lib/mir/emit/operations.tersus:1095-1106`): string literals emit a `List<Byte>` pointing to a private `.rodata` constant with `cap = 0` and `len > 0`, which directly violates `List<T>`'s verified `len <= cap && whole(blk)` invariant (`lib/std/core/types.tersus:26`), forces defensive `if l.cap = 0 { listMaterialize(...) }` COW branches into `lib/std/core/storage.tersus:89-90,131,157` and `List::drop`, and emits un-deduplicated per-function `const.<owner>#<n>` globals (`lib/mir/emit/values.tersus:249-263`). Worse, the parser expands every byte of every string literal into its own `VInt` AST node (~184K AST nodes in `lib/` + `compiler/`).

At the same time, the existing `struct Str { pub base: &String, pub start: Int, pub end: Int }` (`lib/std/string/string.tersus:64-72`) can only slice a live `String`, not `.rodata`.

This design fixes all of these cleanly and deletes the unverified `cap = 0` sentinel completely:

1. **Compact byte-string literal AST/MIR node + deduplicated `.rodata` + bulk `std::sys` I/O** (standalone P0 win).
2. **Multi-target trait impls (`From<T>`, `Into<T>`, `AsRef<T>`)** with collision-free MIR mangling across the whole pipeline.
3. **Retiring hardcoded `Box<Array<T>>` / `SAny` / `Unsize`** in favor of pure-stdlib `BoxSlice<T>`.
4. **Sound `'static` lifetimes (`&'static T`, `Str<'static>`, `Slice<'a, T>`) + userspace fat pointers** with zero separate `StaticStr` type and zero runtime lifetime field.
5. **Full migration of `"..."` literals to `Str<'static>`**, borrowed `HashMap<String, V>::lookupStr`, and **complete removal of the `cap = 0` COW sentinel** from `mir/opt`, `mir/emit`, and `std/core/storage`.

---

## 1. Track 0 (P0) — Compact String Literals, Deduplicated `.rodata`, and Bulk I/O

Standalone performance and IR-size win with zero type-system changes:

- **Compact literal AST/MIR node:** Replace parser expansion of `"..."` into `String { bytes: BytesFrom([b0, b1, ...]) }` (`lib/parser/syntax/syntax.tersus:2825-2867`) with a single byte-string literal AST/MIR node (`BytesLit`), eliminating ~184K `VInt` AST nodes when compiling `lib/` and `compiler/`.
- **Deduplicated `.rodata` constants:** Intern identical byte constants per LLVM module in `lib/mir/emit/values.tersus` using LLVM `private unnamed_addr constant [N x i8] c"..."` syntax instead of per-function `const.<owner>#<n>` arrays.
- **Bulk `(addr, len)` `std::sys` I/O:** Add `writeBytes`, `writeErrorBytes`, `readFileBytes`, `writeFileBytes`, and `readLineBytes` in `lib/std/sys/{io,console}.tersus` (reseeding `runtime.ll` and `tersus.ll`) so `String::readFile`/`writeFile`/console output stop buffering byte-by-byte.

---

## 2. Track 1 — Multi-Target Trait Impls and `From` / `Into` / `AsRef`

### Why Multi-Target Impls Need Full Pipeline Mangling

Today `lib/elaborate/traits.tersus` keys `st.impls`, `st.implArgs`, `st.implBounds`, and `st.implBoundsNodes` by `(Trait, Type)`, permitting at most one impl of a trait per type. Moreover, mangled symbol names omit trait arguments:

- Function symbol: `implFunctionName` (`lib/elaborate/traits.tersus:62-64`) produces `<String as From>::from`, colliding on `impl From<Str> for String` vs `impl From<List<Byte>> for String`.
- Check wrapper: `"From for String::from"` (`lib/elaborate/traits.tersus:3264`) collides identically.
- Downstream MIR parsers (`companionOf` and `parseImplCheckName` in `lib/mir/copies/keys.tersus:221-235`, `lib/mir/copies/calls.tersus:196-201`, `lib/mir/encode/wire.tersus:128-133`, `lib/mir/pack/proofs.tersus:438`, `lib/mir/opt/inline.tersus:295`) split on the first `>` or `" for "` and ICE if `<...>` appears inside the trait name.
- Module interfaces export one entry per `(trait, type)` (`lib/elaborate/exports.tersus:750-761`) and silently drop later entries on import (`lib/elaborate/elaborate.tersus:210-221`).

### Design

- **Impl key:** Key `st.impls`, `st.implArgs`, `st.implBounds`, and `st.implBoundsNodes` by `(Trait, TraitArgsKey, Type)` (where `TraitArgsKey = ""` for 0-arg traits like `Clone`/`Eq`/`Hash`, preserving existing fast paths).
- **Coherence:**
  - Duplicate or overlapping `(Trait, TraitArgsKey, Type)` impls are refused.
  - `Deref<Target>` remains explicitly single-target per type (a second `impl Deref<U> for T` is refused explicitly, independent of the impl map key).
- **Collision-free mangling across `elaborate` and `mir`:**
  - For 0-arg traits, keep `<Type as Trait>::fn` and `"Trait for Type::fn"` unchanged.
  - For parameterized trait impls with concrete/parameter trait args, include the canonical rendered trait args in both names using balanced angle-bracket parsing in `companionOf` / `parseImplCheckName` (e.g. `<Type as Trait<A, B>>::fn` and `"Trait<A, B> for Type::fn"`), updating `lib/mir/copies/keys.tersus`, `lib/mir/copies/calls.tersus`, `lib/mir/encode/wire.tersus`, `lib/mir/pack/proofs.tersus`, and `lib/mir/opt/inline.tersus` to match balanced `<>` brackets rather than first `>`.
  - Update `AstInterface` export/import (`exports.tersus`, `elaborate.tersus`) to serialize and import `traitArgs` on every `impls`/`implArgs`/`implBounds` entry without dropping entries.
- **Call resolution for `From<T>` / `Into<T>` / `AsRef<T>`:**
  - `From<T>` (`fn from(value: T) -> Self`) and `AsRef<T>` (`fn asRef(self: &Self) -> T from self` or `-> &T from self`):
    - Inherent methods win over trait methods of the same name when unambiguous, or explicit `<Target as From<Source>>::from(x)` / `Target::from(x)` resolves by matching the argument type `Source` against the impls of `From<...>` for `Target` (solving both `String::from(s)` and `I16::from(x)` vs `lib/std/word/word.tersus:29-30`!).
    - `x.into()` resolves via expected-type-directed `Into<Target>` / `From<Source>` dispatch (without requiring blanket impls over bare `T`): when expected type `Target` is concrete and `impl From<Source> for Target` exists, `x.into()` lowers to `<Target as From<Source>>::from(x)`.
  - **No implicit `Deref` coercion:** Keep conversions explicit (`s.asStr()`, `String::from(s)`, `x.into()`). `Deref` stays for field/match/variant look-through; if `Deref::deref` is used with borrowed views, update its signature to `fn deref(self: &Self) -> T from self` (and keep `Deref` out of `coerceCore` so no silent coercions or unexpected field shadowing occur on `String`).

---

## 3. Track 2 — Retiring Hardcoded `Box<Array<T>>` / `SAny` / `Unsize`

`Box<Array<T>>` (`Size::SAny`, `Unsize`, `NewBoxedArray`, `NewEmptyArray`, `cloneBoxedArray`, `eqBoxedArrays`, `sizedBoxedSet`) is currently hardcoded across `lib/elaborate/`, `lib/mir/copies/`, `lib/mir/lists/`, `lib/mir/emit/`, `compiler/backend/`, 4 examples, and 11 corpus suites (`45+` tests).

- **Pure-stdlib replacement:** Define `BoxSlice<T>` in `lib/std/core/` (16-byte `{ ptr, i64 }` layout, identical to today's `Box<Array<T>>`):
  ```tersus
  struct BoxSlice<T> {
      addr: Addr<T>,
      len: Int,
      ghost blk: Block<T>,
  } invariant [{
      affirm base(blk) = addr;
      affirm whole(blk);
      affirm cap(blk) = len;
      affirm count(blk) = len;
      affirm len >= 0;
      affirm forall j in 0..len: filled(blk, j) = true;
  }];
  ```
- Implement `Drop`, `Clone`, `Eq`, `Sequence<T>`, `BoxSlice::new(n, x)`, `BoxSlice::empty()`, `BoxSlice::fromList(xs)`, and `impl<T, n> From<Box<Array<T, n>>> for BoxSlice<T>` in pure stdlib Tersus.
- **Keep `Size::SAny` only if still needed as parser placeholder** (audit every use in `lib/parser/syntax/syntax.tersus:1201,1640,...` and replace non-size arg placeholders with a dedicated `ArgV::Type { ty }` enum variant so `Size` has only `SConst` and `SVar`), and refactor `MirLists` scalar list literal materialization (`lib/mir/lists/functions.tersus`) off `makebox (const array ...)`.
- Migrate all examples (`box_array`, `vec`, `generic_structs`, `rejected/box_array_size`) and 11 corpus suites to `BoxSlice<T>`, then delete `Unsize`, `NewBoxedArray`, `NewEmptyArray`, `cloneBoxedArray`, `eqBoxedArrays`, `sizedBoxedSet`, and `unsizedBoxed` compiler paths.

---

## 4. Track 3 — Userspace Fat Pointers and Sound `'static` Lifetimes

### 4.1 Userspace Fat-Pointer Layout (`Slice<'a, T>` and `Str<'a>`)

Thin references (`&T`, `&mut T`, `&'static T`) remain 1-word LLVM `ptr`s. Fat-pointer views are ordinary userspace structs with erased `ghost` borrow witnesses:

```tersus
struct Slice<'a, T> {
    addr: Addr<T>,
    len: Int,
    ghost blk: &'a Block<T>,
} invariant [{
    affirm len >= 0;
    affirm sliceWithin(*blk, addr, len);
}];

struct Str<'a> {
    bytes: Slice<'a, Byte>,
};
```

- **Runtime layout:** `{ ptr, i64 }` (16 bytes, `Copy`, `Clone`, no `Drop`).
- **Addressing C2 (`ghostGo` + `&Block<T>`):**
  - Update `ghostGo` (`lib/elaborate/core.tersus:754-760`), `implementsMarkerIn`, and `isGhostTyAt` (`lib/elaborate/check.tersus:1832`) to distinguish **borrowed** ghost permissions (`&'a Block<T>`) from **owned linear** permissions (`Block<T>`):
    - An owned `Block<T>` remains linear (non-Copy, forbidden inside `List`/`Box`/generics without `Drop`).
    - A borrowed `&'a Block<T>` is **non-linear and `Copy`** — matching `MirMoves` (`lib/mir/moves/base.tersus:868-891`) — so `Slice<'a, T>` and `Str<'a>` are `Copy`, allowed in `Option`/`List`/`HashMap`/generic args (subject to the `'static`/borrow rules below), and comparable with `=`.
  - Compare prior art: `ReadSlice<E>` (`lib/std/thread/thread.tersus:27-40`) uses an owned fractional `Block<E>`; `Slice<'a, T>` uses a scoped/static `&'a Block<T>` borrow so it is freely `Copy` and requires no linear return/join.
- **Addressing C3 (`Slice::sub` and offset reads):**
  - Extend `AddrOffset` in `lib/mir/encode/specs.tersus:212-213` and `Addr::get` in `lib/elaborate/builtintable.tersus:363` / `lib/mir/encode/specs.tersus:66-70` with an offset-aware read model:
    - `Addr::get` accepts `&Block<T>` (borrowed read-only block) and checks `addr = Addr::offset(base(*blk), off)` with `0 <= off`, `off + i < cap(*blk)`, `filled(*blk, off + i) = true`, returning `at(*blk, off + i)`.
    - `AddrOffset` specifies `Addr::offset(p, 0) = p` and `Addr::offset(Addr::offset(p, a), b) = Addr::offset(p, a + b)`.
    - `Slice::sub(self: Slice<'a, T>, start: Int, end: Int) -> Slice<'a, T>` computes `Addr::offset(self.addr, start)` and proves the invariant with zero extra runtime word (keeping `Slice` strictly 16 bytes; fallback if offset proofs hit slice limits: 3-word `(base, start, len)` with `start` at runtime).

### 4.2 Sound Minimal 2-State `'static` Lifetime System

One type (`Str<'a>`, `Slice<'a, T>`), **zero separate `StaticStr` type**, and **zero runtime lifetime field**.

- **Lexer & syntax (`lib/parser/lexer/lexer.tersus`, `lib/parser/syntax/syntax.tersus`):**
  - Tokenize `'static` and lifetime identifiers (`'a`) — single quote `'` is currently unused (`lexer.tersus:487`), requiring a 2-stage bootstrap seed (lexer first).
  - Fix diagnostics (`syntax.tersus:1053`) so type parameters are no longer printed as `'T` (avoiding collision with `'a`).
  - Reference types: `&'static T`, `&'a T`, `&T`, `&mut T` (`&mut 'static` is not added).
  - Structs: `struct Slice<'a, T>`, `struct Str<'a>`. Omitting the lifetime at use sites (`Str`, `Slice<T>`) means scoped; writing `'static` (`Str<'static>`, `Slice<'static, Byte>`) means static.
- **Two compile-time lifetime states (`'static` vs scoped):**
  - Carried in `codec::Type` (`lib/data/codec/codec.tersus`), elaborator `Ty` (`lib/elaborate/state.tersus`), and MIR type tokens (`lib/mir/`) across the link wire format so post-link `check-spawns` (`compiler/compiler.tersus:526-531`, `lib/mir/moves/moves.tersus:316`) sees the `'static` bit accurately (**fixes H2**).
  - Erased only when generating monomorphized instance names and LLVM layouts (`MirMono` / `MirEmit`), so `Str<'static>` and scoped `Str` share one `{ ptr, i64 }` implementation with zero duplicate codegen.
- **Soundness rules (addressing H1, H4, H8, C6):**
  1. **Strict invariance in mutable and container positions (H1):**
     - **Covariant (`'static` → scoped allowed):** top-level `&'a T` and read-only view structs `Slice<'a, T>` / `Str<'a>` passed by value.
     - **Invariant (`'static` → scoped FORBIDDEN):** `&mut T`, `List<T>`, `Box<T>`, `BoxSlice<T>`, `HashMap<K, V>`, `HashSet<K>`, `mem::replace`, and any mutable struct field. `matchType` (`lib/elaborate/core.tersus:309-310`) must preserve lifetime equality under `&mut` and type-constructor arguments, so a scoped `Str` can never be pushed into a `&mut List<Str<'static>>` or written into a `&mut Str<'static>`.
  2. **Interior-mutability ban for `.rodata` `&'static T` (H8):**
     - `&'static T` backed by `.rodata` is permitted only for **interior-mutability-free** types (rejecting `@sharedMutable` types such as `AtomicU32`, `AtomicInt`, and `atomic_invariant`, `@lang("raw_cell")` `RawCell<T>`, `@localInvariant`, and any struct/enum/reference/container transitively containing them).
  3. **Explicit `from`-union join rule (H4):**
     - For `fn f<'a>(a: Str<'a>, b: Str<'a>) -> Str<'a>`:
       - Lifetime join is 2-point: `'static ⊔ 'static = 'static`; `'static ⊔ scoped = scoped`; `scoped ⊔ scoped = scoped`.
       - When the joined result is scoped, its borrow origin is the `from`-union of all **non-`'static`** arguments mentioning `'a` (so `f("lit", s.asStr())` has result origin `from s`, while `f("a", "b")` returns `Str<'static>` with empty origin).
     - `referenceReach` (`lib/mir/moves/base.tersus:960-1022`) treats an abstract `'a` parameter conservatively as scoped inside a generic function body.
  4. **By-value reference-holder returns and `from` clauses (C6):**
     - Update `lib/elaborate/check.tersus:1136-1188` and `lib/mir/moves/engine.tersus:2601-2603`:
       - A return type whose lifetime arguments are all `'static` (`fn tag() -> Str<'static>`) is **not** a local reference result and needs no `from` parameter.
       - A `from` clause may name a by-value parameter whose type holds a scoped reference (`fn trim<'a>(s: Str<'a>) -> Str<'a> from s`), propagating `s`'s loans transitively to the return value.

---

## 5. Track 4 — Borrowed `Str<'static>` Literals, Full Migration, and Deleting `cap = 0` COW

- **Static `.rodata` byte-slice model & `Eq` (C4):**
  - `"hello"` parses to the Track 0 compact literal node and elaborates to `Str<'static>`, pointing at a deduplicated `.rodata` constant.
  - Validator models `Str<'a>` equality and literal facts via a **byte-sequence model** (`bytesOf(s)` / sequence extensionality over `0..s.len`):
    - Static `.rodata` literals carry a compiler-verified byte-sequence specification (`size(lit) = N`, `get(lit, i) = b_i`, immutable static block), so `affirm s = "foo"`, `size("foo") = 3`, and `get("foo", 0) = 102` validate cleanly.
    - `impl Eq for Str<'a>` compares lengths and bytes, proving `affirm return = (self = other)` via byte-sequence extensionality.
- **Provable borrowed map lookup (H7):**
  - Extract a single shared byte-sequence hash function `hashBytes(s: Str) -> Int` (backed by a shared ghost byte-hash specification) used by both `String::hash` and `Str::hash`, so `hash(s) = hash(s.asStr())` is provable.
  - Add `HashMap<String, V>::lookupStr` / `containsStr` / `lookupIndexStr` (and `HashSet<String>::containsStr`) comparing stored `String` keys against `Str` via byte equality.
- **Full codebase migration (no backwards-compatibility shims):**
  - Migrate all **~18,053** string literals across `lib/`, `compiler/`, `examples/`, and `tests/`:
    - Read-only parameters (`startsWith`, `endsWith`, `contains`, `pushStr`, `print`, `printError`, error messages, `lookupStr`, `containsStr`) take `Str` directly — zero allocations.
    - Static table/label collections (`primitiveWords`, `listWords`, token tags, error strings) hold `Str<'static>` directly — zero allocations and zero `Drop`.
    - `x = "lit"` comparisons (~3,375 sites) become either `Str = Str` (where `x` migrated to `Str`) or `x.asStr() = "lit"` (or `x.eqStr("lit")`).
    - `.concat` / `.then` on literals (~904 sites) use `Str::concat` / `String::from(...)` / `String::pushStr`.
    - Owned `String` boundaries use explicit `String::from(...)` / `.into()`.
- **Delete the `cap = 0` COW sentinel completely:**
  - Remove `Static cap == 0 escaping String literals` from `lib/mir/opt/collections.tersus:12`.
  - Remove the `store i64 0` cap override and `List::drop` `cap > 0` guard in `lib/mir/emit/operations.tersus:1095-1106` and `lib/mir/emit/drops.tersus`.
  - Remove `listMaterialize` and all `if l.cap = 0 { listMaterialize(...) }` COW branches from `lib/std/core/storage.tersus:89-90,131,157,243-269` (leaving only `listNew()`'s empty `len = 0, cap = 0` growth path).
  - Restore `List<T>`'s `len <= cap && whole(blk)` invariant strictly across validation, optimization, and native codegen.

---

## Sequenced Delivery Plan

| Track | Scope | Ships Independently? |
|---|---|---|
| **Track 1** *(first)* | Multi-target trait impls (`(Trait, TraitArgs, Type)` + balanced-`<>` MIR mangling + interface serialization) + `From<T>`, `Into<T>`, `AsRef<T>` | Yes (PR 1) |
| **Track 2** *(second)* | Pure-stdlib `BoxSlice<T>`, migrate `Box<Array<T>>` callers/tests, retire `Unsize` / `NewBoxedArray` / `cloneBoxedArray` / `eqBoxedArrays` / `sizedBoxedSet` | Yes (PR 2) |
| **Track 0** *(P0)* | Compact `BytesLit` AST/MIR node + deduplicated `.rodata` `c"..."` globals + bulk `(addr, len)` `std::sys` I/O (`runtime.ll` + `tersus.ll` reseed) | Yes (PR 3) |
| **Track 3** | Lexer `'static` / `<'a>` (2-stage seed), sound 2-state `'static` lifetimes (invariance, interior-mutability ban, `from`-union, C6 returns), `ghostGo` `&Block` fix, `AddrOffset` spec, `Slice<'a, T>` & `Str<'a>` | Yes (PR 4) |
| **Track 4** | `"..."` → `Str<'static>`, `Str` `Eq` & shared byte-hash `lookupStr`, full migration of 18K literals, **delete `cap = 0` COW sentinel** from `mir/opt`, `mir/emit`, and `std/core/storage` | Yes (PR 5) |
| **Phase 7a** | Covariant `'a -> '_` shortening, ref-free `Ctor` `&mut` stores, generic lifetime+type enum mono/copies owner renaming, `Slice` helpers (`SliceSplit`, `Iter<'a, T>`, `List::asSlice`), `Str` (`trim*`, `stripPrefix`/`stripSuffix`, `Lines`, `Split`), verified `Cow<'a, T>` / `CowStr<'a>`, conditional-owned `Str` inserts (`hashMapInsertIfAbsentStr`, `hashSetInsertStr`, `internerLookupStr`/`internerInternStr`), zero-copy `lex::tokStr` & `mir::full::tokens::{textStrAt, tokenSlice}` | Yes (PR 6) |
| **Phase 7b** | Verified `SliceMut<T, r: Alloc>` (`{ xs: &mut List<T, r>, start: Int, len: Int }`, 24 bytes, `List::asSliceMut`, `len`, `isEmpty`, `subMut`, `asSlice`, `get`, `replace`, `set`, `swap`, `reverse`, `fill`, `toList`), trait-arg lifetimes (`impl<'a> From<Str<'a>> for String`, `impl<'a, E: Clone> From<Slice<'a, E>> for List<E>`, `.into()`), and compiler zero-copy `tokStr`/`textStrAt` adoption | Yes (PR 7) |
| **By-value `Copy` views** | `Copy` + `Clone` for `Slice<'a, T>` and `Str<'a>`, `self: Self` view methods, and full codebase migration of `Str<'a>` / `Slice<'a, T>` parameters and call sites to by-value register passing | Yes |
