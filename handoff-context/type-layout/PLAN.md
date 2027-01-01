# Tersus type layout: implementation plan

Revision 2 · December 27, 2026 · Linux x86-64 · checked against [master `a7b27328`](https://github.com/weirdev/tersus/tree/a7b27328f546e689de0ef214775da38e8f7e7e63/tersus) · nothing implemented yet

This revision folds in the adversarial review and the 46 commits that landed after it. The last section lists what changed.

## Goal

Tersus currently lays out every struct in declaration order and gives every enum a four-byte tag. The goal is to:

- save bytes in the default layout wherever natural alignment allows;
- offer C-compatible layout for structs that ask for it;
- narrow enum tags, and drop the tag entirely when the payload has a value it can never hold.

Every rule depends on a type's shape and its guaranteed values. No rule may check for a type by name, including `Option` and `Box`.

```tersus
struct Header { first: Byte, length: Int, last: Byte };     // 24 bytes today, 16 after step 5

@repr(C)
struct CHeader { first: Byte, length: Int, last: Byte };    // stays 24, offsets 0, 8, 16

enum Wide { A { flag: Byte, n: Int }, B };                  // 24 bytes today, 16 after step 6
```

| Type | Today | After | Step |
|---|---:|---:|---|
| `Header` | 24 | 16 | 5 |
| `(Byte, Int, Byte)` | 24 | 16 | 5 |
| `Option<Byte>` | 8 | 2 | 6 |
| `Wide` | 24 | 16 | 6 |
| `Option<&Int>` | 16 | 8 | 9 |
| `Option<Box<Int>>` | 16 | 8 | 10 |
| `Option<Int>` | 16 | 16 | the payload needs 8-byte alignment |
| `Option<Addr<Int>>` | 16 | 16 | null is a valid `Addr` |

The "Today" column was measured with `intrinsic::slotSize` on a compiler built from `a7b27328`. The "After" column is calculated.

**This will not speed up the compiler.** In the review's prototype of steps 5 and 6, 12 of 14 central compiler types kept their size and allocated bytes changed by less than 1% per phase. The gain is for user types.

## The layout rules

1. **Structs and tuples:** place fields by ascending alignment, breaking ties by declaration order. Then round the size up to the largest alignment.
2. **Enums with a tag:** put the tag at offset 0, using 1 byte for up to 256 variants, 2 for up to 65,536, and 4 beyond that. Lay out each variant separately by rule 1, starting right after the tag. The enum takes the largest variant's size, rounded up to the largest alignment.
3. **Enums without a tag:** see step 9.
4. **`@repr(C)` structs:** use declaration order with C padding.

Ascending order is optimal, and it is the same rule with or without a tag. Every alignment is a power of two and every size is a multiple of its type's alignment. So the padding added while moving up through the alignments never exceeds what rounding the total to the largest alignment would add anyway. A brute-force check of 4,002 tagged and 8,007 untagged field lists found no counterexample.

**Layout depends only on the type.** It must never depend on which other types a program uses, because the compiler, frontend and emitter units are built separately and pass values to each other by pointer.

Field order in memory never affects evaluation order, drop order, printing or proofs. Those keep following declaration order.

## Already done, and what to wait for

| Item | State | Effect on this plan |
|---|---|---|
| 16-byte stack, closure and thread alignment | Landed, `924d466b` | The review's crash no longer reproduces. No step needed. |
| `tersus assumptions` listing `assume` | Landed, `ccc6dc66` | Confirmed working. Step 10 relies on it. |
| Single emitter size and alignment table (`frameLayouts`) | Queued, MT-410 | **Start after this lands.** Step 1 extends it. |
| `verify` using the shared layout code | Queued, MT-408 | **Start after this lands.** It removes one duplicate calculator. |
| Invariants on fields reached through `&mut` | Queued, MT-377 | Needed before step 10. |
| `Int` and `Byte` renamed to `I64` and `U8` | Queued, MT-226 | Only the spelling here changes. |
| Wider native package calls | Queued, MT-396 | Whichever lands second must update the ABI fingerprint. |

If MT-408 or MT-410 is withdrawn, do its layout part first as a separate PR.

## Steps

Each step is one PR with its tests and docs. Steps 1–3 must not change any output.

### 1. One source for field offsets

After MT-410, sizes and alignments come from one table, but offsets are still recomputed in several places. Add per-field offsets and the tag's position and width to that table, indexed by declaration order. Move these readers onto it:

- constructor offsets and `tupleElemOffset` in `emit/types.tersus`;
- the drop and print walks in `emit/helpers.tersus`, which each repeat the arithmetic;
- static records in `emit/values.tersus`, which must write fields in memory order while still looking values up by name;
- the fixed 8 and 16 byte offsets for list length and capacity in `emit/operations.tersus`.

**Done when:** the old and new compilers emit byte-identical IR for a fixed set of programs covering structs, tuples, enums, statics, drops, printing, closures and threads.

### 2. One place that touches tags

Put reading, testing, switching on and writing a tag behind shared helpers. Today `i32` tag accesses are written out in `functions`, `helpers`, `operations` and `values`, and again in the static record writer.

**Done when:** IR is byte-identical on the step 1 programs, and no `i32` tag access remains outside the helpers.

### 3. The last two duplicate calculators

`Block::cast` sizes types with its own walk in `erase.tersus` (`castLayoutAt`), and the native boundary has another in `abi/layout.tersus`. Move both onto the shared rules. Keep the cast check's stricter behavior: it refuses unknown parameters, missing declarations and by-value cycles.

**Done when:** outputs are unchanged and the existing cast, overflow and cycle tests pass.

### 4. `@repr(C)` and the `extern fn` check

Today `@repr(C)` is silently ignored, and so is `@repr(Fortran)` on an enum.

- Accept only `@repr(C)`, and only on non-generic structs. Reject any other argument or target.
- Allow these fields: fixed-width integers up to 64 bits, `Bool`, floats, `Addr<T>`, non-empty fixed arrays of allowed types, and other `@repr(C)` structs. Reject everything else, including empty structs.
- For an `extern fn`, follow `Addr` and `&` to the first non-pointer type. If that is a struct, tuple or enum, require `@repr(C)`. The error should suggest `Addr<Byte>` for an opaque handle, so no new syntax is needed.
- Update the Layout section of `LANGUAGE.md`, which currently promises C layout for every struct. Say that memory filled by C, the kernel or a file needs `@repr(C)`, including memory reached through `Block::assumeRaw`.

The compiler can't catch every such use of `assumeRaw`, since allocators use it legitimately with any type. That makes this a documented breaking change.

**Done when:** a C program and a Tersus program agree on `sizeof`, `_Alignof` and `offsetof`, and each can read and write a two-element array created by the other. This must link and run real C objects, which the review did not do.

### 5. Reorder struct and tuple fields

Turn on rule 1. Assert that `List` and `Slice` keep their address, length and capacity order; the tie-break guarantees it today, but other code relies on it.

**Done when**, in addition to the usual gates:

- `Block::cast` from `Header` to a 24-byte struct is **rejected**, and a cast between two types that now match in size is accepted. Run the cast test with `--freestanding-checked`: the review's prototype overflowed a buffer here, and a normal run did not show it.
- Array and `Addr<T>` strides are checked at run time for nested and generic types.
- A static record with reordered fields reads back correctly.
- Partial moves, `&mut` field updates and drop order are unchanged for structs that owned values.

### 6. Narrow tags and pack variants

Turn on rule 2. Compare and switch at the tag's own width instead of widening it first, which would add an instruction to every tag read. Single-variant enums keep a tag.

**Done when:** layout tests cover 256, 257, 65,536 and 65,537 variants without compiling enums that large. Real programs must dispatch correctly on the highest tag of 1- and 2-byte enums, and neighboring one-byte enums in an array must not overwrite each other.

### 7. Keep `Uninit` visible to layout

Erasure rewrites `Uninit<T>` to `T`, even inside other types' arguments. `Option<Uninit<&Int>>` and `Option<&Int>` therefore become one type. That is harmless today, but not once `&Int` has a value it can't hold: an uninitialized payload is all zeros, so `Some` would read as `None`.

- Keep `Uninit` in the arguments of named types, so the two stay distinct types.
- Record on each erased field whether it can hold uninitialized memory. Keeping the name distinct is not enough, because the field's own type is still erased.
- Do not fall back to disabling the optimization per program. That would break the rule that layout depends only on the type.

**Done when:** the review's `e5` program still returns 21, and the two types stay distinct through linking. Layouts do not change in this step.

### 8. No memory permissions at null

This gap is new; neither the first draft nor the review had it. `Block::assumeRaw(p, n)` accepts a null `p`. For a zero-sized type, a program can then write to the slot, borrow it and hold a null `&T`. I ran one on current master: it validates, proves that wrapping the reference gives `Some`, and returns the `Some` branch. After step 9 it would take the `None` branch.

Require `n = 0 || p != Addr::null()` for `assumeRaw` and `assumeShared`, and have `Addr::alloc` promise a non-null result. The allocators in `std` will then need a null check or a proof at each `assumeRaw` call.

**Done when:** that program is refused, and every `std` allocator validates and passes its zero-sized tests.

### 9. Drop the tag when the payload has a spare value

An enum can omit its tag when all of these hold:

- it has exactly one variant with fields and exactly one without;
- some field in the payload, possibly nested inside structs or tuples, can never be null;
- that field can't be uninitialized (step 7), and isn't inside `raw_cell` or `@sharedMutable` storage, where it could change behind a shared reference;
- the result is smaller than the tagged layout.

Null then means the empty variant. If several fields qualify, use the first in declaration order. A value already used this way is not offered to an enclosing enum, so `Option<Option<&Int>>` keeps an outer tag.

The first qualifying fields are `&T` and `&mut T`, which need no library change. When such an enum is passed in registers, pass the pointer as a pointer rather than an integer.

**Done when:** the same results hold for `Option`, a user-defined enum with reversed variants, and a payload whose pointer is not the first field. Cover moves, matching, printing, statics, and drops that run exactly once. Include `Option<Uninit<&Int>>` and an enum with two empty variants, which must both keep their tags.

### 10. Non-null from struct invariants, then `Box`

Any struct can offer the same guarantee by stating it in its invariant, which the validator already proves wherever a value is built:

```tersus
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
```

Accept only a top-level clause of exactly this form on an `Addr` field. Record it on the struct's base definition before erasure, using a compiler-private attribute that source code cannot write. Then add the clause to `Box`, with a null check in `Box::new`. The review confirmed that this version of `Box` compiles and passes its tests, whereas wrapping the address in a new type does not compile.

Two points to settle in the PR:

- **`assume` can still defeat it**, as it can any proof. `tersus assumptions` now lists each one.
- **A callee holding `&mut` to the field may set it to null and restore it before returning.** The validator allows this today. It is safe only because nothing else can inspect the enum during the borrow. Test that directly, and again against MT-377, which changes when these invariants are checked.

**Done when:** `Option<Box<Int>>` and an equivalent user-defined type are both 8 bytes, a write that could leave the field null is still refused, and the `Box`, `Deref` and allocator tests pass.

## IR budget

The owner approved a slight increase on December 27, but it probably won't be needed. The review found the frontend 149 KB under its limit; IR reductions have since landed and the limits were lowered to match.

| Unit | Size now | Limit | Room left |
|---|---:|---:|---:|
| Frontend | 56.52 MB | 59.66 MB | 3.15 MB |
| Emitter | 59.02 MB | 62.81 MB | 3.79 MB |
| Combined seed | 136.74 MB | 145.33 MB | 8.59 MB |

- Try to fit first. Step 6 shrank the frontend by 30 KB in the review's prototype.
- If a step still goes over, raise only that unit's IR `max_bytes`, by the measured shortfall. I read "slight" as at most 1% of a unit's limit across the whole project; anything more goes back to the owner.
- This does not cover the memcpy, allocation or memory limits.
- The PR must include `budget-increase-approved` in its commit message, or the merge train refuses it. State the before and after sizes there.

## Gates for every step

- Follow the Stage A checks in `AGENTS.md`: bootstrap fixpoint, `validate-self`, integration, the full corpus and `perf_guard.py`. Steps 5, 6, 9 and 10 change the compiler's own memory layout, so expect to pin T2 and check `T2 == T3`.
- `runtime.ll` did not change in the review's prototype. Check it at each step and re-pin only if it does.
- Change the version string in `nativeFingerprint` with every layout change, so stale native packages are rejected. Compiler caches already key on the compiler binary.
- Two independent reviews before submitting to the merge train.
- Report type sizes, allocated bytes, peak memory and compile time per step.

Steps 5 and 6 don't depend on 7–10, so the plan can stop after step 6 and still be complete.

## Out of scope

- Packed or unaligned fields, and custom alignment
- Passing C structs by value, C enum layout, and generic `@repr(C)` structs
- 128-bit fields in `@repr(C)` structs
- Fixed-width integers, floats, or names containing underscores in `extern fn` signatures, all of which the parser rejects today
- Spare values other than null. `Option<Bool>` and `Option<Option<Byte>>` could each save a byte by extending step 9 later.
- Boxed closures as tagless payloads, because their drop code already gives null a meaning

## What changed from the first draft

- **Removed:** the `NonNull<T>` type, the separate baseline and calculator PRs, and the option to disable tagless enums per program.
- **Changed:** ascending field order instead of descending, tuples included, and each variant packed separately after the tag.
- **Added:** the `extern fn` check, references as the first tagless case, the null-permission fix, and cast tests under the checked allocator.
- **Already fixed on master:** 16-byte alignment and the `assumptions` listing.

Still untested: any tagless-enum prototype, real C objects, and seven of the eight corpus shards against the steps 5 and 6 prototype. That prototype used descending order and a shared payload offset, so it supports the approach rather than these exact rules.
