# Drops, linear types and raw pointers (design)

> **Reconciled (2026-10-30, `REFERENCES.md` stage 1).** Two statements below are superseded and are marked where they stand: user-defined drops are built, and the built `drop` takes `self: Self`, not `&Self` (`POINTERS.md`, Status item 9 is the record of the built form; `examples/drops.tersus` exercises it). And `&mut T` now exists as a nonescaping update reference (`REFERENCES.md` stages 2-3, `LANGUAGE.md` "Updating through a reference"); a drop still takes `Self`, because it consumes the value — `&mut` was not needed for it and is not used by it. The rest of this document remains the design for what is not built (linear types, raw pointers).
>
> **Reconciled (2026-10-31, updated 2026-12-28).** `Clone` is an ordinary trait with a `clone` of its own (`LANGUAGE.md`, Moves, Clone And Copy), and an `impl Clone` for a linear type is refused (an explicit `impl Clone` for a `Drop` type follows the versioned rule in `LANGUAGE.md`). View undisturbedness and the single-owner view rule now apply uniformly to all non-`Copy` types in both `MirMoves` (`viewsDisturbed`) and `ownership` (`viewErrors`), not only to `Drop`-holders; compiler-inserted disturbed-view copies are rejected rather than synthesized. `Drop` is now a first-class default capability bound on plain generic type-parameter binders (`<T>` implies `T: Drop`), with opt-out relaxation via `T: ?Drop` (including `T: Protocol + ?Drop` in either order) on generic binders only; `?Drop` parameters are tracked by `MirMoves` as abstractly linear (must be consumed, returned, or forwarded on every path, never discarded or held across `await`). Negative impls (`impl !Drop`) are forbidden, and a generic `impl Drop` must match its aggregate's declared generic domain (no parameter specialization/repetition, and matching trait bounds, associated-type equalities, `where const` equalities, and outlives predicates).

> **Provisional.** This is a plan, not a decision, and it was revised once already: the first draft assumed implicit copies, and explicit `Clone`/`Copy` and the `MirMoves` check were built before any of it. Expect more changes when the drops are started (the flag word, the moment a drop runs and the `eval` change are open, see Decisions). Where the text says "now", it means the code as of the explicit-copies change.

This is the design for steps 25 to 27 of the roadmap in `README.md`, written against the code as it is: the ownership pass (`lib/mir/ownership/`, who owns what), `LlvmRuntime` (`tersus_drop` walks a type descriptor), the emitter (`lib/mir/emit/emit.tersus`), `MirEval` (which ignores `Drop`), and a validator that treats values as immutable. Nothing here is built, except what came first and changed the plan: copies are explicit (`clone`, `impl Clone for T { };`, `impl Copy for T { };`), statements carry their line (`Mark`, `GhostPosition`), and `MirMoves` finds a use of a moved value, see LANGUAGE.md, Moves, Clone And Copy.

**Ownership implementation (2026-11-05).** `lib/mir/ownership/`
now performs reference-write expansion, liveness/loan analysis, move/copy/peek
rewriting and drop elaboration. `MirHousekeeping` is the Result-returning host;
the operand-role classification the move checker uses is in `MirMoves`. The
heap model of `TestOwnership` has its own drop classification. The native
monomorphization adapter remains Haskell, and no Haskell ownership transform
remains. This changes where ownership is implemented, not the drop signature or
runtime ABI.
Ownership counts consuming reference writes when tracking moves and cleanup,
and emits an explicit drop of the old owned referent before storing its
replacement. Mutable parameters do not qualify as permanently stable
read-only sources. The heap-model regressions cover stored owners and views
used after replacement.

## Where things stand

- Ownership is implicit and structural. `needsDrop` says a type owns something to free (a list, a `Box`, or a struct, enum or array that holds one). `insertOwnership` turns every use into a `Move` or a `Clone` and puts a `Drop` for every owned local at each `Return`. `tersus_drop` frees by walking the descriptor. A moved-from slot holds cleared words, and dropping that does nothing. (Written before drops were built: the ownership pass now drops only what is held, see "Moved-from values" below, and nothing is cleared.)
- Copying is explicit (it was implicit: a value wanted twice was cloned): a value that is not Copy is moved, and the program writes `clone(x)` to keep it. A clone has the value of what it copies, which is why a proof about a value stays true. `MirMoves` already does the first half of the check that Part 2 asks for: it follows places (a local with the fields and elements followed from it, and the views that `get`, a field read, a cast, `Box::unbox`, `match` and `for` make of them) along every path, and reports with a line. The linear check is that pass with one more fact per local, the obligations to move it. Positions in errors, which the first draft listed as future work, exist.
- A drop is memory only. Nothing a program writes runs when a value goes away, and nothing stops a program from forgetting a handle.
- There is no unit type (a function that does something returns an `Int`), no visibility of fields, and a trap ends the process with no unwinding. (Written before references were held by locals: `&T` is now also a local read reference, and `&mut T` a nonescaping update reference, see `REFERENCES.md`.)
- `eval` runs the validated MIR, which has no ownership in it. `testNative` compares `eval` with the executable, so any effect a drop has must be in both.

## Three kinds of type, and one new rule

| Kind | Copied wherever wanted | `clone(x)` | Dropped implicitly | Made by |
|---|---|---|---|---|
| **Copy** (now) | yes | if Clone | yes (nothing to free) | `Int`, `Byte`, `Bool`, functions, `impl Copy for T { };` |
| **moved** (now: every other type) | no | if `impl Clone` | yes, freeing what it owns | everything else |
| **affine** | no | only if the type says it has `Clone` | yes, at the end of its life, running its `Drop` | `impl Drop for T` |
| **linear** | no | no | no: it has to be consumed | `linear struct`, `linear enum` |

"Moved" is the old "plain / owning" row without the implicit copy; affine is moved plus a `Drop`. A type with a `Drop` is never Copy (the checker refuses `impl Copy` for it), so it cannot be passed to the Copy-only `array(n, x)` builtin; instead use `Array::filled(n, x)` or `BoxSlice::filled(n, x)`, which require `Clone`.

The kind of a type is that of its most restrictive part: a struct, enum, array or `Box` that holds a linear value is linear, one that holds an affine value is affine (the same walk as `needsDrop`, which is where it is computed). `List<T>` and `Array<T, N>` of such a type are refused for now (see Containers).

A type has a `Drop` or is `linear`, not both: a drop is the implicit use of a value at the end of its life, and a linear value has none.

## Part 1: user defined drops (step 26)

```tersus
trait Drop {
    fn drop(self: &Self) -> Int [{ }] [{ }];
};

struct Logged { id: Int };

impl Drop for Logged {
    fn drop(self: &Self) -> Int {
        writeByte(self.id);        // an effect the validator does not look at
        return 0;
    };
};
```

**Superseded: the built signature is `self: Self`.** (`POINTERS.md`, Status item 9: the drop takes the value, so it can use up a permission it holds; the runtime frees the fields after it.) The draft below proposed `self: &Self`, not `&mut Self`, on the reasoning that follows. The drop reads the value, and the compiler drops the fields afterwards, so closing a descriptor, writing a trailer or calling `free` on a pointer in a field needs nothing to be written to. This avoids adding `&mut` for one use. The trait is in `lib/std/prelude/prelude.tersus` like `Sequence`, and is the one trait the compiler knows by name (`progDrops :: Map Name Name` in the MIR, type to impl function).

**The contract is empty on purpose.** A drop is called where the program says nothing, so it may not ask for anything: no input contract (an impl may ask for less than a trait, and the trait asks for nothing), the invariant of the struct is assumed as for any value of it, and the function must end (a `~` drop is refused). The validator checks the `drop` function like any other impl function. It does not need to see the implicit calls: the drop reads a value and returns an `Int`, so it cannot change any value of the program, and what was proved about values stays true after it runs. (The roadmap asks for the validator to see the call; the immutability of values makes that unnecessary, and the contract above makes it safe.)

**When it runs.**

1. When a local that holds the value is assigned over: before the new value is stored.
2. When the function or an `if`/`else`/`with` block exits, for every local bound in that scope that still holds one, in the reverse (LIFO) order of the locals (the highest local number first), so RAII guards (such as `Ref` / `RefMut`) drop before the owners they borrow.
3. When what contains it is dropped: the `drop` of the value first, then its fields in declaration order (as Rust does), and a `Box` drops what it holds before it frees.
4. Never on a trap. `fail` exits the process; nothing unwinds. A program that wants a file closed on every path uses a linear type (Part 2), which cannot reach the end without closing it.
5. A value that `main` returns is dropped after it is printed.

An explicit early drop is a function, not a feature: `fn discard<T>(x: T) -> Int { return 0; }` takes the value, and the parameter is dropped at its return.

**Moved-from values: move tracking with drop flags (built).** A `File { fd: 0 }` cleared to zeros is a valid file, so cleared words cannot mean "moved out". The design weighed a hidden word in each value with a `Drop` against drop flags as `Bool` locals in the MIR, as Rust has; the flags are what is built, with no layout change and no clearing:

- The ownership pass (`lib/mir/ownership/drops.tersus`) follows every owned local, and each owning field of it, through the control-flow graph as held, empty, or held on some paths only, and drops a value only where it is held. Where the paths differ it keeps a `Bool` flag local per local or field and drops under a test of it.
- A value whose type has no drop of its own owns only what its fields own. With a field taken out (`TakeField`), it is dropped as the fields that are left: each is taken into a temporary and dropped, under its flag when it was taken on some paths only and under a test of the variant for an enum. When every owning field is gone, nothing is dropped. A field that is itself a struct with parts taken was taken into a local first, which is tracked the same way.
- A value taken apart (`dissolve`, which the erasure makes a peek of cleared bytes) holds nothing after it.

So every drop the pass emits runs on a whole value. Native code clears nothing that is moved out (a `Move`, a `TakeField`, a `dissolve`, `Box::unbox` and the cast that unboxes), and a drop function calls the type's drop without testing the value first. Clearing remains only where it is the value: `Uninit::empty` is the words cleared.

**A value with a drop is not taken apart, except whole.** A `match` that binds an owning field of it would move the field out and leave the rest, which its drop would then be given. Following Rust (E0509), `MirMoves` refuses to move a field that is not Copy out of a value whose type has a drop, at any depth of the place (`o.w.v` when `w` has a drop, `t.0.xs`, a field of a match binding, a field read through a Box): `cannot move v.xs out of a value of V, whose drop is given the whole value`. The way out is to take that value apart (`V { ... } = v;`, also of `Box::unbox(b)`), level by level; a field that is a permission has a message of its own. The ownership pass takes a field of such a value only in the reads that take it apart (`takesField`); a field it reads otherwise is a `Peek`, looked at in place also through a part taken out of another value, or else a `CopyOf`. So a value with a drop is always dropped whole.

**A look at a value with a drop is made in place, never copied (decision 6).** A local given a part that is not Copy (`h = g.h`) looks at it: `MirMoves` takes every such assignment as a look, whether or not the ownership pass later takes the part out, because whether it can be taken depends on what the program does with `g` afterwards. When a copy of that part would copy a value with a drop bitwise (it holds, through fields, variants and the elements of a list, a Box, an array or an address, at any depth, a struct or an enum with an `impl Drop` and no `Clone` of its own), the ownership pass always peeks it, for its whole live range, across blocks and loops; a part whose type has a `Clone` is copied by that `Clone`, as before. A type with type arguments has a `Clone` of its own only for an instance none of whose type arguments is such a value: `impl<T: Clone> Clone for V<T>` gives `V<Int>` one and not `V<H>`, whose `T` has none. A view taken through a reference (`r = &o; v = (*r).x;`, or `v = *r` for the result of a call `from` an argument) is a view of what the reference is to, for as long as the view is used, whether or not the reference still is. `MirMoves` makes the peek safe: while such a view is live, what it looks at may be read and lent for reading, but not given another value (`g is given another value here while h still looks at g.h, which holds a value with a drop and cannot be copied`), moved (`o.g is moved here while h still looks at o.g.h`, as `o = O { n: 2, ..o }` does), lent for updating, or changed through a reference; and the view is the only value its local is given, a parameter included (`h looks at g.h, which holds a value with a drop, and is given a value elsewhere too`). A part of a value whose rest is still looked at is not moved out either; taking the value apart is the way to split it. So a program that takes a part, changes the owner and then uses the part is refused even where master took the part out and ran it: `x = p.a; p = P { a: H::new(), b: H::new() }; return eat(x) + p.b.sz();` and `a = t.0; t = (H::new(), 2); return eat(a) + t.1;` (`p is given another value here while x still looks at p.a, which holds a value with a drop and cannot be copied: use x before that, or take the value apart`). Using `x` before `p` changes (`n = eat(x); p = ...;`), or taking `p` apart (`P { a: x, b: b } = p;`), is accepted.

The ownership pass applies the same rule again at the types native code is made of, and refuses a program it would otherwise make unsafe: a peeked view of such a part whose owner changes while the view is live (`in f[...], block 4: w is given another value while v still looks at a part of it that holds a value with a drop and cannot be copied`), and any copy of such a value (`... would be a copy of a value with a drop that has no Clone of its own`). The two read one rule (`MirMoves.holdsDrop`, `holdsOwnDrop` in `lib/mir/ownership/common.tersus`). `MirMoves` takes a type parameter not to hold such a value, since taking it to would refuse a variadic function that reads the elements of its pack into one name, so the copy of a generic function for such a type is refused by the pass alone. A disagreement between the two is a refusal, never a value freed twice.

**Copying.** `Clone` and `Copy` exist already, as traits with no functions that a type says it has (`impl Clone for T { };`): `clone(x)` is the structural copy, the MIR's `Clone`, and a value that is not Copy is moved. A type with a drop is not Copy, and it is Clone only if it says so, and a structural `impl Clone` for a type with a `Drop` is refused (the copy would be bitwise, and freed twice), so `x was moved` (the check of `MirMoves`) is what a second use of an affine value already is. What this step adds is a `Clone` with a body of its own, for a type whose copy is more than its fields (the trait then has a function, where `Clone` has none now, so the prelude's trait and the check of the impl change, and `clone(x)` on such a type becomes a call):

```tersus
impl Clone for Counted { fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }] { ... }; };
```

`clone(x)` is then an ordinary `Call` in the MIR, so a refcount can be written. The runtime's deep copy never copies an affine value bitwise (it would be freed twice): the descriptor of a type with such an impl names that function, and `tersus_clone` calls it.

### Containers (the reason step 25 comes first)

`StdList<T>` is a `Box<Array<T>>` and a length. A push into a full list makes `Array::boxed(2n + 4, x)`, which **copies `x` into every slot** (the slack), and `pop` leaves the popped element in the array, to be written over or freed with it. Both are wrong for a value with a drop: the slack would hold clones that run the drop, and the popped element would be dropped late or twice. So the first cut refuses `List<T>`, `Array<T, N>`, `Array::boxed` and `Vec<T>` of a type with a `Drop` or a linear type, with a message that names the type and the container. A `Box<T>`, a struct field and an enum payload are fine: they hold exactly one value or none.

Lists of such values come with raw pointers (Part 3 and `POINTERS.md`): the slack is slots that hold nothing, and the list's own `Drop` drops elements `0..len` and frees the block.

### Implementation

1. Checker: `Drop` in the prelude (`Clone` is there already), `impl Drop for T` allowed for a struct or enum, one per type, a `~` drop refused, `impl Copy` refused for a type with a drop; `Program.progDrops` (and a table of the types with a `Clone` of their own). A `CopyDef`-like statement carries each to the lowering, as `CopyDef` does for Copy.
2. The ownership pass: `needsDrop` is true for a type with a drop, whatever its fields; locals are dropped in reverse. Compiler-inserted implicit copies are forbidden: every non-`Copy` read-only view is `Peek`ed in place with undisturbed owners enforced uniformly by `MirMoves` and `ownership`, and any fallback that would require an implicit copy is a hard ownership error.
3. `LlvmRuntime`: the descriptor gets `dropfn` (and `clonefn`); `tersus_drop` calls `dropfn(slot)` on a live value before the fields; the flag word counts in `words`.
4. Emitter and seed, in step: `slotsOf` adds the flag, `MakeData` stores 1, the descriptor has the new fields, `MirData` writes `progDrops`, and the bootstrap seed (`bootstrap/tersus.sha256`) is regenerated. (This is the main cost of the layout change; keeping the new behaviour in the descriptor and the runtime rather than in new MIR statements keeps it to this.)
5. `MirEval`: `Move` leaves a moved-from marker, `Drop` runs the user drop for a live value and then the fields. `Cli.eval` runs the owned MIR whenever the program has an `impl Drop` (and everywhere, once nothing depends on `eval` being cheap), so the reference semantics of a drop live in one place.
6. `TestOwnership`'s model of the heap learns the same, and a program of the tests writes a byte in each drop, so that order is compared between `eval` and the executable.

## Part 2: linear and affine checking (step 27)

A linear value must be consumed on every path, and a value that cannot be copied must not be used after it is moved. Both are one analysis of the MIR, written next to the ownership pass and sharing its notion of what an operand does (`roles`: `Read` or `Consume`). **The module is `MirMoves`, which exists** (`Linear.hs` is the Fourier-Motzkin solver of the proof engine, hence the name).

### Syntax

```tersus
linear struct File { fd: Int, open: Bool };
linear enum Opened { Ok { file: File }, Failed { code: Int } };
```

`linear` is a reserved word before `struct` or `enum`. Nothing else in the language changes: there are no new operators and no annotations on `let`, since the kind belongs to the type.

### What uses a value

| Operand | Effect on a local of a linear or affine type |
|---|---|
| reads it: `==`, `size`, `x.f`, `x is V`, a `&T` argument, a ghost statement | none |
| takes it: `y = x`, a by-value argument, a struct or enum made from it, `return x`, `Box::new(x)` | the local is moved |
| takes a part: a `match` arm that binds a field, `Box::unbox` | that part is moved |

A ghost mention (`affirm`, `define`, a contract) is never a use. The validator's locals are immutable, so a fact about a moved value is still a fact about that value: `x2 = close(x);` followed by `affirm x.fd = 3;` is sound and needs no new rule. (The roadmap expects the validator to learn that a linear value is used once; it does not need to.)

### The analysis

A forward dataflow over the basic blocks. For each local of a linear or affine type it keeps the **obligations**: the set of `(variant, field)` pairs that still hold a linear value, starting full at the assignment that gives the local its value (a struct has one variant).

- A move of the whole local clears all its obligations; a move of a field clears that one.
- `x is V` on a `SwitchBool` edge prunes the obligations of the other variants on the true edge and those of `V` on the false edge, the way the validator already adds the condition to a path. This is what lets a `match` consume an enum in each arm by taking only what that variant holds, and an arm of `Opened::Failed` owes nothing.
- A block that joins paths takes the union of their obligations.
- A use of a local whose obligations are empty, or of a part already moved, is `x was moved` (an affine value too: there is no `Clone` to fall back on).
- Assigning to a local that still has obligations is `x is linear and is overwritten`.
- At each `Return` (and at the end of `main`) a linear local with obligations left is `x is linear and is not used`. An affine local with some is fine: the drop of Part 1 takes it, or the flag says it was moved.
- A `Call` whose result is a linear value and is not used (the `$call` assignment of a call written as a statement) is `the result of f is linear and is not used`.

A loop needs no rule of its own. The join at the header gives `x was moved` for a value of the loop that a body moves and the next iteration uses (obligations empty at the back edge, full at the entry), and a body that rebuilds it (`f = write(f, b);` moves `f` into the call and assigns the result) is fine. A `~` function may leave a linear value, since it never reaches a `Return` that way: that falls out of the dataflow and is not a special case.

`MirMoves` already runs on the lowered MIR **before validation**, from `MirMoves.finishLowered` (not on the monomorphized MIR). A function with bounds (`<T: Clone>`, `<T: Copy>`) is made for each type it is called with, so it is checked for those types. An unbounded type parameter is taken to be Clone and not Copy, and not checked against what it is given, so `fn dup<T>(x: T)` would be accepted for `T = File`: a `File` is not Clone, so `clone(x)` there is a hole until type parameters can say what they need (step 24), or until the check also runs on the instances that native code is made of. Linear and affine types make that hole matter, so closing it comes before they are allowed in generic code (refuse them as arguments of an unbounded type parameter until then).

Errors name the function, the line and column of the statement, and the variable, as `MirMoves` does now (`in close, line 9:5: file is linear and is not used`). The check does not distinguish a move that happens on some paths from one on all of them in its messages; the linear rule needs that difference (it is the union of obligations at a join).

### Consuming a linear value

A linear struct with only plain fields has no function that ends it, so the language has to give one: **taking it apart is consuming it.** A struct can already be matched as the only variant of its type:

```tersus
fn close(f: File) -> Int [{ affirm f.open; }] [{ }] {
    match f { File { fd: fd } => { return closeFd(fd); } };
};
```

A linear field in the pattern is moved into the arm and must itself be consumed. Plain fields are dropped with the rest. A function with a `linear` parameter is a consumer by that alone; the body decides how.

### Typestate through contracts

The renaming that functions already give (`f2 = write(f, b)`) is what makes linear values useful to a program that proves things. The type holds the state, the contract states the protocol, and the linear check says the old state cannot be used again:

```tersus
linear struct Conn { fd: Int, open: Bool };

fn send(c: Conn, b: Byte) -> Conn [{ affirm c.open; }] [{ affirm return.open; }] { ... };
fn shut(c: Conn) -> Conn [{ affirm c.open; }] [{ affirm !return.open; }] { ... };
```

`send(shut(c), b)` fails to validate (`Could not prove: c.open`), and `shut(c); send(c, b);` fails the linear check. Neither needed a new proof rule.

### Containers and generics

`List<File>` and `Array<File, N>` are refused until a list can give an element back (`get` clones, and `pop` forgets the element; there is no `take`). With raw pointers (`POINTERS.md`: `Addr::take`, or `replace` on slots of `Uninit<T>`) the library list gets consuming operations and the restriction goes. `Box<File>`, fields and payloads work now (`Box::unbox` consumes).

### What this does not give

There are no fields hidden from other code, so any code can destructure a `File` and discard its parts. Linear types guard against forgetting by accident, and a program that matches on someone's linear struct is doing it in the open. Making the guarantee a boundary needs private fields or opaque types, which is a separate step (the invariant of a struct is already safe against code that builds the struct by hand, because the validator checks it at each `MakeData`; there is no equivalent for a protocol that code outside is not allowed to bypass).

## Part 3: raw pointers (step 25)

Raw pointers have a design of their own, `POINTERS.md`, which replaces the sketch that was here (a linear `Ptr<T>` that held its contents as an array). The question this section answered, how the validator sees memory, has the same answer in a different shape: an address `Addr<T>` is a runtime word that can be aliased, and the permission to the memory, `Block<T>`, is a ghost linear value whose contents are ghost arrays, so a write is `set` and the facts about arrays carry over without a heap model. What Part 1 and Part 2 need of it:

- **Lists of values with drops or linear values** are built on a block whose slots can be empty: the slack holds nothing, `take` moves an element out, and the list's `Drop` drops slots `0..len` (`Addr::dropRange`) and frees the block. `Uninit<T>` and `replace` give the same without addresses.
- **A permission is linear**, so linear checking (Part 2) comes before pointers, and a struct that holds one is linear until it has a `Drop`.
- **A `drop` that frees a permission** has to consume it, which a lent `self: &Self` cannot: that is Decision 1 of `POINTERS.md`, decided with step 26.

## Order of work

0. **Done: explicit copies.** `Clone`, `Copy`, `clone`, `MirMoves` (moves, views, lent parameters) and positions.
1. **Linear checking.** Extend `MirMoves` with the obligations, `linear struct` and `enum`, the refusal of a linear element in a list and of a linear type for an unbounded type parameter, the examples `examples/linear_file.tersus` and `examples/typestate.tersus`, tests of each error and of a program that passes. No emitter change, no runtime change, and the value is real already (a handle that cannot be forgotten).
2. **Drops.** `Drop` in the prelude, `progDrops`, the flag word, the descriptor and runtime change, the same change in both emitters, `MirEval` and the heap model, tests that compare the order of effects between `eval` and the executable, and a check under valgrind that nothing is dropped twice.
3. **`Clone` with a body of its own**, for types with a drop that can be copied.
4. **Raw pointers** (`POINTERS.md`, which has its own order: tuples, ghost values and layout in bytes come first), then lists of values with drops and linear values, then `Box` and lists written in Tersus (steps 29 and 30).

## Decisions to make

1. **The flag word, or flags as locals.** Decided: flags as locals (see "Moved-from values"). A part of a value with a drop is never moved out except by taking the value apart, so no value nested in another needs a flag of its own.
2. **Drops at the end of the function, or at the last use.** The end of the function is predictable (a file stays open to the end of its function) and is what the pass does now. The last use closes sooner and puts the order of effects at the mercy of liveness.
3. **`eval` runs the owned MIR.** Required for the reference interpreter to run drops. It is a change in what `eval` costs and in what it is the oracle for.
4. **Linear types before drops.** The first step needs no runtime work at all and the guarantee does not depend on the second.
5. **The hole for unbounded type parameters** (above): refuse linear and affine arguments until bounds exist, or check the instances native code is made of. It was a choice to take type parameters as Clone for the explicit-copies change; it is the first thing this plan has to revisit.
6. **Whether a `for` loop and a `match` may keep reading a value that has a drop.** Decided: they may, in place. A view of a value that holds one with a drop is never copied, and `MirMoves` refuses to change what it looks at while it is live (see "A look at a value with a drop is made in place").

## Known gaps (pre-existing on master)

These shapes are refused, or were wrong on master and are refused now; none is miscompiled.

- **A tree walk over nodes that hold a value with a drop.** `while t is T::Node { t = (t as T::Node).l; }` where a node holds such a value (`enum T { Leaf, Node { l: Box<T>, h: H } }`) double-freed on master. It is refused now: `t looks at t.l, which holds a value with a drop, and is given a value elsewhere too`, because the field read is a look and `t` already has a value. Over a tree whose nodes hold no such value the walk is supported, and the pass takes `l` out before it plans the drop of the rest. The workaround is to take each node apart with a `match` (`match Box::unbox(t) { T::Node { l: l, h: h } => { ...; t = l; }, T::Leaf => { ... } }`), or to recurse with one.
- **Take, reassign, consume in a loop.** `c = s.h; s = S { h: H::new(), n: i }; t = t + eat(c);` in a loop body is refused on both builds (`c (s.h) was moved at line ... and cannot be used again`, and now also `s is given another value here while c still looks at s.h`). Taking `s` apart in the body, `S { h: c, n: k } = s;`, is the way to write it.
- **Take, reassign, then read the same field.** `x = p.a; p = P { a: H::new(), b: H::new() }; return eat(x) + p.a.sz();` is refused on both builds with a confusing message that names one position twice (`x (p.a) was moved at line 1:1444 and cannot be used again`), because the move check takes the second `p.a` as the place `x` was moved from. Taking `p` apart first avoids it.

**Limitations of the two checks.** These come from checking the rule in two places, not from master; none lets a program free a value twice.

- **Some refusals happen only when native code is made.** `MirMoves` checks a generic body before copies exist and takes a type parameter not to hold a value with a drop, so a function such as `fn f<T: Sz>(w: W<T>, w2: W<T>) -> Int { v = w.x; w = w2; return v.sz(); }` passes `check` and `eval`, and its copy for a type with a drop is refused by the ownership pass only at `build`, `run` or `llvm`. The same holds when `MirMoves`, which reads a type's `Clone` impl by its base name, takes an instance to have a `Clone` that the pass, which looks for the exact instance's clone, does not find.
- **Those late refusals name MIR, not source.** The ownership pass runs after positions are stripped, so its messages give the function copy and the block (`in f[H], block 4: w is given another value while v still looks at …`), not a line.

## Dynamic Box Drops (`DynBox<trait I>`)

`DynBox<trait I>` (`std::dyn::dyn`) is an ordinary non-`Copy` `Drop` struct holding `{ data: Addr<Byte>, table: &'static VTable<I>, ghost owner: OwnedWitness<VTable<I>> }`. Its linear ghost witness `OwnedWitness<V>` is consumed exactly once by `intrinsic::dynDropOwned(self.data, self.table, self.owner)` inside `impl<trait I> Drop for DynBox<I>` (or by `intrinsic::dynUpcastOwned` when dissolving a `DynBox<Sub>` into `DynBox<Sup>`). Each synthesized `VTable<I>` carries `pub drop_fn: fn(Addr<Byte>) -> Int` pointing to a verified monomorphic adapter `$dyn_drop$<unit>$<T>(a: Addr<T>, k: Block<T, System>) -> Int` that invokes `Addr::free(a, Addr::dropValue(a, 0, k))` (running nested `Drop` destructors and freeing `System` memory, including zero-sized payloads). `mir/encode/checks.tersus` forbids direct reads/escapes of `drop_fn` and adds indirect termination edges from `dynDropOwned` to every `drop_fn` target for that `VTable<I>` so cycles through `DynBox` destructors are rejected.
