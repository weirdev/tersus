# References and borrowing (design plan)

> Source stages 1 to 5 are implemented; stage 6 (concurrency) has begun with threads that share nothing (`lib/thread.tersus`: the closure and the result of a thread hold no reference); transfer and sharing rules beyond that are still design. Native validation supports the reference layouts described below and refuses unresolved mutation targets or unsupported layouts. Unsized references remain unsupported natively.
> What is in the language is in `LANGUAGE.md` (Lent parameters, References,
> Updating through a reference); what is below is the rationale, the core
> rules, and the plan for what is left. This complements `POINTERS.md`,
> `DROPS.md` and `ALLOCATORS.md`.

## Recommendation

Use **scoped access capabilities** as the core: shared read access or exclusive
update access to a place, with compiler-inferred validity intervals. Keep ordinary
values immutable in the proof model. An update produces a new logical value,
even when native code changes the same storage. Add explicit, checked mechanisms
for shared mutable structures rather than weakening ordinary references.

This retains Rust's useful default, shared reads or an exclusive writer, without
requiring Rust's lifetime syntax, reference operators, trait names or pinning API.
The important extension for Tersus is that borrowing must protect proofs as well
as memory. Validate the proposed syntax against representative programs and their
diagnostics in a small model before implementing it.

## Safety contract

For code without trusted assumptions, including calls through safe library APIs:

- Every read accesses live, initialized, correctly typed, aligned, in-bounds
  storage. No dangling reference, invalid discriminant or use after move.
- Every update has authority over the affected storage. Overlapping accesses
  cannot invalidate a reference or violate its read/update permissions.
- Ownership is not duplicated; cleanup cannot double-free. Replacement handles
  the old value and its destructor correctly. Ordinary ownership is affine;
  mandatory resource discharge is the stronger, separate linear feature.
- Concurrent conflicting non-atomic accesses are impossible. This includes
  aliases hidden inside containers, closures and user abstractions.
- Facts about a previous value cannot be used as facts about updated storage.
  Library invariants hold whenever a caller can observe the value.
- Compiler transformations, library lowering and native alias annotations
  preserve these properties.

This is a goal of at least safe Rust's memory and data-race guarantees, not a
claim of full equivalence before a model and implementation exist. Rust does
not generally prevent leaks, deadlocks, logical races or arbitrary incorrect
contracts. Tersus's proof checks and linear obligations can provide more.
`assume`, axioms and foreign contracts remain explicit trust boundaries; a
reference API must not introduce a hidden escape from them.

## Reference-write implementation

`lib/mir/ownership/refwrites.tersus` performs native reference-write
expansion through `MirHousekeeping.expandRefWrites`. It runs after ghost erasure
and before list lowering or monomorphization: symbolic types and sizes, generic
struct templates and function metadata must still be present. Reference-typed
roots, `&mut`-parameter writes, and direct field/tuple mutations on owned locals
with concrete non-reference targets stay `AssignRef` for the emitter so only the
overwritten owning field is dropped and sibling fields are never cloned. A borrow through `*expression` first
loads the reference word produced by that expression; a reference field's
pointer slot is not the place its pointee occupies. Value-root writes that must
expand (for example reference-typed or type-parameter fields, including through
`Box`) reconstruct logical fields and sequence elements using the accumulated
temporary declarations and all fields of the selected enum variant, so nested
sequence element types and unwritten sibling fields survive. `MirLists` lowers
right-hand expressions and renames selectors on retained reference writes
(including tuple-index steps); `MirMono` substitutes their indices and concrete
constructor names. The Haskell host returns explicit errors and restores proof
metadata using numbered ghost identities (see `MIR.md`).

## Native held-reference validation

A holder with one stable mutable scalar reference leaf can expose fresh
validation-only pointee postvalues at a call. Fixed variants, owned nesting and
concrete finite List/Box member paths are supported. The holder's storage
permission, declared parameter modes and `old` authority do not change.
Precise postvalues come from verified declared output contracts, not the
callee's final body values. Origin-only readonly results use fresh typed values
whose invariants are checked before assumptions; `from` bounds do not establish
pointer identity.

Pointee writes check affected owner and dependent-holder invariants before
replacing current values. Loop inference refreshes changed holders and aliases
consistently. Private fields remain frozen only when complete direct and call
write coverage leaves them untouched; unknown coverage prevents freezing.
Entry snapshots remain immutable and backedges target a separate proof header.
Unknown aggregate/index mutation paths, unsupported multi-leaf layouts and
unsized references are refused rather than assigned guessed targets.

## Starting point and alpha migration

`LANGUAGE.md` documents `&T` only on parameters, read-only views, explicit clones
and value semantics. `MirMoves` follows projected places; the ownership pass
(`lib/mir/ownership/`) copies a disturbed read-only view to preserve its
old value. The validator reasons
about immutable terms, not a mutable heap. These are foundations, not already a
general borrow checker.

Tersus is in alpha: compatibility is not a design constraint. Replace today's
parameter-only lending with the uniform `&T`/`&mut T` syntax below and migrate
callers, libraries, examples and tests. Do not retain a second spelling merely for compatibility.
Value expressions and references should still have clearly different meanings:
a reference cannot silently become a snapshot clone to resolve a conflict.
(Resolved: disturbed views are rejected uniformly for all non-`Copy` types in `MirMoves` and `viewErrors`, with no disturbed-view copying.)

## Proposed syntax

Use `&T` for shared references and `&mut T` for exclusive references, with
explicit borrowing at call sites. Keep `*` for dereferencing: it is compact, composes with field access and does not reserve
a field name such as `value`. All snippets in this section are proposed syntax,
including indexed places, result origins and contract extensions.

| Form | Meaning |
|---|---|
| `&T` | Shared read reference to a `T` |
| `&mut T` | Exclusive update reference to a `T` |
| `&place` | Borrow a place for reading |
| `&mut place` | Borrow a place for updating |
| `*r` | The place accessed through reference `r` |
| `&T from input` | Result borrows from the named input |
| `&T from (a, b)` | Result may borrow from either input; both constrain validity |
| `writes(x.field)` | Upper bound on the storage a function may update |
| `old(expression)` | Entry-state logical snapshot, usable only in contracts/proofs |

`&` and `&mut` introduce references in type and expression positions; `mut`
is a keyword. They bind to a type or place; parentheses resolve composition.
A place is a local, `*reference`, a field place, or an indexed place supported by
its container. `(*r).field` and `(*r)[i]` require explicit dereferencing; no implicit
reference dereference or borrow is part of this proposal. An arbitrary function
result is not a place. First bind it to a local if it needs borrowing.
Indexing requires a bounds proof and a container access contract; it is not a
new way to bypass `get`'s safety checks or encapsulated invariants.

### Parameters, locals and updates

```tersus
fn count(xs: &List<Int>) -> Int {
    return size(*xs);
};

fn increment(n: &mut Int) -> Int
    writes(n)
    [{ affirm *n < 9223372036854775807; }]
    [{ affirm *n = old(*n) + 1; affirm return = *n; }]
{
    *n = *n + 1;
    return *n;
};

n = 4;
r: &Int = &n;
a = *r;                         // Int is Copy; a is an independent value
increment(&mut n);             // allowed: r has no later use
// affirm *r = 5;                // adding this would make the call conflict
```

The postcondition uses Tersus's existing `return` result name. The input condition
prevents signed integer overflow. Calls below assume the same bound has been
established for each incremented field. The existing `[{ ... }]` pre/post blocks
stay; `writes(...)` is a proposed signature clause
before them. `writes(n)` names the referent reached through parameter `n`, not
the local binding containing the reference. Footprints may name fields and
indexed ranges using the same place grammar. In the first implementation,
support whole referents and fields; defer range notation until range access lands.

Without `writes`, every update parameter grants a whole-referent write footprint;
read parameters grant none. An explicit footprint narrows that default. Footprints
include nested calls and forbid writes outside the declared places. Future
shared-mutation effects need additional contracts; `writes` alone does not make
shared mutation valid. A footprint describes possible writes, not a postcondition
that they occurred, and does not reduce the exclusive loan of a whole-root
`&mut` argument. Borrow a field instead when the caller needs disjoint access.

`*r = value` replaces the referent and disposes of its previous value according
to normal drop rules. Evaluate the new value before replacement. Reading a
non-Copy referent is an observation, not an implicit move or clone; a consuming
context requires `clone(&*r)` or a replacement operation. Propose
`replace(&mut place, value)` to return the old owned value while installing
the new one, leaving the place initialized. It consumes neither the owner nor
an enclosing update capability.

### Reborrowing and disjoint access

```tersus
r = &mut point;
x = &mut (*r).x;
y = &mut (*r).y;               // disjoint fields
increment(&mut *x);            // temporary update reborrow
increment(&mut *y);
// r can be used again after the final uses of x and y
s = &*r;                     // read reborrow; freezes overlapping updates
observe(&*s);                // observe takes &Point
```

Deriving a child loan through a parent is permitted for a disjoint place even
while another child is live. The parent cannot otherwise access the borrowed
portion. `&mut *r` reborrows rather than moves `r`. An incoming update parameter
can be forwarded as `g(&mut *r)` or `g(r)`. For `g(r)`, the checker emits a
reborrow; it does not transfer the incoming permission. An owned place still
needs an explicit `&mut` borrow. Giving a reference parameter to a read
parameter, bare or as `&*r`, is accepted unless another argument borrows an
overlapping place for updating. Call arguments stay borrowed throughout the
call. A read reference can be copied;
an update reference cannot implement Copy or Clone. Reassigning the reference
binding changes its target, whereas assigning through `*r` changes its referent.
Ordinary access ends at the last dependent use, including uses stored elsewhere;
no explicit end-loan statement is needed initially.

### Returning and storing references

```tersus
fn first<T>(xs: &List<T>) -> &T from xs
    [{ affirm size(*xs) > 0; }]
    [{ }]
{
    return &(*xs)[0];
};

fn choose(flag: Bool, a: &Int, b: &Int)
    -> &Int from (a, b)
{
    if flag { return a; } else { return b; };
};

struct Window<T> { first: &T, last: &T };

fn ends<T>(xs: &List<T>) -> Window<T> from xs
    [{ affirm size(*xs) > 0; }]
    [{ }]
{
    return Window {
        first: &(*xs)[0],
        last: &(*xs)[size(*xs) - 1]
    };
};
```

`from` names parameter bindings, not allocator regions or numeric addresses.
It bounds all references nested in the result, including a reference's referent;
`Window<T> from xs` conservatively gives all its reference fields the same bound.
Local aggregate origins are inferred from their field values. Different field
origins can initially use a conservative union; a per-field public notation is
future work. A caller cannot return or store a result beyond any bound it carries.
Returning a shortened update reborrow follows the same rule using `&mut T`.
A source annotation never grants stronger access than the source supplies.

When exactly one reference parameter exists, omission of `from` infers that
source for a result containing references. With multiple reference parameters,
require `from` explicitly, even if the body happens to select only one. With no
reference input, borrowing a local cannot produce an escaping reference.
Function types carry the same relationships, using named parameters, for example
`fn(xs: &List<Int>) -> &Int from xs`. Implementations of a trait function
must satisfy its declared origin and footprint bounds.

This avoids lifetime variables for these cases, but is intentionally conservative.
It does not yet express independent field lifetimes, higher-rank callbacks,
static references or all nested-reference coercions. Reject unsupported cases;
add notation only with an accompanying sound rule.

### Why this spelling

`&` and `&mut` are compact, familiar and extend today's `&T` spelling uniformly.
`mut` grants exclusive access with permission to update; mutation is not required.
The explicit expressions make borrowing visible at the call and distinguish a
reference from an owned argument. They replace implicit parameter lending.
`from` states the input/result relationship without introducing a named lifetime
for common cases. A dot call may borrow its receiver as the signature declares;
ordinary calls still lend `&T` arguments for reading (see Delivery plan). These
spellings do not commit Tersus to Rust's other design choices.

## Core rules

Describe a reference internally by its target place, permission and validity
interval. A place includes an owning root and field, element, range or dereference
projections. Allocation identity must survive address reuse; a numeric address
alone is not a target identity.

| Access | May coexist on overlapping storage | Owner while access is live |
|---|---|---|
| Read | Other reads | May read, cannot update, move, replace or drop target |
| Update | No independent read or update | Cannot access overlapping storage except through the capability |

Reference bindings and permission to modify the referent are separate concepts.
Reassigning a binding does not grant update permission.

Read capabilities may be duplicated within their validity interval. Update
capabilities cannot be duplicated; they may move or be temporarily reborrowed.
A reborrow suspends the conflicting parent permission until all child uses end.
Deriving read access from update access freezes updates for that interval.
Distinct fields may be updated separately. Unknown indexes overlap by default;
proved unequal indexes or a checked range-splitting operation can establish
disjointness. User assertions alone cannot mint permissions.

Use control-flow-sensitive last-use analysis, including uses through returned
references and aggregates. At joins, conservatively retain possible outstanding
loans; loops require a fixed point. Moving an inline owner invalidates its address
and is forbidden while borrowed. A borrow given to a call (or used by the
operation that makes an aggregate) is live while the call or operation runs,
even when that is its last use, so the same call cannot move the borrowed place,
an owner that holds it, or a part of it: `f(s, &s.xs)` is refused. A heap owner may eventually move without
moving its allocation, but start with the conservative restriction.

Borrowing an element prevents container operations that can relocate, remove or
invalidate it. Disjoint element writes may be allowed; growing the container
requires whole-container authority. Taking a non-Copy value through a reference
needs a checked replacement or an explicit empty-slot protocol, not an ordinary
read. Cleanup runs only after dependent loans end, on every exit path.

## Function boundaries and escaping references

Published signatures must say which inputs a result may borrow from and which
places may change. Infer local intervals; infer a result origin only when
unambiguous. Multiple possible sources require an explicit relationship, not
guessing from the body at each call. A result can depend on several inputs.
Intervals express outlives constraints; they need not be written as Rust lifetimes.

Start with nonescaping parameter access, then locals and returned references,
then reference fields and closure captures. A returned reference cannot depend
on a temporary or callee-local owner. An aggregate containing references carries
their constraints through moves and drops. Generic substitution, function values
and trait implementations preserve access, result-origin and effect contracts.
Do not implicitly make an update capability covariant in its stored type;
initially use invariant reference types and add coercions only with a sound rule.
Support call-scoped callback borrowing before more general higher-rank contracts.

Status: the move check enforces the boundary without new syntax. A function may
not store a value that can hold a reference into storage its caller gave it (through
an update parameter, `self`, or any reference a parameter holds), whatever the
reference is to; it returns a holder it fills instead. A call of a function whose
body is checked at the call's types therefore leaves the caller's holders as they
were. A call that may run a generic body, a bound's impl or a function value is
taken as a store of every place its arguments lend or hold into every holder they
reach through update references: refused into a holder of the caller's, a union of
loans into one of the function's own. This is stricter than Rust for concrete
holders (an in-place swap of a holder's own references is refused) and merges every
region of a generic call into one; a `from` clause for update parameters would lift
the first when a program needs it.

Allocator provenance and borrow validity are different constraints. A reference
cannot outlive its allocation region. `ALLOCATORS.md`'s region erasure for reads
must be revisited for escaping references and updates: an update cannot install
arena-owned data in a longer-lived owner. A clone still chooses a destination
allocator; a borrow does not extend an allocation's life.

## Mutation in the proof model

An update capability carries the current logical version of its target. Updating
a field builds a fresh enclosing value, with frame facts for unaffected fields.
At capability return, the caller's owning root receives that version. The old
iota still denotes the old value, never the current contents of its storage.

For example, if a caller proves `size(xs) = 3` and an update call appends an
element, the old fact remains about `xs_before`. A post-call assertion about
`xs` uses `xs_after`, whose size comes from the append contract. It must not
inherit size 3. Facts about a disjoint owner survive unchanged.

Contracts for update parameters relate entry and exit snapshots and state their
write footprint. Callee validation uses those same contracts. With no stronger
postcondition, forget knowledge of the written portion and retain only type and
restored invariant facts. Two disjoint field updates reconstruct one root version;
do not independently overwrite each other's changes. Loop invariants refer to
the current versions and must be re-established after updates.

Snapshots are logical values, not an implicit deep copy or an owning handle.
Ghost snapshots cannot keep storage alive, mint an owner, or become executable
references. Define which operations may observe them before exposing snapshots.
Invariant-bearing abstractions control field access: temporary invariant breaks
are permitted only inside exclusive encapsulated operations that restore them
before callbacks, reentrant access or return can expose the value.

## Worked examples (stage 1, decided)

The proof-model sentences above have answers, as of the code after stage 3.
All four programs are accepted or rejected exactly as stated (they are the
shape of the `TestBorrow` cases, not new promises).

A loan carried around a loop:

```tersus
x = 1;
total = 0;
i = 0;
while i < 3 [{ affirm total >= 0; affirm x = 1; }] shrinks 3 - i {
    r = &x;
    total = total + *r;
    i = i + 1;
};
```

Accepted. The loan starts and has its last use inside each iteration, so no
loan is live at the loop head and `x` needs nothing there. What the loop head
keeps is the invariant plus facts of the version of each value that arrives
from every path: here `x` has one version (nothing assigns it), so `x = 1`
is carried by the invariant; a value updated in the body arrives as a new
version and pre-loop facts about it are not live at the head.

A loan live across a one-sided join, borrow only in one branch:

```tersus
x = 7;
a = 0;
r = &x;
if c { a = *r; } else { a = 0; };
x = 9;          // accepted: the last use of r is in the branch
return a;
```

Accepted, and the variant that adds `return *r + a;` after `x = 9;` is
rejected (`x cannot be assigned while it is borrowed by r`). At the join a
loan is kept while a last use may still be ahead on any path; the position
of the last use decides, not which branch was taken.

An update at a loop head:

```tersus
fn inc(n: &mut Int) -> Int [{ }] [{ affirm *n = old(*n) + 1; }] { *n = *n + 1; return *n; };
x = 0;
while x < 3 [{ affirm x >= 0; affirm x <= 3; }] shrinks 3 - x {
    y = inc(&mut x);
};
affirm x = 3;   // proved: the contract applies per iteration, the exit test gives the rest
```

Accepted. An `affirm x = 0;` written after the `inc(&mut x);` inside the
loop instead is rejected (`Could not prove: x = 0`): the call gives `x` a new
version, and what was proved of the old version is a fact about `old(x)`,
not about `x`.

## Alternatives and shared mutation

### Owning references: possible later extension

Rust's open [owning-reference RFC #4000](https://github.com/rust-lang/rfcs/pull/4000)
proposes `&own T`: ownership of a value in storage whose allocation remains
controlled elsewhere. The value need not relocate when ownership transfers.
This differs from `&mut T`, which must leave a valid value for the lender.
An owning reference can consume its pointee without replacement and drops any
remaining owned value when dropped; it does not deallocate the backing storage.
Applications include consuming unsized values and avoiding large by-value moves.
Earlier proposals also used `&move`; this is not an alternative name for `&mut`.

For Tersus, retain `&T` and `&mut T` as the initial reference forms. Leave room
in the permission model for value ownership separate from allocation ownership,
initialization state, and address stability. An eventual owning-reference operation
would transfer the local's or slot's cleanup obligation and mark the original
place moved out once its loan ends. It must not make that place readable merely
because the reference's last use has passed. Partial consumption needs per-place
initialization and cleanup tracking; container invariants must account for holes.

This is closely related to `Block`'s filled/empty slots and `take`, but `take`
returns an ordinary owned value, whereas an owning reference can leave the value
in its original slot while transferring its ownership. A library representation
may suffice if checked projection and cleanup transfer are expressible; otherwise
this needs compiler support. Treat allocator lifetime constraints independently.
Ordinary affine ownership does not guarantee destruction if ownership may be
forgotten. A linear variant could strengthen that, but needs explicit discharge
and cancellation rules. Neither ordinary `&own` nor `&mut` alone promises pinning.
See also [The Algebra of Loans in Rust](https://nadrieril.github.io/blog/2025/12/21/the-algebra-of-loans-in-rust.html)
for the distinction between access during a loan and initialization after it.

### Shared ownership and mutation mechanisms

| Mechanism | Strength | Cost / decision |
|---|---|---|
| Scoped read/update capabilities | Static safety, predictable storage costs | Recommended default; rejects unresolved aliasing |
| Consume and return an updated value | Already fits Tersus proofs | Keep as the simplest option when references add no benefit |
| Copy on write / persistent values | Convenient snapshots and sharing | Useful library option; allocation and cloning are observable costs |
| GC or reference counting | Convenient shared ownership | Does not by itself solve races, invalidation or stale proofs |
| Runtime checked borrow guards | Supports aliases static analysis cannot resolve | Explicit API; conflicts fail safely; guards govern all exits |
| Arena handles with generations | Cycles and graph structures without stored references | Check liveness and bounds; generation reuse must not resurrect stale handles |
| Permission tokens / separation logic | Precise disjoint access to complex heaps | Integrate with `POINTERS.md`; avoid requiring manual tokens for ordinary fields |

Use runtime guards for single-thread shared mutation and synchronization guards
for cross-thread mutation. A read of shared mutable state yields a snapshot or
a reference tied to a guard. Its current-value facts cannot survive an arbitrary
call that can mutate that state. Atomics need explicit temporal semantics; atomic
access alone does not establish a multi-location invariant.

Unify reference permissions and `Block<T>` permissions so neither can bypass the
other. Creating a reference from a block temporarily lends the corresponding
permission; writes, take, free, resize and overlapping splits are blocked until
the loan ends. Ending the loan returns updated contents. Raw addresses confer
no reference permission. Define provenance, layout and foreign retention rules
before lowering reference operations to LLVM.

Before concurrency, define checked equivalents of transferability and safe
sharing, including recursively stored references and guards. Exclusive access
alone does not make every resource transferable between threads. Until then,
reject cross-thread transfers rather than claiming concurrent support.
Before suspension, specify frame stability, cancellation cleanup and loans across
suspension. A frame owning its referent is insufficient if moving the frame
invalidates an internal address. Reject self-referential movable values initially;
evaluate stable storage or handles before adopting a pinning concept.

### Owning projected views (D0d design gate)

Status: specification only. `tests/integration/sync_projection_model.py`
pins today's compiler behaviour and runs an executable model of the rule; no
compiler change implements it yet (that is D4d).

A guard that owns a read loan can be mapped to a view of part of its referent:

```text
map(Guard<'h, T>, for<'a> Fn(self, &'a T) -> &'a U) -> Guard<'h, U>   where T: 'h, U: 'h
deref(&'g Guard<'h, U>) -> &min('g, 'loan) U
```

- **Existential loan lifetime.** The projector is checked with `'a` rigid, so
  its result can only come from its argument (or a `'static` value). `map`
  then instantiates `'a` with the guard's own loan lifetime `'loan`, which
  `Guard<'h, U>` packs existentially: it outlives no named lifetime, so a view
  can leave the guard only through `deref`, whose result ends with both the
  borrow of the guard and the loan. A `'static` projection keeps the original
  release obligation. `tryMap` returning `None` drops the guard, releasing the
  loan exactly once. The projector runs exactly once.
- **Address stability.** The root must not move with the guard: a `Box<T>`
  root (moving a `Box` copies its pointer and keeps the heap address) or a
  borrowed root such as `Ref<'h, T>` or a `ReadRight`. An inline `T` is
  refused. Child allocations reached through the root (a `List` buffer, a
  nested `Box`) are frozen by the read loan and stay put.
- **Refused projections.** A callback temporary; the guard being moved by
  `map`; a capture shorter than `'a`, including one returned inside
  `Option<&U>`; a reference into the projector's own captures, which the single
  call consumes; and any `&self -> &X from self` backing that another `&self`
  method (`Cell::replace`) or a shared-invariant event can replace. A view
  rebuilt from `intrinsic::refAddr` and `Addr::fromInt` carries no loan and is
  refused.
- **Erasure.** `'loan` and ghost permissions erase. The view lowers to one
  opaque pointer with no drop glue; no `Block<U>` is minted for it, since only
  `Block::assumeRaw` could produce one for a projected sub-place.

Facts about the current compiler that the probes check:

- `for 'a: Trait<'a>` and `for<'a> Fn(...)` bounds (in `<...>` and `where`) do
  not parse: `'for' is a reserved keyword and cannot be used as a name`. The
  elaborator's quantified-bound nodes exist but have no surface syntax.
- Storing a call-local borrow of a guard next to the moved guard is refused.
  As a type error when the field's lifetime is written (`expected &'h Int, got
  &Int`), and in `MirMoves` after a rebinding cast (`g.a is borrowed in this
  expression, and g, which holds it, is moved by it too` and `the value returned
  holds a reference to g.a, which is mapRef's own`). This is the gap that loan
  packing closes.
- `intrinsic::refAddr` followed by `Addr::fromInt` checks with `No
  assumptions`, so the trusted-entry audit (D2a2) has to cover `refAddr`.
- `Ref::deref(&'g Ref<'h, T>) -> &'g T`: the result cannot be used after
  `release` and cannot be returned as `&'h T`.
- A struct of a `Box<Pair>` or `Ref<'h, Pair>` root and a `&'h Int` view lowers
  to 16 bytes, with the view as a pointer at offset 8 and drop glue only for the
  root (the ghost `CellPerm` in `Ref` takes no space).

The model's machine has real allocations, moves and loans. Every accepted
program in a bounded enumeration (projector terms up to three steps, three
root kinds, up to three follow-up operations) runs without a fault. Every
required refusal also faults when run unchecked, and switching off any one rule
lets the enumeration reach an accepted program that faults.

## Delivery plan and acceptance gates

Two decisions are made before the stages start, so they are not reopened
mid-implementation:

- **Loans live in `MirMoves`, not in a new pass.** `MirMoves` already has the
  place projections, view tracking and CFG fixpoint that loan intervals need,
  and it already treats a Drop `self` as lent. A separate `MirBorrow` pass
  would duplicate place identity and could drift from the move checker. Loan
  state is one more fact per place in `MirMoves`.
- **A dot call also lends its receiver for updating.** `x.size()` lends
  `x` for `self: &Self`; `x.bump(n)` with `self: &mut Self` borrows a
  writable `x` as in `Counter::bump(&mut x, n)`. The update borrow starts
  before the other arguments run and has the same loan and `from` rules as
  an explicit borrow. A temporary or a place reached through `&T` is not
  a writable receiver. Neither qualified calls nor other arguments of a dot
  call infer an update borrow of an owned place.

1. **Executable rules and syntax validation.** *Done (2026-10-30): the three
   worked examples are written above and behave as stated; `DROPS.md` is
   reconciled (its Part 1 `&Self` drop is superseded by the built `Self`
   form in `POINTERS.md`, Status item 9).* Model roots, projections, permissions,
   initialization, version changes and scope exit. Specify overlap and reborrow
   rules. Compare accepted and rejected examples with the safety contract above.
   Validate the proposed syntax using those examples, including ambiguous result origins.
   This stage must also produce, as worked examples rather than prose: a loan
   carried around a loop, a loan live across a join where only one branch
   borrows, and an update at a loop head — showing what the versioned proof
   state keeps and forgets in each case (the proof model section above is
   incomplete until those three examples have answers, because `forall`
   facts are already not kept where paths meet). Reconcile `DROPS.md` in this
   stage: it still describes user-defined drops as unbuilt with a `&Self`
   receiver, while `POINTERS.md` (Status, item 9) records the built form
   taking `Self`; stage 3's replacement and cleanup rules are written against
   the built form. Gate: the examples are decided, and a reader can tell for
   each whether it is accepted or rejected and why.
2. **Nonescaping read references.** *Implemented (2026-10-30), with one
   decision revised.* Generalize parameter lending and add local
   loans. Extend type checking and MIR with explicit borrow, reborrow, read and
   loan-end operations, with loan checking in `MirMoves` per the decision
   above. Value-view and clone behavior are as in `LANGUAGE.md` (References):
   reading through a reference is a view, taking the value needs `clone`.
   The migration to explicit `&` arguments at every call site was *not* done,
   deliberately: a call to a read parameter still lends by passing the value,
   as `total(xs)` always has, because the permission is in the callee's
   signature either way and the churn (every library, example and test call
   site) buys no safety. Explicitness matters when making a reference value
   (`&place`, `&mut place`) or borrowing an owned place for updating in a free
   or qualified call (`f(&mut x)`). A dot call can infer the update borrow of
   its receiver (above).
3. **Nonescaping exclusive updates.** *Implemented (2026-10-30), whole roots,
   fields and places through `get(...)` included; index/range splitting of a
   container into simultaneous loans is not (borrowing an element is one
   loan at a time).* Start with whole roots and fields, scoped
   update calls, replacement, entry/exit contracts and versioned validation.
   Gate on stale-fact rejection and correct cleanup. Then add checked disjoint
   index/range splitting. General references need not wait for raw allocation.
   Precise state: `*r = v;` and `(*r).field = v;` assign through an update
   reference; `writes(...)` bounds the footprint and `old(...)` names the
   entry snapshot in postconditions; the validator versions the caller's root
   at an update call, so a stale fact is refused and a disjoint field's facts
   are kept. The interpreter gives the caller the new value when the call
   returns (copy-in/copy-out). A function with an update *parameter* is
   still refused for native code (`run`/`build` name the gap) until native
   writeback lands, as is a function that returns a reference (below).
   A reference held by a local is native since 2026-10-31: assignment
   through one is expanded to root assignments before ownership
   (`expandRefWrites`), and the Tersus emitter has the two other rows —
   making one (`&place`) computes the address of the place (a field step
   is the field's offset in the layout, an index step walks to the
   element, whose index was fixed when the borrow was made), and reading
   through one (`*r`) loads through that address; a reference's LLVM
   type is `ptr` for both `&T` and `&mut T`. The self-hosted bridge
   (`SelfHostedMir`) gives a reference the value of its place: a write
   through one is a new version of the place its chain of borrows starts
   from; after any new version of a place, the references it follows into
   it are bound again and whatever else holds a reference to it is made
   arbitrary. A write through a reference it cannot place (read out of a
   struct, a list or a Box, or a call result no contract places) makes
   every place a reference escaped from arbitrary too.
   Lowering writes through a reborrow of a reference or of an update
   parameter as through the reborrow itself, so the move check suspends
   the parent of every reborrow while it is live, whatever made the parent:
   a borrow here, an update parameter, a read-out or a call result.
   The MIR-as-data format (`MirData`) carries `mutref`, `borrow`,
   `borrowmut`, `deref` and `assignref` rows, and
   `lib/mir/mir_reader/mir_reader.tersus` reads and prints them (it shares the
   reader with the emitter, which `TestMirEmit` keeps identical);
   `lib/mir/mir_verify/mir_verify.tersus` does not model references yet.

   **Checkpoint after stage 3.** Stages 1 to 3 are self-contained and are
   where most of the value is (no copies for reads, checked in-place update,
   no stale facts). Stage 4 is not started until its prerequisites below are
   met; if they stall, stage 5's `Block` unification proceeds without it.
4. **Escaping reads, then updates.** *Partly implemented (2026-10-30): returned
   read references.* A result written `-> &T from xs` (or `from (a, b)`) is a
   reference to a place of a named parameter; the one-reference-parameter case
   infers it. The checker proves every returned place is of a named parameter
   (a reference to a local is refused), `MirMoves` freezes every candidate
   place at the call while the result is live, the validator knows the result
   through the callee's contract (`return` is the referent), and the
   interpreter resolves the returned place in the caller's frame.
   Reference fields in structs followed in the same stage: a `Window`-style
   struct holds read references, its holder freezes their places (a field
   read is a reference local with its own last use), struct updates carry
   the fields, and returning one is under the same `from` bound for every
   field. Replacing a reference field transfers its source bounds and loans to
   the holder. A definite full-field replacement removes the old field origin;
   a write through a joined reference keeps the possible old and new origins
   for every candidate owner. A reference copied from the field before the
   replacement keeps its own old target and last-use interval.
   A reference stored through a borrowed holder cannot point to a callee local
   or a by-value input's own storage. This also applies when a readonly or
   by-value carrier holds the update reference to that storage. Borrowed
   contents of a by-value parameter are distinct from its own local storage.
   Calls that can replace reference fields retain the possible existing targets
   and declared input bounds in the caller, even when the call returns no
   reference. A returned holder owns its own storage; its contained pointer
   bounds are separate from that storage. A reference result keeps both input
   storage and transitive contained-reference bounds: matching input and result
   types does not prove that their pointers are identical.
   Calls check update capabilities nested in arguments, including `W` and
   `&W` containing `&mut T`, against live child loans and loans passed as other
   arguments. This checks access to the pointees, not permission to change the
   holder's own storage. Incoming reference fields are symbolic and may alias;
   they do not establish disjoint pointees. The rest of the stage landed 2026-10-31: holders go anywhere a
   value goes (parameters, arguments, elements of lists, arrays and Boxes,
   fields of other values), fields and enum variants may hold update
   references, update references can be returned, a result's origin is
   known through a trait method (the trait's own `from`) and through a
   function value that is a named function held by a local, and a reference
   to an unsized array can be made by borrowing through a `Box` (`&*b`).
   Region containment is answered for now by restriction: an escaping
   reference is only ever to a place of a parameter the signature names
   with `from`, in the caller's frame — the `System`-region restriction
   the prerequisites allowed — until allocator regions land. References
   to unsized values work in the interpreter (the size is what the
   reference is to) and are refused by native code, which does not carry
   the size with the address yet; element access to one still needs a
   size fact the validator can prove, as other bounds do.
   Prerequisites, all landed before this stage starts: (a) the `Deref`
   language items left over from step 29 of the roadmap (the checker looking
   through a `Deref` impl as it now looks through `Box` by name), without
   which a returned `&T` cannot be used through a `Box` or a list; (b) an
   answer to region containment — `ALLOCATORS.md` is step 32, a draft with
   nothing built, and its statement that a borrow's region does not matter
   holds only for nonescaping reads, so either regions land first or escaping
   references are restricted to the `System` region until they do; and (c) the
   unsized metadata of step 29 for a reference to an unsized value.
5. **Library and raw-memory integration.** Unify `Block` loans; recheck list
   lowering, drops, partial moves and allocator design. Verify generated library
   MIR too: its current exemption from move checking cannot authorize references
   (`lowerLibrary` lowers `lib/std/lists/lists.tersus` and `lib/std/box/box.tersus` with the move
   check off, so a reference in library code would be unchecked until this is
   closed). Introduce explicit guarded mutation and handle libraries when needed.
   *Partly done (2026-10-30): the move-check exemption is closed — the
   library passes `checkMoves` as it stands, so `lowerLibrary` checks it
   like any program.*
   *Done (2026-10-31): disjoint index loans (two borrows of different
   elements of one list may be live together when both indices are known;
   an unknown index counts as any element). Native calls pass
   borrowed/update parameters by address and return references as addresses;
   `mir_verify.tersus` checks the borrow, deref and assignref rows. Native
   validation remains limited to the supported reference layouts above.*
   *Loan-carrying permissions: `Block<T>` follows the loans of the values
   written into its slots. The bridge treats references stored in slots as
   escaped, but does not discard the permission's own facts on pointee writes.
   Returned permissions cannot carry callee-local loans. Allocation and
   `Block::assumeRaw` start with empty slots; casting into a reference-bearing
   permission requires empty slots. Foreign calls cannot receive or return
   reference-bearing permissions. `Block::assumeShared` can import fully
   initialized slots containing shared references to scalars, with an explicit
   assumption that their pointees are immutable and live for the whole program.
   Mutable and nested reference imports are still refused. Writable `Addr::get`
   views and their permission-child handling
   are deferred (reference-safety design D9/DB20); take the value with
   `Addr::take` instead.*
   *Shared paths are read-only (rule 6): `MirMoves` keeps, for every local, whether
   its value may hold an update reference or be storage reached through a
   shared reference or a parameter lent to be read, through every part read
   out, cast, match, value made of what it reads, join, loop and store through
   a reference, and refuses writing through such a value, borrowing it or
   lending it for updating, and moving it on (MIR.md, "Shared paths"). Generic
   boundary enforcement is still to come.*
6. **Concurrency and suspension.** Add transfer/share rules, synchronization
   contracts and frame/cancellation rules before enabling these uses.

Every stage updates `Types`/`Syntax`, elaboration, MIR serialization/verification,
the interpreter, ownership lowering and both LLVM emitters as needed, and also
the self-hosted path: `SelfHostedMir` (which today reports `TRef` as
unsupported), `lib/mir/mir_reader/mir_reader.tersus`, `lib/mir/emit/emit.tersus` and the
validator being written in Tersus for step 33 of the roadmap. A stage that
adds a MIR operation or a type constructor is not done until the Tersus
programs that read and emit MIR handle it, or explicitly refuse it with the
same error. Recheck
loans after transformations that introduce aliases, moves or storage changes;
make pass boundaries explicit in `Pipeline`. Never emit LLVM `noalias` or other
alias promises stronger than the established semantics. Update `LANGUAGE.md`
only when syntax is implemented; keep this document as the design rationale.

Required tests include: duplicate reads; conflicting update/read and update/update;
nested reborrows; disjoint fields; unknown and proved-disjoint indexes; container
relocation; owner move/drop; temporary and local escape; branch-dependent origins;
loop-carried loans; replacement and destructor paths; unsized metadata; region
escape; mutation invalidating old facts; disjoint facts surviving; and raw-block
free/resize while lent. Include permitted programs as well as refusals.
Run matching `TestBorrow`, `TestCopies`, `TestOwnership`, proof and native groups,
then the full suite and emitter bootstrap checks for implementation changes.
Compare interpreter and native behavior and use the heap model for lifetime
errors. Later add generated small MIR programs checked against the permission
model; tests support but do not replace a preservation/progress argument for the
core rules and a review of the trusted primitives.

Open decisions include whether the proposed notation remains readable at scale,
how much footprint inference to expose, finer origin relationships for aggregate
fields, and which shared-mutation library to build first. The safety contract,
explicit distinction from value views and versioned proof semantics constrain
those choices.

---

## Named Lifetimes, Outlives Bounds, and Borrowed Fat-Pointer Views

Shared references (`&'a T`, `&'static T`), mutable references (`&'a mut T`), generic structs/enums (`struct Slice<'a, T>`, `struct Str<'a>`), functions, traits, and impls support full named lifetime parameters and outlives bounds (`'a: 'b`, `T: 'a`, `T: 'static`):

- **Syntax:**
  - Reference types: `&T` (scoped `'_`), `&'static T`, `&'a T`, `&mut T` (scoped `'_`), and `&'a mut T`. Mutable `'static` references (`&'static mut T`, `&mut 'static T`) are rejected; writing `&mut 'a T` errors with a hint to write `&'a mut T`.
  - Declarations: `<'a>`, `<'a, 'b>`, `<'a: 'b + 'c>`, `<'a, T: 'a>`, `<T: 'static>`, plus `where 'a: 'b, T: 'a + Clone` on functions, structs, enums, traits, trait methods, and impls. Neither `'static` nor `'_` may be declared as a lifetime parameter name; `'_` in type argument position means anonymous scoped lifetime `LScoped`.
  - Trait lifetime parameters and impls: `trait View<'a> { fn get(self: &Self) -> &'a Int; }` and `impl<'a> View<'a> for MyType<'a>` (or `impl<'a> View<'a> for NonGenericStruct`).
  - Automatic `from` derivation: when a function returns a type containing only named lifetimes (and no scoped `'_`), the compiler automatically derives its `from` provenance from parameters carrying a lifetime that outlives the returned lifetime. Functions returning scoped references or mixed named/scoped lifetimes still require explicit `from` when ambiguous.
- **Erasure and layout:** Lifetimes (`lref`, `lmutref`, `sref`, `lparam`, `lstatic`, `lscoped`) and borrowed ghost blocks (`&'a Block<T>`) are erased before codegen, so `Slice<'a, T>` and `Str<'a>` compile to a single monomorphic 16-byte `{ ptr, i64 }` fat pointer shared by `'static`, named, and scoped values.
- **Soundness rules:**
  - **Outlives & transitivity:** `'static` outlives every lifetime; every named lifetime `'a` outlives scoped `'_`; `'a: 'b` is checked transitively with cycle-safe traversal (`'a: 'b` and `'b: 'c` implies `'a: 'c`; `'_` cannot chain). `T: 'a` holds when every lifetime appearing in `T` (including instantiated generic fields) outlives `'a`, or when `T` is bounded by `T: 'b` with `'b: 'a` or `T: NoRef`. Uninstantiated type variables and rigid associated projections fail closed unless bounded.
  - **Variance:** `&'a T` and structurally covariant read-only view structs (checked per lifetime parameter index) shorten along outlives (`'static -> 'a -> '_`, and `'a -> 'b` when `'a: 'b`) at top-level value positions; `&'a mut T` shortens its outer borrow lifetime along outlives while keeping its pointee `T` invariant. Containers (`List`, `Box`, `BoxSlice`, `HashMap`, `HashSet`), function types (`fn(&'a T) -> ...`), and structs with invariant/contravariant uses remain strictly invariant.
  - **Interior mutability:** `&'static T` is refused for types with interior mutability (`@sharedMutable` types such as `AtomicU32`, `AtomicInt`, and `atomic_invariant`, `@lang("raw_cell")` `RawCell<T>`, `@localInvariant`, and structs/enums/references/containers transitively containing them), including when instantiated through generic types or normalized through associated types. Only the referent behind a `&'static` position is checked, wherever that position is (a generic field such as `(&'a T, Int)` or `Option<&'a T>` with `'a = 'static` included): an owned `AtomicInt` or `atomic_invariant` value beside a `&'static Int` is allowed. A type nested more than 64 levels deep is refused rather than passed unchecked, and an error met while normalizing an associated type during impl selection or a generic bound check (a depth limit, a cycle, or one of these rules) is reported rather than treated as an impl that does not apply.
  - **Borrow chains and reborrows:** Taking `&(*r).f` or `&mut (*r).f` walks the dereference chain to compute the enclosing borrow lifetime, bounding mutable reborrows by every enclosing lifetime in the chain.
  - **Escape and `from`:** Returning `&'static T` or a `'static`-only view needs no `from` clause and may escape across `Thread::spawn`; scoped by-value reference-holding parameters may be named in `from` clauses (`fn sub(self: &Self, ...) -> Slice<'a, T> from self`).
- **Migration from the old `Str` layout:** `Str<'a>` replaces the old 24-byte `struct Str { pub base: &String, pub start: Int, pub end: Int }` with `struct Str<'a> { pub bytes: Slice<'a, Byte> }`. Use `size()`, `isEmpty()`, `get(i)`, `sub(from, to)`, and `toString()` instead of `base`/`start`/`end`.

---

## Associated Types, GATs, and Lending GATs (`ASSOC_TYPES_CONSTS.md`)

- **Non-borrowing associated types & GATs:** Plain associated types without lifetime parameters (`type Item = ...;`) and non-lifetime GATs (`type Wrap<T> = ...;`, `type Buf<n> = ...;`, `type Slab<a: Alloc> = ...;`) continue to enforce deep `NoRef` — borrowed types are rejected unless a lifetime parameter is declared.
- **Lending GATs (Phase 11):** Associated types parameterized by lifetimes (`type Item<'a> where Self: 'a;`, `type ItemMut<'a> where Self: 'a;`, `type Win<'a, T> where Self: 'a;`) may resolve to borrowed types (`&'a T`, `&'a mut T`, `Slice<'a, T>`, `Str<'a>`, borrowed view structs) whose non-`'static` lifetimes are declared on the GAT or enclosing trait/impl (anonymous `'_` and `&'static mut` are refused). GAT `where` outlives predicates (`where Self: 'a`, `where 'a: 'b`, `where T: 'a`) are enforced at projection use sites; impl GAT `where` clauses cannot be stricter than the trait's; `holdsRef` and auto-`from` derivation recognize lifetime-carrying projections (`Option<Self::Item<'a>>` returned from `self: &'a mut Self` automatically derives `from self`); and MIR `copies`/`moves`/`prune`/`mono` normalize lending GATs completely before ownership and LLVM codegen.
- **Borrowed returns from associated-type traits:** Trait methods themselves may return borrowed references to associated types using `from` provenance: `Deref::deref(self: &Self) -> &Self::Target from self`, `DerefMut::derefMut(self: &mut Self) -> &mut Self::Target from self`, and `Sequence::getRef(self: &Self, i: Int) -> &Self::Elem from self` (with postcondition `*return === Sequence::atSpec(self, i)` against `ghost fn atSpec`, keeping non-`Clone` containers borrowable in place).
- **Proof-gated lifetime rebinding (Phase 12):** Just as `x as Enum::Variant` requires the validator to prove the enum's active variant, `affirm 'a: 'b;` / `affirm T: 'a;` (block-scoped or in function/trait `requires` preconditions, exported/imported across modules), `expr as &'b T` / `expr as &'b _` / `expr as &'b mut T` / `expr as &'b mut _` / `expr as 'b` / `expr as PairView<'c, 'd>` / `expr as <T as Tr>::Item<'b>`, and `affirm live(r);` call witnesses let shared references, borrowed views, and top-level mutable references (`&'a mut T`) narrow, rebind, or prove call-site disjointness whenever the validator's ghost lifetime epoch and exclusivity-token model proves the source outlives every target lifetime, remains live/unmutated, and holds exclusive ownership (for `&mut`) on every reachable path — with zero runtime cost and no relaxation of `&'static mut`, `&'static` interior mutability, or `NoRef`.
- **Rebind slots follow physical field order:** the elaborator and the validator encoder walk a type the same way, to the same depth (12), and refuse the same layouts. Each `&'a T` field is one slot, and its pointee may not carry a lifetime of its own. A borrowed `@model(slice)` view such as `Slice<'a, T>` is one slot, read from its `blk: &'a Block<T>` field; `@model(slice)` structs must declare exactly `<'a, T>` with that field, and `Str<'a>` gets its slot from its `bytes` field. Integer and float fields of every width (including `I128`, `U128`, `RawF32`, and `RawF64`), `Bool`, and `Addr<T>` take no slot; an `Addr<T>` is a raw address, so neither side looks inside its `T` (`&'a Addr<&'static Int>` is one slot). Tuples, arrays, `List`s, `Box`es, and enums (whatever their variant count) take no slot when every element, argument, or variant field takes none; one that holds a reference, even `&'static`, a function, or a lifetime argument is not rebindable. A type parameter takes no slot only under a `T: NoRef` or `T: 'static` bound or affirm. A type with more than 4 slots is not rebindable either. A lifetime parameter of a struct or enum that no slot carries (for example `enum Tag<'a> { A, B }`, or a struct whose `'a` appears only inside an `Addr`) is intentionally not tracked: no reference with that lifetime is stored, so rebinding it moves no borrow. A type that uses such a lifetime as a brand should store it in a reference field (which makes it a checked slot) or in a function or nested `&mut` field (which makes the type unrebindable). The slot rule depends on the `@model(slice)` attribute, not the type's name, so a user `struct Str` or `struct Slice` (in a `noPrelude` file) and an owning `@lang("string_literal")` struct are laid out by their fields like any other struct.
