# Collections for synchronization proofs

Design comparison, 2026-12-31. Follow-up to `SYNCHRONIZATION.md`. Source observations refer to `5186d6db6`. The API names below are illustrative.

Use mathematical collections to describe what a protocol knows. Use linear ownership to account for the resources it holds. For programs that need to store linear values at runtime, generalize the existing containers. A separate family of runtime containers is worth introducing only if it offers a different ownership discipline that callers need.

These choices answer two questions. Can a program own a list of thread handles and join them all? Can a proof describe the readers that could still access a retired publication? The first requires executable storage. The second needs a way to describe a population at a particular event and relate that population to later events. A synchronization proof can also need to own permissions indexed by that population.

## A test for all three designs

A writer flips publication from left to right. Reader 7 is still using left. The writer records the registrations that could have seen left. Reader 7 leaves, unregisters and another reader takes slot 7. The writer must distinguish the old registration from the new one. A registration identity can pair the slot with an erased generation, provided the proof connects the generation to the real registration and removal operations.

The writer needs to do three things:

1. Keep a snapshot of the registrations covered by this flip, even after the live registry changes.
2. Prove that the scan covered all possible old readers and discharge the corresponding intervals as evidence arrives. An empty pending set alone is insufficient.
3. Recover the original allocation permission exactly once. A proof may consult the same snapshot twice. It may not withdraw the same permission twice.

The third requirement matters even in a fully erased program. An erased duplicate permission could justify two conflicting runtime writes.

## 1. Generalize the existing containers

Relax the element bound on `List` and the value bound on `HashMap` to `?Drop`. A plain `T` in Tersus promises `T: Drop`. A `T: ?Drop` parameter makes no such promise. The implementation must work even when it receives a value that cannot be discarded. The bound does not make every instantiation linear.

For a list of thread handles, `push` transfers a handle in, `getRef` lends it, and `popValue` transfers it out for `join`. A call that silently discards a handle must fail. Once the caller has joined all the handles, an explicit `finish` can consume the empty list and release its storage. A list of integers should still clean itself up automatically.

For a map with ordinary keys and linear values, replacement must return the displaced value. A duplicate insertion must return the rejected value or require proof of absence. Removal must move the value out. `clear`, truncation and dropping a partially consumed iterator need droppable elements unless the operation explicitly accounts for the remainder. Linear keys need their own treatment: an equal key can still be a distinct owned resource.

Tersus has a useful precedent in `Option<T: ?Drop>` and `Result<T: ?Drop, E: ?Drop>`. Owning containers add a problem those enums do not have. `List` uses a custom destructor to drop the live range and free the allocation. A generic `Drop` implementation must currently cover the type's declared domain. Simply relaxing `List<T>` and narrowing its destructor to `T: Drop` would violate that rule. The language needs a sound way to derive conditional cleanup for owned storage, or the library must factor storage and cleanup apart. A proven-empty consuming operation is distinct from implicit destruction.

**For proofs:** sufficiently strong contracts can hide probing, resizing and layout from callers. The validator need not symbolically execute the hash table at every call. But `?Drop` alone does not make those methods legal in ghost code. The implementation also needs an erasable interpretation of allocation and mutation, total operations on the admitted inputs, and rules preventing runtime effects or ownership loss through erasure. The current `ghostEntryInsert` even carries a concrete sequence-size limit. That can be appropriate for modeling a real map, but a history of events has no corresponding runtime buffer.

The payoff is one familiar API and one implementation for runtime users. The risk is making a protocol proof depend on a storage bound or `Hash` implementation that the algorithm never uses.

## 2. Introduce separate runtime containers with `?Drop`

A `LinearList` or `LinearMap` could require explicit consumption for all instantiations, including integers. It could expose only operations that preserve resources: insert into a vacant slot, exchange, take, split, combine, drain and finish. Its backing storage could use the existing allocator and `Block<T>` operations directly. It need not change the cleanup rules for ordinary lists.

This is a reasonable design when explicit completion is a feature. For example, a batch of work might have to be acknowledged even if its elements are technically droppable. A wrapper can enforce that policy. It is also a useful small prototype for testing linear storage before changing a heavily used library type.

A second container family still needs verified resizing, element movement, borrowing, failure paths and iteration. It cannot simply wrap today's `List<T>` for arbitrary `T: ?Drop`. If it also needs to run in proofs, the same erasure questions arise as in option 1. If callers want both automatic cleanup for droppable values and explicit consumption for linear values, it encounters the same conditional cleanup question too.

Ignoring migration cost removes the strongest practical reason to have two otherwise equivalent APIs. Prefer a wrapper over shared storage when the difference is policy. A distinct implementation should earn its place through a different runtime representation or behavior.

## 3. Give proofs mathematical collections

Tersus already evaluates arithmetic in `affirm`, `define`, invariants and termination measures using mathematical integers. A named `Int` remains bounded, including in ghost code. The useful analogy is that a proof can state `a + b <= I64::MAX` without first proving that `a + b` fits in `I64`.

Likewise, a proof should be able to describe a finite set, finite partial map or finite sequence without first choosing an allocator, capacity, hash function or iteration order. Finite means that each value has finitely many entries. There is no universal machine-sized maximum. An operation that materializes the value at runtime must separately prove representability.

For example, the writer could reason about these values:

```text
covered = registrationsThatMayObserve(flip)
pending = covered minus completed
pendingAfter = pending minus {oldRegistration}
```

The first line is a specification. The implementation must prove that its actual scan covers that population. The second and third lines are mathematical operations. They cannot cause a runtime wait to finish or authorize access by themselves.

Start with membership, lookup, functional update, removal, domain, subset, difference, sequence indexing and length. Use exact logical identity by default. A runtime map that treats different keys as equal must specify its equivalence relation or canonical representatives and prove the correspondence. Prove facts about an update at the queried key and preservation at other keys without unfolding the implementation. Keep equality of whole collections explicit when it requires proving agreement for every key.

### Where do the permissions live?

A persistent mathematical map can be reused freely. If `lookup` of a `Block<T>` returned an owned block, two lookups would duplicate exclusive access. The same problem appears if `old(map)` can be consumed. A mathematical map alone cannot replace an owning collection.

The simplest `left-right` proof to try keeps the two actual allocation permissions in the protocol and uses mathematical sets for registration and interval facts. A reader guard owns a linear loan tied to its registration, publication and backing storage. The invariant must link those loans to the recorded intervals. Removing an identifier requires evidence of departure, and reclaiming requires exclusive authority for the matching retirement. No permission comes out of a set lookup.

Some protocols really do own a variable number of independent resources. For those, provide a linear bundle indexed by a mathematical domain. Its copyable observation describes keys and resource identities only. Its consuming operations transfer real resources:

```text
view(&bundle)                  -> descriptive map
put(bundle, absentKey, token)  -> new bundle
take(bundle, presentKey)       -> (new bundle, token)
finish(bundle)                 -> ()  requires an empty domain
```

The old bundle cannot be used after `take`. Its old view remains useful for proving what changed. The bundle could be a verified library abstraction if the ownership rules suffice. Decide whether new verifier support is necessary using a concrete variable-size example, such as independently allocated nodes. Do not introduce a trusted primitive that converts a descriptive entry into a permission.

The main cost is proof support. The validator needs sound collection rules, the library needs contracts relating concrete storage to abstract contents, and diagnostics must distinguish a missing membership fact from missing ownership. A small set of checked rules or derived lemmas is preferable to unrestricted axioms. Unsupported proofs must fail rather than silently infer an empty domain or disjointness.

## Comparison

| Question | Existing containers | Separate runtime containers | Mathematical collections |
| --- | --- | --- | --- |
| Can a runtime list own thread handles? | Yes, after generalization | Yes | No |
| Can a proof retain a snapshot? | Through a non-owning model or `old` | Same | Directly for descriptive values |
| Can the collection itself own `Block<T>`? | Yes, after linear and ghost support | Yes, after linear and ghost support | Only through a separate linear discipline |
| Do proofs inherit machine bounds? | Concrete operations do | Concrete operations do | Only at the runtime boundary |
| What must be checked once? | Conditional cleanup, storage, method bounds, ghost eligibility | New storage and APIs, explicit finish, ghost eligibility | Collection laws, concrete-to-abstract contracts, resource accounting |
| What does the programmer maintain? | One general-purpose family | Two APIs unless backed by a common core | Runtime code plus a logical view where proofs need one |

## Decision accepted 2026-12-31

The synchronization design uses option 3: mathematical collections describe protocol state, while linear resources carry authority. A separate workstream owns option 1: generalize existing standard library containers for linear runtime payloads. Neither depends on the other. We are not introducing a parallel runtime container family (option 2).

The first proof experiment should keep the two original `left-right` blocks fixed and use a mathematical set of reader intervals. Require the validator to reject a stale shutdown snapshot, a skipped registration, and a second reclamation of the same block. The first runtime experiment should join a `List<Thread<Int>>`, then consume the empty list. Require rejection of a discarded handle and early exit with a live remainder. These experiments separate what the protocol needs from what the container needs.

Source references at the baseline: `NUMERIC_TYPES.md` (proof arithmetic), `DROPS.md` (generic destructor domains), `lib/std/core/types.tersus` (List and Option), `lib/std/core/storage.tersus` (value-returning operations), `lib/std/map/map.tersus` (map contracts and ghost helpers), and `tests/corpus/stdlib_nondrop.tests` (current accepted and rejected instantiations).

## Lending results (D0c)

The frozen-owner experiment in `SYNCHRONIZATION.md` adds four constraints on collections:

- **Identities are mathematical.** A read right carries an unbounded `Int` identity. Direct fractional splitting stops at `2^30 - 1` readers because `full` is `2^30`. The lending rule has no such bound.
- **Track a set, not a count.** The owner records the outstanding identities as a finite set. A counter accepts an ID-equal duplicate return, reaches zero while another right still lends, and lets the owner thaw early.
- **Descriptions do not lend.** `old(right)` and a lookup in a mathematical map describe a right. Neither can back a borrow, and an old `Frozen` snapshot cannot replace the owner.
- **ID-only witnesses are forgeable.** A library `ghost linear struct` holding only IDs can be constructed twice inside its defining module (`p5_` probes). `ReadRight` and `Frozen` must therefore be compiler-checked types that only `freeze` and `issue` create.
