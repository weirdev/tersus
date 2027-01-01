# Linear payloads in the runtime standard library

## Goal and language rule

Use the existing containers, not a second family of linear containers. Start with `List<Thread<Int>>`: push handles, drain them by value, join each exactly once, then consume the proven-empty list. A helper that stops early must give the live remainder back to its caller. Neither an implicit join nor a detached thread is a substitute for ownership transfer.

A type parameter normally requires `Drop`. A `?Drop` parameter also admits a value that must be consumed explicitly. A generic aggregate may have one custom destructor that requires `Drop` on some of its relaxed type parameters. If an instance cannot prove those requirements, it must be consumed explicitly, **even if all its fields could be dropped**. Neither structural cleanup nor a different destructor may be silently selected. Preserve the behavior of ordinary droppable instances and unconditional hooks.

This work is independent of proof collections, synchronization protocols, metaprogramming and const-language changes. Keep the runtime layout. Do not add a special evaluator, container-specific type-checker exception, implicit cloning, or a runtime trait test.

## Implementation order

### 1. Empty-list completion

`List::finish(self)` consumes the list under a proof that `self.len = 0`. Dissolve the representation and dispose of the empty block without freeing a null allocation; otherwise use the list's allocator to release its backing storage and propagate the allocator result. No element is left to drop. Test both capacity states, a nonempty refusal, and reuse after consumption. An allocator with a distinct return code distinguishes explicit disposal from a fallback that just returns zero.

### 2. Custom destructor selection

1. Classify the declared domain without granting cleanup. Only positive `Drop` obligations on relaxed declaration slots can narrow it. Keep the checks for coherence, non-specialization, provider identity, and every other predicate. Do not grant custom cleanup to ghost, nominally linear, or Copy owners.
2. Introduce each metadata reader before its writer. Check canonical owner, provider, hook and ordered declaration slots. Check the header and method template separately after direct and defining-context imports. Distinguish the generic declaration from its method's binder order. Size, region and lifetime arguments must not shift the chosen type slot. A malformed or incomplete record is an error, not evidence of cleanup.
3. Keep ordinary handoffs unchanged until producers and consumers agree. Lowering refusals must never emit a candidate. The opt-in overlays demonstrate transport with injected data, not permission to accept a narrower source declaration. For a real Drop-only hook, obtain checked bounded evidence; do not insert a family-wide cleanup grant as a side effect of registration. Keep the method's relaxed parameter annotations consistent with the checked bounds.
4. In move checking, distinguish a selected hook from an absent capability, malformed information, and unresolved recursive evidence. A missing capability creates a whole-value obligation on structs, enums and nested values. A hook must consume its own representation. Reading a field, testing a variant and observing a match are not destructive operations. An actual consuming decomposition must discharge the representation's own obligations. Resolve how to represent destructive consumption of a fieldless case before enabling it. Until then, reject unsupported cases.
5. Reconcile actual argument evidence with the callee's bounds, including `?Drop` generics, associated type projections, indirect calls, ghost and coroutine paths. Reject undecidable metadata; never turn an unknown into a selected hook. Check projections against the current associated-type implementation, not just the older preview base. Keep unsupported recursive evidence closed pending an explicit cycle rule.
6. Make template instantiation, copies, monomorphization, validation, reachability, and native cleanup use the same decision. Recompute concrete ownership after substitution. Do not copy an abstract absence into a concrete instance or use a base-name fallback for a missing hook. Require exact per-instance ownership rows to agree with the typed decision. Verify that no hook or fieldwise cleanup is emitted when the value must be consumed. Use a reader-first change if any further wire data is needed.
7. Only then open the declaration, handoff and execution gates together. Use paired `check` and `build` controls for local, cross-module, nested and multi-slot cases. Verify one hook call on a droppable instance, no hook on explicit decomposition, and no leak or double free with checked allocation. Cover fieldless variants, unrelated linear fields in a hook, overwrite, partial moves, `await`, async specifications and validator/emit agreement. Cold-bootstrap the compiler before a standard-library consumer depends on it.

### 3. Ownership transfer and loan lifetime

A borrowing thread keeps its source frozen across movement of the handle. Local moves must preserve that obligation independently of ordinary reference-field facts. A destructor that joins a thread is a use; check pending destruction at both lexical exit and return. Check call-result assignment after argument consumption and callee effects, using independent successor and surviving destructor liveness.

Track loans on a holder across structs, tuples, variants, blocks, and `mem::replace`. Distinguish borrowing storage itself from carrying the loans of its contents. Model list push and replacement as writes; discarding `pop` is not extraction. Test the by-value `listPopValue` tuple with both the returned element and remainder. Retain unknown facts across joins; partial overwrites must not erase unattributed loans. Keep borrowing obligations active while passing a handle by value. Use state checks that exercise the production transfer, not just helper return flags.

Local transfer is not a substitute for checked interprocedural effects. Check what a helper may store or return through lent storage, including call receivers, callbacks and shared interior-mutable cells. Model both the returned old value and the new contents of a cell. Preserve safe helper calls; don't introduce blanket rejection as a substitute for evidence. Keep ordinary reference behavior intact. Do not enable a new container route unless its loan lifetime is covered.

### 4. `List<Thread<Int>>`

Generalize `List<T, a>` to `List<T: ?Drop, a: Alloc>` with a single conditional custom destructor. Keep `Addr`/`Block` and the allocator invariants intact. Permit transfer-only operations: construction, size, shared observation, push, reserve/growth, extraction by value, replacement returning the displaced element, and removal returning the removed element. Check both syntax lowering and direct helper calls. Retain a separate rejection for unsupported erased payloads. Keep discarding `set`, `pop`, `truncate`, `clear` and similar operations Drop-bound. Keep cloning explicit with its own bounds.

A mutable adapter must not overwrite an empty but non-droppable placeholder. Swap the updated list back and finish the proven-empty placeholder, or use a verified direct update. Keep broader iterator and collection traits unchanged until their contracts allow linear associated values. Allocation failures retain the existing fail-stop behavior. Any recoverable operation that rejects an input must return it, with the still-owned container or remainder. A failed thread launch is not a live handle.

Test ordinary elements alongside handles. Cover no-capture threads across growth, borrow-only inspection, a cross-module generic drain, a borrowed owner becoming available after all joins and final consumption, and early exit returning the remainder. Require rejection of a lost handle, a live remainder left on return, invalidated element borrows, nonempty finish, use after finish, and discarding a linear payload. The `list-specimens` handoff branch holds draft inputs, not passing feature tests.

### 5. Follow-on containers

- **Owning iterator:** `ListIntoIter` owns `[pos, len)`. Returning `next` transfers one value. Implicit destruction requires droppable elements; explicit finish requires an empty range. Keep `FiniteIterator`, implicit `for`, and early `break` Drop-bound unless a separate ownership protocol accounts for the remainder.
- **Box:** conditional cleanup and consuming unbox can proceed independently of List after the common compiler and loan requirements. Test moving the allocation and payload without a copy. `BoxSlice` and `SliceMut` follow List's backing-storage and borrowing work.
- **HashMap values:** keep keys droppable. Reuse zero-clone `take` and `removeEntry` from `3e50c8c95`. Return displaced and rejected values on replacement and duplicate insert. Keep existing droppable APIs. Change by-value proof helpers to borrowed observations where necessary without widening ghost eligibility. Test collision, rehash, missing removal, equal-but-distinct keys, stale borrows and ownership of the remainder. `MultiMap` follows map and list support.
- **Deferred:** linear keys for maps, sets and interners require their own design. Array literals, conversions from lists, batching and ABI assumptions need a separate audit.

## Verification

Use the repository's current `AGENTS.md` and `tersus/PERFORMANCE.md`. Record the exact base, compiler pin and commands per change. Keep a changed seed with its source; verify the bootstrap fixpoint, fresh validator, checked lifecycle cases, full sharded corpus, integration suites and opt-in fixtures, formatting, lint, IR, allocation and matched performance checks. Document failed initial runs as well as reruns. Compare like workloads and worker counts. A noisy same-binary control is not a speedup. Do not loosen thresholds or skip obligations to make checks pass. Recheck on the assigned base before publishing a release candidate.
