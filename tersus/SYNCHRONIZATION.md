# Verifying synchronization in Tersus

Design proposal, 2026-12-31. The baseline is `5186d6db6` plus the local `examples/left_right.tersus` prototype. `CONCURRENCY_PROOFS.md` describes the existing implementation. Code sketches illustrate proposed semantics; they are not supported syntax.

A reader holds a reference to the left copy of a value. The writer publishes the right copy. New readers can see the update immediately, but the writer still can't change the left copy. What gives the writer permission to use it again?

In `left-right`, the answer comes from a sequence of observations of other threads' atomics. No single instruction hands the writer an exclusive reference. Tersus should be able to check the argument the writer makes from those observations, then let it borrow the left copy mutably. The proof should add no synchronization to the program.

**Separate the runtime operations from the proof of who may access the data.** A shared invariant can protect resources across multiple locations. An atomic operation gives the program evidence about a particular event. Checked ghost code uses that evidence to change the invariant and transfer resources. The library defines the protocol, including what counts as a completed read.

**Collection decision (2026-12-31):** Use mathematical sets, maps and sequences for proofs. Keep permissions and loans linear. Support for linear elements in existing runtime containers is separate work, not a dependency of this design. `GHOST_COLLECTIONS.md` records the comparison.

## Why replace the current abstraction?

Tersus's `atomic_invariant` ties protected state to one integer word. The elaborator generates the storage, operations and proof interface together. A load returns the observed value and puts the ghost state back. A successful compare-and-exchange can exchange the whole protected state for a replacement supplied by the caller. The shared form also generates reference counting. This works well for a one-slot handoff.

Consider what a read costs in `lib/std/sync/locks.tersus`. `RwLock::withRead` acquires the runtime read lock. `RwCore::acquireReadShare` then acquires a separate metadata lock and updates another reader count to split a `Block<T>`. Release reverses both operations. The fraction is erased, but the second lock and count are real. The successful increment of the first reader count should already be enough to justify the split.

For `left-right`, adding a shared counter would change the algorithm. Each reader writes only its own epoch word on entry and exit. Registration can take a lock; reading through an existing handle must not contend on a common write location.

The design replaces the generated single-word protocol as the foundation. It retains linear ghost resources, checked borrows and inductive invariants. A library can still offer a convenient one-word handoff. Backwards compatibility with the generated API is not a constraint.

## What the language checks

### Storage and access

`Atomic<U>` is ordinary runtime storage for a supported atomic representation. Loads, stores, read-modify-write operations, compare-and-exchange and fences have explicit orderings. The compiler rejects illegal operation and ordering pairs. `Atomic<Addr<T>>` preserves the type of an address. Loading one does not establish that the allocation is live or that its contents are initialized.

A location has a stable logical identity for its lifetime. Moving a handle preserves the identity of the storage it refers to. Code that exposes a physical address must separately establish address stability. Reuse of an address does not revive an old identity.

`Block<T>` still accounts for the original allocation. A protocol may hold the block while readers have outstanding loans. A **loan** is a right to access a particular live value under stated conditions. Its holder must return it before the owner can regain conflicting access. Existing fractional permissions are one implementation. The language need not prescribe a fraction per reader or a fixed maximum population for all protocols.

Borrowing requires both permission and the necessary memory ordering. An exclusive token cannot make another thread's writes visible. An acquire load cannot grant ownership of the value it observed. Ordinary lifetime, allocator-region and thread-transfer checks still apply.

### Mathematical collections in proofs

Use finite sets for outstanding reader intervals, finite partial maps for registration facts and sequences for ordered observations or operation logs. Like mathematical arithmetic in contracts, these values have no machine-sized capacity limit. Proofs need no allocator, hash function or physical iteration order. An event sequence orders only the events for which the protocol establishes that order. Recording a history cannot impose a total order on unrelated atomics.

The core operations are membership, subset, difference, map domain, lookup, functional update and removal, sequence length and indexing. A lookup needs a membership proof or an explicit missing case. An index needs a bounds proof. An update preserves unrelated entries. Keys use exact logical identity unless a verified model relates them to another equivalence relation. The validator must check these laws and reject unsupported reasoning. Abstract values erase completely and cannot drive runtime control flow.

A concrete scan or log needs a contract relating its contents to the mathematical value. That is where the proof handles machine bounds, slot reuse and the distinction between a wrapping counter and a logical interval. A snapshot, including `old(...)`, can be read repeatedly because it describes resources without owning them. A lookup cannot yield an owned `Block<T>`, an active loan or the authority to reclaim memory.

### Invariants and authority

Creating an invariant consumes its initial resources, proves its predicate and gives the instance a fresh identity. The creator can issue handles that permit specified operations. Copying a handle does not copy the protected resources. Possession of a handle alone never authorizes dismantling the invariant.

An invariant can cover one location, several locations, or a changing population of registered locations. Registration binds an actual location to an instance and a role. For example, a writer can observe an epoch, but only the registered reader can announce its own entry. Deregistration must settle outstanding obligations before the role can be reused. All aliases that can modify a participating location must respect its protocol. An unrestricted raw mutation path would invalidate the proof.

The same rules for moving resources and restoring predicates apply under different forms of authority:

| Context | What permits access | When the predicate must hold again |
| --- | --- | --- |
| Thread-local state | Exclusive local authority and a non-reentrant opening | Before the opening returns or calls code that could re-enter |
| Shared protocol | One authorized atomic event and its evidence | At the end of that event's ghost transition |
| Locked data | A guard holding the permission transferred by acquisition | Before the guard returns the permission on unlock |

A mutex guard can span arbitrary application code because the shared invariant already records that the guard owns the data. The invariant itself does not stay open during the critical section. Lock-protected access follows from the other rules and needs no special compiler treatment.

### One operation, one checked transition

For a mutex, the successful compare-and-exchange transfers the permission for the protected cell. The failed operation leaves that permission where it was.

```text
(result, ghost grant) = atomic(self.protocol) |ghost state| {
    (result, ghost event) = self.word.compareExchange(0, 1, Acquire, Relaxed);
    ghost grant = state.onTryLock(event);
    (result, ghost grant)
};
```

`onTryLock` is a library proof function. It must establish that the event belongs to this mutex, that success changed the word from unlocked to locked and that the acquire provides the visibility needed to use the cell. Failure may return information about the observed word but cannot return the cell permission. Unlock requires the permission back and publishes the protected writes with release ordering.

The verifier checks an opening against every allowed outcome of the operation:

1. Bind the event to the actual location, operation, operands, ordering and result. A proof cannot fabricate an event or reuse its one-time authority to transfer a resource twice.
2. Allow one runtime operation. The remaining computation must be terminating ghost code. It cannot block, trap to discharge a proof, invoke runtime callbacks, suspend, or open the same invariant recursively.
3. Prove the transition preserves the predicate and accounts for every incoming resource. Unrelated resources remain unchanged. No borrow into temporary invariant state may escape. An outgoing loan needs explicit backing that remains valid after the opening closes.
4. Erase the proof. The runtime result and control flow depend only on runtime inputs. The compiler must preserve the operation and ordering the proof used.

A load may update ghost bookkeeping without writing runtime memory. For example, a reader can associate its announced entry with the publication it observed. Repeating a load cannot yield two exclusive permissions. The proof must identify the resource or prior announcement that justifies the transfer.

When one event affects several logical properties, the library can combine them in one predicate or use proved disjoint resources. The same allocation cannot be deposited twice. Two runtime operations remain two events, even when they concern the same invariant.

### What a thread can know

The verifier distinguishes the protocol's ownership record from the history a thread can observe. A relaxed load of `b` may see a recent write to `b` without seeing an earlier write to `a`. Opening a shared invariant at that load must not give the thread a current snapshot of both words.

The memory model needs to identify which write a read observed, the order of modifications to each location, program order within a thread, and the synchronization established by operations and fences. Together these determine which ordinary accesses happen before others. The rules must cover failed compare-and-exchange, release sequences, thread start and join, and the order constraints imposed by sequentially consistent operations and fences. Two equal integer results need not identify the same write.

A thread can retain evidence of a past event. To use it as a present fact, the proof must show why intervening operations cannot invalidate the conclusion. A held loan can keep data live. A monotonic transition can preserve a lower bound. Seeing an unlocked mutex once proves neither that it is still unlocked nor that the observer owns it.

Start with a sequentially consistent model for participating atomics. Then check weaker orderings against an explicit source memory model and its lowering to LLVM. A proof under the stronger model does not certify the weaker program. Until a rule is supported the validator must reject proofs that depend on it. The library should prove reusable results about publication, last-owner reclamation and fence ordering from these rules.

## Worked example: `left-right`

The writer creates two allocations and deposits the published copy's permission into the protocol. The protocol tracks which registrations may still access each copy and which permissions the writer holds. Publishing changes where readers go. Reclaiming restores exclusive access. The writer can publish without waiting for readers of the copy it is retiring.

| Point in time | Left | Right |
| --- | --- | --- |
| Before the flip | Published; readers may enter | Private; writer may mutate |
| Immediately after the flip | Retired; earlier or racing entries may still protect it | Published; readers may enter |
| After the writer proves departure | Private; writer may mutate | Published; readers may enter |

### Entry and publication

A reader's epoch is odd while its outermost read is active and even outside it. The first entry announces the reader before loading the published pointer. The writer records reader epochs after swapping the pointer. The target runtime operations are:

```text
Reader                                 Writer
entry = epoch.fetchAdd(1, AcqRel)      old = published.swap(next, Release)
fence(SeqCst)                          fence(SeqCst)
p = published.load(Acquire)            seen = epoch.load(Acquire)  // per reader
```

The two columns show program order, not simultaneous steps. For a particular flip and registered reader, the proof must rule out the combination in which the reader can still use the retired copy and the writer misses its announcement. If the reader saw the old publication, the writer must account for the active interval or have evidence that the reader already finished. The fence argument excludes a missed entry. The proof must also order initialization before the read and the reader's last access before reuse.

The reader may be between announcement and pointer load when the writer scans. Counting that reader conservatively is safe. If the reader sees a closed pointer it must undo the announcement without creating a loan. A nested entry can observe a different copy after a flip. The registration must protect both live views until their guards end, in either release order. The outermost departure publishes completion only after the last protected access.

The writer can wait on an odd epoch sampled after the flip. A change is useful only if it proves the sampled interval ended. The argument must handle wrapping machine counters, removal and reuse of registration slots, and readers registered concurrently with the scan. A fresh logical registration identity distinguishes two users of the same slot. The proof must connect that identity to the actual registration lock and scan; ghost identity alone cannot repair a runtime comparison that confuses them.

### How the writer gets the block back

Keep the original two allocation permissions in the writer and protocol. A guard holds a linear loan. The proof represents the scan result as a mathematical set of intervals identified by registration and entry, not just by slab slot or epoch bits. For a particular retirement, the writer proves:

```text
intervalsThatMayStillRead(retirement) ⊆ covered
pending = covered ∖ provedComplete
```

Coverage must include racing entries that can still obtain the old publication. `provedComplete` needs departure and ordering evidence for the same intervals. The invariant must account for every live loan, including nested guards. Neither deleting an identifier from a set nor observing an empty set justifies reclaiming a block if the scan skipped a registration.

```text
retire(flip, newBlock)      -> Retirement(oldCopy, oldGeneration, flip)
cover(&retirement, scan)    -> Coverage(retirement, pendingIntervals)
depart(coverage, evidence)  -> Coverage(retirement, remainingIntervals)
reclaim(retirement, coverage with no pending intervals) -> Block<T> for oldCopy
```

These are ghost contracts for library operations. `retire` accepts the writer's permission for the copy it publishes and identifies the previous publication in the swap result. The protocol retains the retired allocation. `cover` accounts for readers whose registrations changed during the scan. `depart` discharges only intervals justified by the observations. `reclaim` consumes the retirement and matching coverage, checks that the last accesses are ordered before reuse and returns the retired copy's exclusive permission. A snapshot for the same address two flips earlier cannot satisfy that contract.

### Shutdown is a separate retirement

The prototype's `WriteHandle::take` swaps the published pointer to null and calls `waitEpochs` using the previous publication's snapshot. That snapshot describes a different retirement. Consider this execution:

1. The writer publishes right and records an even epoch for reader R.
2. R enters, reads right and keeps the guard.
3. The writer closes publication. The old snapshot says R was idle, so the wait skips R.
4. The writer tries to reclaim right while R can still dereference it.

The verifier must reject step 4. Closing needs its own proof that no reader can still use either allocation. One candidate is to close admission, perform the required fence and take a fresh scan coordinated with registration, then establish departure for every interval that could protect either copy. The proof must also cover a reader racing closure and a nested entry after closure. A fresh scan is a candidate algorithm, not a proof by itself.

The prototype passed native stress tests but imports whole permissions for initialized memory via `assumeFilledSlot` and discards them via `retireFilledSlot`. Those helpers contradict the empty or filled facts of their inputs. Isolating the contradictions does not make their contracts sound. The replacement must preserve the original allocation permissions through final destruction. A new trusted helper for initialized pointers would leave the same gap.

### Guard projection

Mapping a guard from a record to its title keeps the record protected. The title may point into a separate buffer owned by the record. It does not become a new allocation owned by the guard.

```text
fn map<U, F>(self: Guard<'h, T>, project: F) -> Guard<'h, U>
    where F: for<'a> Fn(self, &'a T) -> &'a U
```

The higher-ranked bound requires the projection to work for any input borrow lifetime. The resulting guard retains the original loan, the provenance of the selected view and the obligation to release exactly once. Dereferencing it borrows from the guard, not directly from the longer-lived handle. A failed `tryMap` releases the original guard. Neither path can round-trip a reference through an integer to invent a permission. A projection into a short-lived capture must fail.

## How the standard library changes

The library chooses the algorithm and proves how its real operations transfer access. These are design targets, not measured performance improvements.

| Primitive | Proof attached to the runtime algorithm |
| --- | --- |
| `Mutex` | Successful acquire transfers exclusive cell access. Release returns it. Parking and wakeups do not grant access. |
| `RwLock` | Reader-count changes issue and return shared access. The writer needs exclusive access. Eliminate the second metadata lock and count. |
| `Arc` / `Weak` | Account for strong and weak owners at the actual count updates. Prove visibility before final destruction, prevent resurrection and keep the control block alive until the last weak owner leaves. |
| `OnceCell` | Release publication establishes initialization. A matching acquire permits shared access for the lifetime of the initialized state. |
| Channels | A successful send transfers ownership into a slot. Receive, cancellation and teardown account for the value exactly once. |
| Ordered locks and waits | Add ghost lock levels or outstanding obligations to the same operations. Reuse the runtime lock or channel. |

The same ownership rules apply to asynchronous wrappers. A future may retain a permission across suspension only if its state owns that permission and cancellation discharges it. An invariant opening may never span suspension.

## Writing the library code

The proposed proof rules should let the programmer write the ordinary algorithm directly:

```text
write = inactive.borrowMut(ghost &mut exclusive);
for op in log.drain(0..swapIndex) { write.absorbSecond(op, other); };
for op in log.iterMut()           { write.absorbFirst(op, other); };
```

An exclusive address borrow requires a full permission to an initialized slot. It freezes conflicting operations on the permission and records the updated contents when the borrow ends. Disjoint field borrows let the writer update its log while borrowing the two copies. A mutable iterator must prevent overlapping loans and a draining iterator must account for unconsumed operations on early exit. No operation needs to be cloned merely to satisfy the validator.

`Send` and `Sync` follow the access a representation exposes. A reader can move to a worker when its shared payload permits it, but two threads cannot share the reader's local nesting counter. A factory can be shared without sharing a reader. The verifier must check the stored payloads and captured permissions, including through generic wrappers.

Destruction needs predictable timing. Leaving a lexical scope releases its guards before the next statement outside that scope, including on early exits. The compiler must honor bounded `Drop` implementations and account for moved fields exactly once. Keep potentially unbounded writer shutdown explicit through linear `close` or `take`. If deregistration can block, expose that effect or require an explicit operation. A retry budget followed by a trap does not prove successful cleanup.

## What counts as verified

The compiler owns the semantics of memory events, linearity, borrowing, invariant access, ghost erasure and effects. Library authors supply state, transitions and proofs. No compiler rule may recognize a mutex, epoch scheme or reference-counting algorithm by name. The trusted boundary includes the memory model, its implementation in the validator and the compiler's preservation of those semantics.

The first acceptance test is a mutex that transfers a real permission on its existing acquire and release instructions. The second is an `RwLock` whose proof needs no second reader count. `left-right` exercises dynamic registration, multiple locations, projection and reclamation. For all three:

- Check the implementation as well as callers for assumptions. The ordinary `assumptions` command omits installed `std` code. Audit the relevant library bodies and trusted operations too.
- Inspect emitted code against the intended uninstrumented algorithm. Ghost tracking must add no allocations, atomic operations, fences, locks or reader-side shared writes.
- Require rejection for a missing ordering edge, a grant on failed acquisition, a duplicated permission, an escaping projected reference, premature release on nested reads, stale registration evidence and the shutdown execution above. Diagnostics should name the missing permission or ordering fact and the event that required it.
- Exercise successful and contended executions, teardown and exact drop counts under the checked runtime. A passing execution does not replace a refusal test or a proof.

Memory safety alone does not prove that both copies converge. A separate `Absorb` contract can describe the logical value of a copy and the effect of an operation. It must relate the operation before first application to the possibly modified operation retained for replay. `syncWith` must establish equivalent initial states. Proving those contracts would let the writer establish that readers see a complete published batch. Deadlock freedom, lock freedom and starvation freedom require separate progress arguments.

## Collection acceptance tests

Prove the `left-right` scan with a mathematical set of intervals and the two original allocation permissions. Require rejection when a scan skips a registration, a reused slot discharges the wrong interval, a historical lookup produces an owned permission, or the writer reclaims the same retirement twice. Check that no proof collection allocates or synchronizes at runtime. These tests must work without `List` or `HashMap` accepting linear payloads.

## Lending against a frozen owner: D0c results

`tests/integration/sync_loan_model.py` checks the lending design in two parts. Part A runs `./tersus check` and `./tersus assumptions` on small programs at `5186d6db6` and asserts each exact outcome. Part B is a Python model of the proposed rule with a safety oracle. The compiler does not check Part B.

### What the current checker does

| Probe | `./tersus` result |
| --- | --- |
| Two shares read at once through `Block::share` or `CellPerm::share`, unshared in either order | Accepted. |
| Exclusive use while a share-derived borrow is live | Refused by `MirMoves`. For `Block`, the loan follows `Block::unshare` and the write is refused (`b is borrowed by x`). For `CellPerm`, `CellPerm::unshare` itself is refused (`p1 is borrowed by r1`). |
| Splitting a share whose fraction is 1 | Refused: `k < frac(b)` and `k < frac(self)`. `full` is `2^30` for both permissions. |
| A loop that issues `n` unit readers | Refused without a bound on `n`. Accepted with `n < 2^30`. Refused with `n <= 2^30`. The owner must keep a nonzero part, so the ceiling is `2^30 - 1` readers. |
| A borrow that outlives moving its permission into an `Int`-returning helper | Not expressible. A ghost function cannot write through `&mut`. A runtime function cannot store a ghost value through `&mut`. A runtime call cannot take a borrowed permission, and a ghost function cannot drop one. When a ghost helper returns the permission in a tuple, the loan follows it and the next exclusive use is refused. |
| Moving an inline `RawCell`, or its `CellPerm`, while a `from (self, perm)` borrow is live | Refused (`c is borrowed by r`, `p is borrowed by r`). Moving after the last use is accepted. |
| Reading index 2 through the lower half of `Block::split(b, 2)` | Refused: `i < cap(b)`. Writing the lower half while the upper half is borrowed is accepted. |
| Writing through a `Block::assumeRaw` mint while a share is live | Accepted by `check`. `assumptions` reports `Block::assumeRaw`. |
| A `ghost linear struct` holding only IDs | Its own module can mint two with the same IDs, and both are consumed. Outside the module, private fields block construction. |

The `transferGhostPermLoans` hole (`lib/mir/moves/engine.tersus:601–633`) is latent at this base, not reproducible. That function moves every live shared loan on a ghost-permission argument onto the call's destination. This is sound today only because no source program can send the permission anywhere except the destination. The smallest failed attempt is the first `p3_` probe: `ghost fn returnRight(f: &mut Block<Int>, r: Block<Int>) -> Int` is a type error. `returnRight(&mut Frozen<P, k>, ReadRight<k, i>) -> ()` would be the first call whose authority leaves through a `&mut` argument while its destination is unit. Left unchanged, the function would attach the loan to the unit result, and the right could go home while borrowed. D4c owns both the checked transition and the fix.

### The proposed rule, as modeled

```text
freeze(full initialized P)                      -> Frozen<P, k>, outstanding = ∅
issue(&mut Frozen<P, k>)                        -> ReadRight<k, i>, i fresh
borrow(&ReadRight<k, i>, stable view)           -> &T tied to the right (and to 'v for CellPerm)
returnRight(&mut Frozen<P, k>, ReadRight<k, i>) -> removes exactly i; refused while a borrow through the right is live
thaw(Frozen<P, k>)                              -> P; requires outstanding = ∅
```

The model checks:

- **Conservation.** After every step, the outstanding set equals the identities of the live rights. This holds for populations N = 0 to 50 with random return orders (204 runs), all 34,650 orders of issue, borrow, end and return for three readers, and 400 random runs from states with up to 200 rights whose IDs start at `2^31`, `2^63` or `10^30`.
- **Refusals.** Return while borrowed, premature `thaw`, `Addr::getMut` on the frozen `Block`, duplicate return, a stale freeze generation after refreezing, an upper-half read through a lower-half right, moving an inline `RawCell` while borrowed, a borrow from `old(right)` or a collection lookup, restoring an old `Frozen` snapshot with an empty outstanding set inside a local invariant, a forged right, and returning a parent right while a nested subloan lends.
- **Non-vacuity.** Each refusal has a mutant that removes one rule. Each mutant must reach an oracle violation, either an exclusive access during a live borrow or a read through a moved `RawCell`. A mutant that caps IDs at 8 collides at the ninth right.
- **Nesting.** A reader-local invariant freezes its `ReadRight` and issues a guard subloan. The subloan survives the invariant closing and the guard moving. The parent cannot thaw until the nested owner thaws and its right goes home.
- **Trusted mints.** A `Block::assumeRaw` mint for the same origin breaks the exclusion, so the guarantee is conditional on `assumptions` reporting none.

These are bounded and randomized checks of a Python rendering. They are not a proof, and they say nothing about whether the checker implements the rule.

### Contract for D4c

1. **Keys.** `Block<T>` freezes under `(origin, region, start, count, T, gen)`. `CellPerm<T>` freezes under `(cellId, T, gen)`. `ReadRight<k0, i0>` freezes under `((k0, i0), gen)`. Every `gen` and `i` is a fresh mathematical `Int` from one freshness rule, with no cap.
2. **Ownership.** `freeze` consumes a full, initialized `P`. `ReadRight` and `Frozen` are compiler-checked types created only by `freeze` and `issue`. No library constructor exists, even inside the defining module.
3. **Borrowing.** `borrow` needs an owned, live `ReadRight`. A `Block<T>` borrow must stay inside `[start, start + count)`. A `CellPerm<T>` borrow needs `&'v RawCell<T>` for the same cell, and the result lives no longer than `'v` or the right. A description of a right, from `old(...)` or a mathematical-map lookup, cannot back a borrow.
4. **Return and thaw.** `returnRight` needs the owned `Frozen`, an equal key including `gen`, and `i` in the outstanding set. It removes exactly `i`. `returnRight` and `thaw` refuse while any borrow through the right is live. `transferGhostPermLoans` must refuse rather than move a loan onto a unit or `Int` destination. `thaw` needs an empty outstanding set and returns the original `P`. A snapshot of `Frozen` cannot stand in for the owner.
5. **Exclusion.** While frozen, no alias may write, take, resize, cast, rebase or free `P`. This holds only when no `Block::assumeRaw` or `assumeShared` mint exists for the origin, and `assumptions` must report any that do.
6. **Tests.** The required tests are arbitrary-population induction, the split-block upper half, an inline `RawCell` move, `old(right)` and lookup borrows, restoration of an old `Frozen` snapshot inside a local invariant, forgery inside the defining module, `freeze` plus `assumeRaw` reported by `assumptions`, erasure, and a fresh `validate-self`.
