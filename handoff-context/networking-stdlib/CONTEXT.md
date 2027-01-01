# Networking handoff context

Snapshot: 2027-01-01 UTC. This is a work checkpoint, not a release recommendation. The code and context branches do not merge anything into `master`.

## Branches and exact revisions

| Work | Ref | Commit |
| --- | --- | --- |
| Blocking IPv4/IPv6, TCP and UDP | [`handoff/mt/MT-590-std-net-blocking`](https://github.com/weirdev/tersus/tree/handoff/mt/MT-590-std-net-blocking) | `29a45557243b544c1102ca57589e66e4de63649e` |
| Standalone Linux readiness driver (WIP) | [`handoff/work/b344c3ff/std-async-linux-reactor`](https://github.com/weirdev/tersus/tree/handoff/work/b344c3ff/std-async-linux-reactor) | `29d158a1b0338ea99bb65f109773cddd029c913c` |
| This plan and work context | [`handoff/context/networking-stdlib`](https://github.com/weirdev/tersus/tree/handoff/context/networking-stdlib) | The commit containing this file; based on `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` |

The two code snapshots are independently based on `b621475a74e3cbf4f44b0db3f469c96652e017db`. The reactor checkpoint restores the exact source diff reviewed as `f6c221c04596dd40f66272cfd496e4c4d77496d8`, in a new commit; review and focused test evidence refers to that source snapshot on the original base, not to a rebase. Rebase to then-current `master` and rerun the appropriate gates before proposing either snapshot for integration.

## Blocking TCP and UDP — implemented, not merged at handoff

[PR #850](https://github.com/weirdev/tersus/pull/850) was already open at the blocking snapshot's commit when this handoff was prepared; no merge had occurred. It includes address parsing and formatting, affine socket owners, TCP `Read`/`Write` and half-close, and UDP with explicit truncation. Check exact public usage and caveats in that branch's `tersus/README.md`. Socket-specific errno classification is a separate helper; a version that changed shared `std::io` exceeded the frontend IR cap. The final code kept compiler and runtime seeds byte-identical and did not change budgets.

Recorded local verification: 9,402 corpus cases across 16 shards, all 10 native integration buckets, validator self-check, IR and allocation gates, and two independent reviews. All 17 focused unit cases and the four checked/ordinary TCP and UDP loopback runs passed on the final revision. The extra compiler cold profile exceeded resource limits on both the candidate and the untouched base; their emitted compiler IR was byte-identical. Do not treat this as a passing cold profile or as proof that current `master` has been validated.

## Linux readiness driver — implemented as a standalone prototype

Source: `tersus/lib/std/async/reactor/reactor.tersus`. The explicit owner lazily starts one `epoll` worker on the first arm. Registrations are generation-keyed, level-triggered and one-shot; callbacks run outside the registry lock. Startup keeps internal descriptors above standard input/output/error. The control eventfd is advisory: the worker drains stray counts and rechecks terminal state even if its read consumed the shutdown signal. There is one interest per descriptor. The caller must keep the watched descriptor open until its registration is retired. The driver neither owns application buffers nor polls application futures.

Focused Linux verification included the checked `reactor_freestanding` fixture, three rejection fixtures under `tersus/tests/fixtures/source/reactor`, 100 repeated runs, a descriptor-limit case, and fault injection for stale events, startup fd cleanup, interrupted waits, and stray control events. The hosted pthread path was not qualified. Full reactor bootstrap, corpus, and integration certification are incomplete. Public async TCP/UDP adapters and a default reactor do not exist in this snapshot.

### Open shutdown review

Do not call the reactor merge-ready. One review passed the current source; another raised a potential self-join if the reactor owner can be hidden behind an invariant and an erased closure that is destroyed by a waker on the worker. That second route is a static counterexample, not a compiled reproduction. Simpler direct transfers are refused by `@notSend`, and attempts to consume the reactor from a normal destructor were rejected on the tested compiler because destructor `self` is lent. Neither result settles the invariant/erasure route. Resolve it with an actual reproducer or a narrower verified owner/waker boundary. If worker-thread shutdown is reachable, preserve join-handle and cleanup ownership; just returning an error may still drop a joining handle on the worker. No detach or reaper is part of the checkpoint.

## Next steps

1. Resolve the shutdown ownership question above; add the regression and qualify the driver independently of blocking networking.
2. Recheck future ownership on the new compiler base. On the tested revision, a future carrying an external `&mut` reached an unsupported validation operation with `blockOn`; `timeout` also rejected a borrowed future when its `mem::replace` needed a value known not to hold references. A separate reference-free `Arc` plus atomic one-active-operation lease passed a checked timeout and reacquire test. That is evidence for lease cancellation, not for socket I/O or static exclusion of a close during a pending operation.
3. Define the close/cancel rule and connect the driver to async TCP. The first end-to-end gate is: time out an idle accept without closing the listener, then use the same listener to accept a new loopback client. Follow with duplex TCP and async UDP as laid out in [PLAN.md](PLAN.md).
