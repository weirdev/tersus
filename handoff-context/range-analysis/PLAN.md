> Historical design, 2026-12-27. See [CONTEXT.md](CONTEXT.md) for what was implemented, the ThinLTO metadata correction, and the decision to keep both passes off.

# Tersus MIR: Disjoint List Parameters and Loop Guard Prechecks Implementation Plan

Revision 2, 2026-12-27. This replaces the four-diff design in revision 1, which an adversarial review rejected. The goal is unchanged. The review record is at the end.

## Goal

Make the unchanged flat-list FP64 matrix multiply (GEMM) compile to a fast, vectorized loop automatically, using rules that apply to any function over lists. The compiler must not recognize matrix multiplication, pack tiles, choose a SIMD width, or change floating-point arithmetic. LLVM keeps responsibility for vectorizing.

Two things slow this loop down on MT-225: LLVM can't tell that the input and output lists don't overlap, and range guards run on every pass through the `kk` loop. Fixing only one makes GEMM slower, so the two changes must be switched on together.

## Evidence for this design

Hand-edited LLVM IR from MT-225 (`4bff94f6`), LLVM 21.1.8, native `-O3` + ThinLTO, one pinned EPYC 9D25 core, medians of nine interleaved runs. Every timed output matched, and small sizes matched an independent oracle.

| Variant | 1024² | 1536² |
|---|---:|---:|
| Rust 1.94.0 | 251.5 ms | 883.8 ms |
| MT-225, unchanged | 283.4 ms | 972.3 ms |
| Disjoint-list tags only | 296.1 ms | 1026.8 ms |
| Precheck with fallback only | 305.7 ms | 1065.3 ms |
| Tags, plus the 7 guards provable inside `gemm` removed | 298.2 ms | 1047.7 ms |
| Tags, plus all 10 `kk` guards removed (full control) | 225.6 ms | 782.1 ms |
| Tags, plus precheck with fallback (this plan) | 226.7 ms | 785.1 ms |

The design in this plan is within 0.5% of the full control and about 10% faster than this Rust build. The fallback copy added about 0.6 KB to the binary. The precheck and fallback were written in validated source; the tags and the removal of the last guard were IR edits. No compiler implements either change yet.

## Prerequisites and base

- PR #716 (MT-225, compile-time overflow proofs) must land first. It was open and unmerged on 2026-12-27. Without it, every checked `Int` addition in the inner loop can trap, which blocks vectorization, and none of the numbers above apply.
- Rebase onto current `master` after #716 and re-measure before Diff 2. `opt/arith.tersus`, `opt/inline.tersus`, `emit/operations.tersus` and `emit/functions.tersus` were identical at `3665822e` and `f02a07fb`.

## Diff 0: Fix the existing range analysis

`lib/mir/opt/arith.tersus` gives wrong answers today, on `master` and on MT-225. This is worth fixing even if the rest of the plan is dropped. All three cases below are correct with `replay-no-opt` and wrong with `replay-check-opt`, at `-O0` and `-O2`.

| Program shape | Correct | Actual | Cause |
|---|---:|---:|---|
| `c = i < 10; i = y; if c { if i < 10 {..` | 2 | 1 | The remembered comparison survives reassignment of `i` |
| `x = i + 1; i = y; if x <= 10 { if i <= 9 {..` | 2 | 1 | The remembered addition survives reassignment of `i` |
| Loop that shifts a value through 30 `Int` locals | 1 | 0 | The worklist stops after `nb * 8 + 16` steps and uses unfinished ranges |

- In `evalOneStmtRange`, forget a remembered comparison or addition whenever its result, or any local it reads, is redefined. Cover `Assign`, `Peek` and `AssignRef`, including `i = i + 1`, where the base is redefined by the same statement.
- In `analyzeFunctionRanges`, if the step budget runs out with work still queued, discard every fact for that function, including its return range. Never use a partial result.
- Add the three programs as regression tests.

## Diff 1: Tests that can see these failures

- `tests/integration/opt_replay.py` compiles both sides at `-O0`. A wrong alias tag passes there and fails at `-O2`. Add `-O2` and ThinLTO runs of the same comparison.
- `replay-no-opt` also goes through `assembleOwnedIr`. Produce alias facts only in the optimized path, so the comparison build contains none.
- Add internal switches for each new pass so tests can run neither, each alone, and both.
- Add the unchanged GEMM source, the Rust version, the oracle and the timing harness. `perf_guard` measures the compiler, not generated code, so also add a fixture that fails if the hot loop loses packed FP64, regains an overlap check, or regains a guard.

## Diff 2: Tag disjoint list parameters (switched off)

The rule: inside a function that takes `c: &mut List<T>` and `b: &List<U>`, element accesses through `c` can't overlap element accesses through `b`. Each `List` exclusively owns its whole block (`std/core/types.tersus`), and the caller keeps `b` borrowed for the entire call, so `b`'s block can't be freed or reused while the function runs. This holds for every caller, so it needs no allocation tracking, call summaries or specialized copies.

A function qualifies only when all of these hold in the final MIR, after inlining:

- Exactly one `&mut List` parameter is tagged. Two `&mut` lists can swap storage during the call, so they are excluded.
- Neither parameter is reassigned. A reassigned `b` could point at a list allocated where `c`'s old block used to be.
- The element types have no interior mutability.
- The function isn't async, a closure body, or a standard-library function that works on raw blocks or addresses.

Only tag a load or store whose element address comes directly from that parameter's list. Two shared lists may overlap each other, so claim nothing about that pair. Leave every other access untagged.

Every tagged function must emit `llvm.experimental.noalias.scope.decl` for its scopes at entry. Without it, LLVM can inline the function into a loop, unroll the loop, and treat different iterations as sharing one scope. This was reproduced on LLVM 21.1.8: a valid program that swaps two lists between calls returns `101` instead of `304` at `-O2` and `-O3`. With the declarations it returns `304`.

Write the scopes as inline metadata named after the function symbol, for example `!{!{!"<symbol>.b", !{!"<symbol>"}}}`, instead of numbered nodes. That avoids ID collisions when `combineUnifiedSeed` joins three units, and it needs no change to either chunk splitter (`compiler/bootstrap/materialize.tersus` and `bootstrap/build.sh`). Inline metadata gave the right answer in the swap test. Confirm it through the split ThinLTO path, which currently starts at 2 MiB and needs a test hook.

Regression tests: the swapped-list loop at `-O2`, two `&mut` lists that exchange storage, a reassigned shared parameter, one list passed as two shared arguments, and an element type with interior mutability.

This diff alone makes GEMM about 5% slower, so land it switched off.

## Diff 3: Check loop guards once, with the original loop as fallback

Revision 1 tried to prove the guards could never fail. That can't work for GEMM as written: `gemm` promises nothing about list sizes, the `n * n` relation is known only in `mainBench`, and contracts are removed before the optimizer runs. The three guards that matter depend on exactly those facts.

Instead, copy the loop. Before entering it, check each guard at the first and last iteration. If all pass, run a copy without those guards. Otherwise run the original loop unchanged.

- Handle counted loops with a known start, end and step. A guard qualifies when it compares a value that changes linearly with the loop counter against a value that doesn't change in the loop. The multiplier can be a runtime value such as `n`. A linear value is always between its first and last values, so checking both ends covers every iteration, whatever the sign of the multiplier.
- Overflow in the precheck must select the original loop. Use overflow-reporting arithmetic, never `nsw`. The original loop may exit before its last iteration, so #716's proofs don't cover values computed for that iteration.
- The precheck must have no side effects, and a loop that runs zero times must skip it.
- List lengths must not change inside the loop. Add one small summary, computed from MIR: this callee never replaces, resizes or passes on the list header it received through `&mut`. `accumulate` qualifies because it writes only through an element reference. Unknown, foreign and indirect calls don't qualify, and recursive calls don't unless the whole group does.
- Keep everything else in the copied loop, including other exits, writes, calls and drops, in the same order.
- Limit growth: at most one copy per loop, never copy a loop that already contains a copy, and cap the statement count. Record how many loops were copied and why others were skipped.

Then switch on Diffs 2 and 3 together. If only one can ship, leave both off.

Regression tests: a guard that fails partway through after an observable write, zero and one iterations, negative and zero multipliers, a last-iteration value that overflows when the original loop would have exited earlier, a list that changes length inside the loop, and `break` before the last iteration.

## Acceptance

1. Optimized and unoptimized builds agree on output and on the order of effects and failures, at `-O0`, `-O2` and ThinLTO. Fixtures also check that each pass ran where expected and stayed out where it should.
2. Unchanged GEMM source stays within 3% of the full control and within 3% of Rust, at 1024² and 1536², on the same pinned core. The Rust check alone is too loose: a build that kept seven of the ten guards passed it in the reviewer's runs. Report the default Tersus build separately.
3. Compiler time, allocations and code size stay within the existing `perf_guard` limits.
4. Each compiler diff passes the bootstrap fixpoint and seed checks, `validate-self`, the integration suites, all 16 corpus shards and `perf_guard`, and gets two independent reviews before going to the Merge Train. This plan doesn't authorize implementation, pushes or landing.

## Out of scope

These cases stay unoptimized until a real workload needs them:

- Two or more `&mut` lists, and lists created and used inside one function. Both need the allocation tracking from revision 1. A future version may only tag two allocations as disjoint if neither can be allocated after the other is freed or resized, including across loop iterations.
- Slices, and non-overlapping ranges of the same list.
- Element reads that remain calls, such as `get(b, j)` on `List<Int>`. The load happens inside `listGet`, so the caller can't tag it.
- Choosing the loop shape itself, which belongs to the constant-stride lowering work.

## Review record

The reviewer's verdict was "needs redesign". These findings were checked independently and accepted:

| Finding | How it was checked | Change |
|---|---|---|
| Alias tags without scope declarations miscompile | Reproduced on LLVM 21.1.8 | Declarations required in Diff 2 |
| The range analysis is already wrong | All three programs reproduced on `master` and MT-225 | New Diff 0 |
| GEMM's guards can't be proved from available facts | Read the source; removing the seven local guards gave no speedup | Precheck replaces proof |
| The plan silently depended on #716 | PR confirmed open; `master` still emits overflow traps | Stated as a prerequisite |
| MIR inlining can't reach `accumulate` | Block limit of 3 confirmed in `opt/inline.tersus` | Parameter rule needs no inlining |
| Tests couldn't detect these bugs | `-O0` replay confirmed | New Diff 1 |
| Tags alone slow GEMM down | Reproduced, 4.5% to 5.6% slower | Enable both changes together |

One finding was accepted on reasoning alone: tagging local allocations is unsafe if a freed address is reused. No failing program exists. It no longer affects this plan, and it is recorded under "Out of scope" as a constraint.

One correction to the review: it said only the first and third range-analysis bugs reproduce on MT-225. All three do.

Not checked: threads, custom allocators and closures beyond reading the source, and any build with these passes implemented in the compiler.
