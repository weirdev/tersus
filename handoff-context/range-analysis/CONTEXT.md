# Tersus optimizer handoff

These are source snapshots, not merged changes or new PRs. The two correctness fixes are independent. The three GEMM commits form a separate stack; both optimizations are **off by default**.

| Work | Git branch | Head | Tested parent or base |
|---|---|---|---|
| MT-485: Preserve sound integer range facts | `handoff/mt/MT-485-range-analysis-soundness` | `e4829fcbe356775341c3712d98fece503f87744f` | `40dd32d03cdfc4a1f22c046bc85d1818cfc69ee3` |
| MT-577: Invalidate stale Boolean facts in CFG simplification | `handoff/mt/MT-577-cfg-peek-bool` | `cd6f70a84670cfdf3afc6543aad1da5f40f63b02` | `f5dcc94c1b19bb6d0585fe5fb037f8b06dd61a32` |
| Diffs 1–3: Experimental list alias scopes and loop guard prechecks | `handoff/work/5b0e7c14/gemm-opt-in` | `22da7087a51b6262dfbfe3b353cf312777a4e4b4` | `f5dcc94c1b19bb6d0585fe5fb037f8b06dd61a32` |

The GEMM stack consists of `9fefc681bf305fa56e25308040699f3e7e096414` (differential replay and benchmark), `319c9ce79a299def829309d418ffef60d91d712c` (opt-in alias scopes), and `22da7087a51b6262dfbfe3b353cf312777a4e4b4` (opt-in loop guard prechecks). The public commit IDs reflect rewritten commit messages; the source trees and bootstrap pins are unchanged. The generated LLVM seed files are not part of these branches. Regenerate them from the appropriate public base with the repository bootstrap process, and verify the recorded hashes. Rebase and re-certify before landing; the results below describe the tested bases, not current master.

## Correctness fixes

- **MT-485:** Forget remembered comparisons and additions when an operand or result is written, and discard the entire function's range result when the worklist budget is exhausted. The patch also tightens byte-widening and address-taken handling and unifies return-block range replay. All nine focused regressions failed before the fix and passed at `-O0` and `-O2` after it. T1 and T2 matched; the runtime pin was unchanged, `validate-self` passed, and all 8,775 corpus cases passed. Several integration and cold bootstrap timing failures also reproduced on the base; this was not an all-green configuration.
- **MT-577:** A scalar `Peek` can overwrite a Boolean or borrow it mutably. The CFG optimizer now forgets the old value before folding branches. Three verified-MIR cases returned `23` instead of `17` on the old optimized build and now return `17`. T1 and T2 matched, runtime was unchanged, `validate-self` passed, all 9,372 corpus cases passed, and all 94 integration entries passed. Deterministic performance guards passed; unpinned phase timings varied.

## Experimental GEMM stack

The reviewed stack is opt-in via `replay-check-opt list-noalias loop-precheck`; either switch also runs alone. Standard builds and `replay-no-opt` do not run either pass. The combined tests exercise both option orders, exact outputs and effects, and real production chunk splitting at `-O0`, `-O2`, and split ThinLTO. T1 and T2 matched, the runtime was unchanged, and `validate-self`, 9,372 corpus cases, and 96 integration entries passed. IR and allocation limits passed. Bootstrap resource results varied; failed runs and passing retries are distinct results.

The distinct LLVM metadata domain in Diff 2 is required: inline named scopes with entry declarations alone still miscompiled a swapped-list case under explicit split ThinLTO on LLVM 21 and 23. The fixed form returned `304` instead of `101`. Diff 3 uses an overflow-safe first/last check for a conservative subset of ascending unit-step loops and keeps the original loop as fallback. It versions at most one loop per function. In GEMM the passes compose across a versioned caller and a separately tagged leaf. Do not assume the versioned function itself is eligible for tags.

Both passes together beat Rust at 1024² and 1536² and removed the runtime overlap dispatch and all ten target guards from the packed fast loop. They did not reliably meet the 3% limit against the diagnostic full control at 1024². In the final 30-trial pinned run, full control was 226.600 ms (cap 233.398 ms), enabled CLI output was 233.560 ms (+3.07%), and a scratch edit that removed two redundant precheck branches was 233.841 ms (+3.20%). Every checksum matched; the edit left the packed body and its extra stack reads unchanged. Cold bootstrap exceeded its resource limits on the enabled build, disabled build, and clean `f5dcc94c`; the matched comparison did not establish an activation-specific regression. Separately, the enabled prototype failed profile IR equality because it emitted unused alias declarations for an untagged module. The failed activation prototype and scratch edit are not part of the handoff stack.

## Resume here

1. Rebase and re-certify the two correctness fixes separately. Do not bundle them with GEMM just to move the stack.
2. A possible sibling bug remains in `lib/mir/opt/copies.tersus`: copy forwarding may replace a saved Boolean with an alias that is read after a mutable `Peek` borrow updates the original. This is a source-review finding, not a reproduced defect. Start with one optimized-versus-unoptimized replay; only patch if it reproduces.
3. Keep the GEMM passes disabled. Resume activation only with new performance evidence, after the integer range fix lands. Preserve the 3% control and Rust criteria at both sizes, restore profile IR equality without breaking combined seed metadata, and pass existing bootstrap limits. The two-check trim did not justify more tuning.

[Historical implementation plan](PLAN.md). Its prototype timing and inline-only metadata assumptions are superseded by the implementation findings above.
