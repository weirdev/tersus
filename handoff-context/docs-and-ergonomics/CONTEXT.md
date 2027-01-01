# Writing Tersus and integer ergonomics

Snapshot: 2027-01-01 UTC. Repository: [weirdev/tersus](https://github.com/weirdev/tersus). This context branch contains documentation only. The arithmetic implementation lives on the code branch below, not on this branch's master parent.

## What to resume

**MT-576 is queued, not merged.** [PR #839](https://github.com/weirdev/tersus/pull/839) was open as a precheck against `precheck-base/MT-576`, not against current master. Its head matches the archived code. Do not infer a successful master build or active CI from that PR. The two implementation reviews and local certification apply to the archived tree only. There are no additional uncommitted documentation or arithmetic changes.

**MT-558 is complete.** [PR #816](https://github.com/weirdev/tersus/pull/816) merged the writing guide, repository guidance, executable documentation and 47 modernized examples. Do not replay those commits. MT-576 builds on that exact tree and updates 19 examples further.

## Revision map

| Ref or historical revision | Commit |
| --- | --- |
| `master` at this snapshot, parent of `handoff/context/docs-and-ergonomics` | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` |
| `handoff/mt/MT-576-feature/integer-ergonomics` (canonical backup) | `8b16ff11b5c933b53881cce2f9fe0874bdecd2b0` |
| `feature/integer-ergonomics` (PR #839) | `8b16ff11b5c933b53881cce2f9fe0874bdecd2b0` |
| `handoff/work/222a5033/feature/integer-ergonomics` (handoff alias, same code) | `8b16ff11b5c933b53881cce2f9fe0874bdecd2b0` |
| `precheck-base/MT-576` and PR #816 merge on `master` | `e3795542bba811247079e0766fbc9875b67d79f1` |
| `docs/writing-tersus` (historical PR #816 head; branch retired) | `4a18dca300b24199181aabaf4e3eada827664285` |

The arithmetic tree is `c3d8378a0e646fb760c402405031630c229b35cb`. Both revisions of the writing guide have tree `64f963223195a7fd598a61907c71ed677aa8b573`. For the code and rationale, see the [arithmetic plan](ARITHMETIC.md) and [documentation plan](WRITING.md).

## Next steps

1. Fetch the archived code and latest master. Compare the archived head to `e3795542bba811247079e0766fbc9875b67d79f1`. Use that whole delta when porting; some intermediate commits depend on later fixes. Keep the archive unchanged.
2. Reconcile against the new base. A read-only `git merge-tree --write-tree --name-only` preview at `e88b9a2e` reported ten conflicting paths, all under `tersus/`: `LANGUAGE.md`, `bootstrap/tersus.sha256`, `lib/data/intrinsics/intrinsics.tersus`, `lib/elaborate/{consteval,expr,exprmethods,exprnumeric,proofs}.tersus`, `lib/parser/syntax/syntax.tersus` and `lib/validation/inspect/driver.tersus`. This was not a rebase or a build. Rerun the preview for any later base.
3. Keep master's compact intrinsic tables rather than restoring duplicated rows. Check every parameter list used by `lib/mir/encode/specs.tersus`. Preserve the parser's module alias tracking without resurrecting the removed predicate table. Keep master's proof-block composition, callee resolution, constant-pattern support, async and diagnostic changes. Check imports even in automatically merged files. Re-test `fits` in predicates, `forall`, implications and scoped proof blocks.
4. Master added positive variant implication forwarding (`bc4225d5`) and a product rule (`de363cae`) after the arithmetic base. Retest direct `Some` assertions and unwrapping before retaining that caveat in `LANGUAGE.md`. Check the quotient/product rule for overlap, especially strict bounds with a negative divisor. Do not weaken proof obligations to resolve conflicts.
5. Bootstrap on Linux x86-64 from the new base's verified compiler and runtime seeds, regenerate both pins as needed, and verify convergence. The archived `.ll` files are not Git blobs. No release tags for the two archived pins were visible at this snapshot. Do not assume that checking out #839 alone provides a cold build. See `AGENTS.md`, `tersus/bootstrap/build.sh` and `tersus/PERFORMANCE.md`.
6. Rerun the checks in [ARITHMETIC.md](ARITHMETIC.md). The original results are not evidence for a port to a newer compiler. Leave publishing and merging separate from recovery.

## Certified seed checksums on the archived tree

- `tersus.ll`: `6fca08e3290fcf9e9e0fd9cb0183f57f6063625bcf561d5059f66fd5c5783bbd`
- `runtime.ll`: `a76eb90d4776691b255180eb2b198fd6946504626d00cac894217e8ad931fc69`
