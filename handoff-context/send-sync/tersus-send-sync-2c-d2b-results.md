# D2b — link/copy proof metadata (Dec 30)

> Historical plan snapshot. See [CONTEXT.md](CONTEXT.md) for the current branch map and resume steps. Recovery archives and scratch files mentioned here are not included.

Base: queued D2a `MT-527` at `9ddc3d2c`. No D2b submission, seed pin, budget change, or Send/Sync enforcement.

## Verified call-site transport slice

- Link computes per-site intersection for duplicate units and functions. It does not mutate cached programs, use proof evidence for structural equality, accept a previously linked claim, or retain an orphaned call. A site number stays local to its caller across payload-arena compaction; the actual call and caller definition anchor it.
- Copy transport carries the selected `CopyKey` and pre-copy caller through the exact terminator rewrite, splitting, and absorption. After registration it checks caller/template/target definitions and the exact synthesized region formal. Standalone copies keep dropping proof metadata. Missing, inlined, or ambiguous occurrences do not become linked facts.
- Checked tests passed for all six duplicate-unit input orders, duplicate functions across different units, and a later cache reuse. Focused copy tests exercised split/absorption and ten drop conditions.
- E1 emitted **60,458,378 bytes**; profile peak **7,119,208 KiB / 7,200,000** on a warmed diagnostic rerun. All split/unified `check-ir` checks passed. The validator diagnostic found that the original optional-trailer guard did not establish an index bound; replacing the disjunction of equality tests with an explicit range cleared it. This is not a fully cold or converged D2b certification.
- The combined, list-only and string-only fixtures retained the exact **2/1/1** linked sites. Distinct duplicate calls and the speculative loop retained their sites; nested, borrowed and trait-default cases stayed empty. The real typed opcode 3 helper checked both caller ID fields before it serialized the worker response. Both normal worker modes printed `42`, and ordinary MIR was byte-identical to D2a.

## Field and projection work

An independent slice captures closed closure field types before F0 omits `System` and writes `originalfields 1 ...` after `assumes`. Standalone checked fixtures verified the real cross-module `makeJob<F>` field `nums` and a shared-receiver field `xs`, validated malformed inputs, proved metadata stripping, and tested duplicate intersection and cache preservation. The integrated field-wire build is separate from the verified call-site slice. Generic binding contexts, use-site projection witnesses, and linked producer/thunk lineage are not yet established by that slice. Do not treat fallback or compact types as proof.

The closed-field slice is also integrated locally. The cross-module `makeJob<F>` field `nums` and the shared-receiver field `xs` retained the original `List<Int, System>` in both link/copy modes, and both final proof outputs passed strict readback. Ordinary MIR carried no `originalfields` row. The integrated call-site probe passed all eight cases again, with byte-identical ordinary MIR and `run=42` in both modes. The combined draft emitted all three units and passed IR, memcpy, clone, and unit RSS/validator-time guards: C1 **18,320,489 B / 4,453,948 KiB**, F1 **58,924,045 B / 8,613,616 KiB**, E1 **60,573,658 B / 7,151,500 KiB**. These are one-stage preview measurements with the diagnostic compiler and fresh unit caches, not converged or promoted assets. Formatting, strict performance lint, and the 17 runner tests passed.

The separate opt-in lineage patch captures raw projection inputs before normalization and matches `wrap[List<Int>]` to its actual copied thunk with the same allocator formal. It was verified in isolation; the normal compiler does not call it and it has no wire record. Still open: preserve the original associated-type result (current `assoctype` rows already omit its region), record generic binding contexts, and carry exact producer/thunk and projection evidence in the linked proof. Trait-dispatched copy keys and `spawnTask` operands are not represented. Do not start D3 or treat these inputs as proof of a projection result.

## historical recovery

`local-archives/send-sync-phase2c-d2b/d2b-integrated-wire-and-lineage.tar.gz` contains the combined source/test patch (`d2b-integrated-wire.patch`, SHA-256 `f4310eeea44ceae062904e21777b1a30233e228b2a530b9abeffa69bebf70307`), the optional `2-lineage.patch` (SHA-256 `74b65ac884e33d8e27134868f9ccd5e9eec8d2a005a83c8bf1eb2a512cb2cc1d`), preview seed `08e97c721986...`, and logs. Apply the lineage patch separately; the integration manifest hunks overlap the combined patch. The preview used the same production code before its final formatter pass.

`local-archives/send-sync-phase2c-d2b/d2b-core-tested-and-wire.tar.gz` contains `d2b-core-tested.patch` (SHA-256 `1c5b9d968b1e18b9077e8bfc5da9ce1a6637d388817c86c4878947f10bf7611f`), the separate field-wire patch, integrated core E1/probe logs, and typed helper source. The core smoke seed was `0cba9276f3870baf5e15ff012236c46a52c145e5971dea394ccc7614ee503d49`; it is not a new project pin. Working trees: `scratch/d2b` and `scratch/d2b-wire`.
