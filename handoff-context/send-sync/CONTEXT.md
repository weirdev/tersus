# Send/Sync handoff

Snapshot: December 31, 2026. The branches below are recovery snapshots, not an instruction to merge. No pull request or CI run was created for this handoff.

| Work | Branch | Commit | State |
| --- | --- | --- | --- |
| D1: proof-MIR codec | [`handoff/mt/MT-481-send-sync-phase2c-d1-proof-codec`](https://github.com/weirdev/tersus/tree/handoff/mt/MT-481-send-sync-phase2c-d1-proof-codec) | `a4a6a79394e350e7136812865f0dc6198b544038` | [PR #820](https://github.com/weirdev/tersus/pull/820) is the existing precheck PR. Rebase and certify on the next assigned base. |
| D2a: capture the source binding | [`handoff/mt/MT-527-send-sync-phase2c-d2a-bound-region-sites`](https://github.com/weirdev/tersus/tree/handoff/mt/MT-527-send-sync-phase2c-d2a-bound-region-sites) | `9ddc3d2cee5dadbb0f6561257e555e16c9ee7375` | Locally certified on the D1 snapshot; depends on D1. Only the cold frontend RSS ceiling changed, from 8,400,000 to 8,650,000 KiB, with owner approval. |
| D2b: linked calls and closed fields | [`handoff/work/9b8dc999/send-sync-phase2c-d2b`](https://github.com/weirdev/tersus/tree/handoff/work/9b8dc999/send-sync-phase2c-d2b) | `6b49bd920f8f113302fd6aac44706f78c6478e63` | Local WIP on D2a. The integrated preview passed targeted tests and unit checks, not a full fixpoint/certification. |
| D2b: optional lineage prototype | [`handoff/work/9b8dc999/send-sync-phase2c-d2b-lineage`](https://github.com/weirdev/tersus/tree/handoff/work/9b8dc999/send-sync-phase2c-d2b-lineage) | `b56b8b60c4a82af40f3ee433e1183ddf5751d463` | Experimental extension of the D2b branch. The prototype passed isolated tests; the combined branch was assembled for recovery and has not been certified. Normal compiler paths do not collect this lineage. |

## What has landed

- Phase 1: checked worker closure box ([#629](https://github.com/weirdev/tersus/pull/629)).
- Phase 2A: compiler-derived markers and pack-origin diagnostics ([#638](https://github.com/weirdev/tersus/pull/638), [#651](https://github.com/weirdev/tersus/pull/651)).
- Phase 2B: concrete worker checks and erasure support ([#712](https://github.com/weirdev/tersus/pull/712)).
- Phase 2C is still in progress. Production transfer enforcement is off. Phases 2D, 3, and 4 are not complete.

## How to resume

1. Reconcile D1 and D2a with the current base. Keep their dependency. D2a's seed converged at `a52fce6901d4e0ac4d1bc913c25e67d9a2171cad139fb4e970dabdbe88e3526e` on the recorded base; recertify after a rebase.
2. Finish D2b by preserving the original associated-type result before its region is compacted, tying it to the original declaration and generic binding context, and writing exact producer/thunk and projection facts to proof MIR. The current code retains the expected two combined call sites, one per isolated case, and the original `List<Int, System>` closure fields through strict readback in both worker modes. Ordinary MIR is unchanged. The prototype preserves projection inputs and exact thunk identity only in memory; it does not prove the original projection result.
3. Implement D3a (production erasure receipt checks) and D3b (provenance). Keep qualification and enforcement off until their acceptance gates pass. Phase 2D still needs a storage-versus-contents distinction and callback-store effects. Phase 3 depends on 2C and 2D, and Phase 4 follows Phase 3.

The [overall plan](tersus-send-sync-implementation-plan.md), [Phase 2C subplan](phase2c_late_worker_bindings-subplan.md), and [D2b verification notes](tersus-send-sync-2c-d2b-results.md) are archived below this directory. Historical references to recovery archives and scratch commands document how earlier results were produced; those archives, artifacts, and binaries are not committed here.
