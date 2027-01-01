# Tersus Send/Sync — Phase 2C.1 spike results

> Historical plan snapshot. See [CONTEXT.md](CONTEXT.md) for the current branch map and resume steps. Recovery archives and scratch files mentioned here are not included.

**Dec 28, 2026 — complete. Record the original binding before F0 type serialization.** For both bounded captures, `templateReference` receives a zonked type with an explicit, compiler-resolved `System` region. `tyToCodecType` omits that region from named types before lowering. The typed linked MIR we inspected has the original call and operand identities, but not the explicit binding. Do not recover it from the short type spelling, `@$r`, or the runtime key. No implementation, policy, bootstrap pin, or queue change was made.

## Matched comparisons

Fixture: `BOUNDED_CAPTURE_SOURCE` from `12195ee0:tersus/tests/integration/check_pack_origins.py`, SHA-256 `e2971b97d9a73d439bb67e8598aa0ec0d07073514699bca0aa663a798890d35d`. The original fixture calls `wrap<T: NoRef + Send>` with `[19]` and then `"abc".toString()` and returns `42` if both closures run. Linux x86-64, Clang/LLD 23.1.3.

| Compiler source | Compiler seed SHA-256 | Runtime SHA-256 | `check`, `owned`, `run` in both worker modes |
|---|---|---|---|
| Historical parent `ef6db366d2deefcea8fd320a0cf0d49f88a34658` | `580c1ac137256e85563c6ebd6cd9f2b4b4b9a22dca50469c966b7bab3f2f7f3e` | `5cbc1f1da3f94c8120ae02b837acd6c13502cb24d1eb64b98d618bf6dfa89efa` | All exit 0; `run` prints `42`. |
| Draft `12195ee02f340c96d52536e05d65989d058c3d5e` | `3e9c4ef95d70627e25751f0482387385b6fffa61de891eda28f9706ffe36f908` (fresh single-stage build, not a fixpoint certificate) | Same as parent | All exit 1 with `SendClosureOnce specialization is missing its typed pack binding`, on the first `List` edge. |
| Current `master` `fc9e77415a918cf392784f0739d0381d8c67c550` | `8cb7750d25e9ab4e1c0f5cd0d495748c8a169b606a52e4ae218d3f8b4e6038f0` | `6cd077242b8aefa5fe93d15f0b00d248d4ba7b30f3967aa8a7aa1d27fdf0cc99` | All exit 0; `run` prints `42`. |

Using the same bounded producer and isolating each call, `check` on the parent accepted both payloads in both modes. The draft refused each independently with the same diagnostic naming its own `wrap[...]`, so the `List` failure is not masking a passing `String` implementation. No-dump runs used `TERSUS_INPROC_WORKERS=0` and `1` with trace off; profiles confirm subprocess and typed worker modes, respectively. `owned` emission still uses the framed path. Pass dumps and the edge probe below are separate from those no-dump runs.

## Evidence by stage

Source positions below are for the historical comparison unless marked otherwise; `ef6db366` and `12195ee0` are identical under `lib/elaborate`, `lib/parser`, `lib/data`, and `lib/std`.

| Boundary | `List<Int>` | `String` |
|---|---|---|
| Resolved call, directly observed in `lib/elaborate/traits.tersus:templateReference:4793` | `type=std$core$types$List region_type_id=10222 resolved_id=10222 kind=System` | `type=std$string$string$String region_type_id=10282 resolved_id=10282 kind=System` |
| Fresh F0 replay and user `finish-lowered` input | `instance "wrap[std$core$types$List<Int>]" "wrap" 1 type named "std$core$types$List" 1 type int`; caller local `1` has that same short type | `instance "wrap[std$string$string$String]" "wrap" 1 type named "std$string$string$String" 0`; caller local `5` has that same short type |
| Linked worker source and actual erase input | Caller local `1` still has no region argument; producer `1298` and thunk `1315` now have `sizeparams 1 "@$r" typeparams 0`, with `region rparam "$r"` on their typed payload | Caller local `5` still has no region argument; producer `1299` and thunk `1316` have the same region-only header, with `region rparam "$r"` on their typed payload |
| Real runtime-storage handoff and monomorphizer replay | `main` block `0`, `call const fn "wrap[std$core$types$List<Int>]" 1 copy 1 2 1`; recorded key `types=0 sizes=0`. Its producer's block `0` pack targets the retained thunk, also with an empty key. | `main` block `2`, `call const fn "wrap[std$string$string$String]" 1 copy 5 6 3`; recorded key `types=0 sizes=0`. Its producer's block `0` pack targets the retained thunk, also with an empty key. |
| Specialized MIR | Producer/thunk retain `1298`/`1315`, now with `sizeparams 0 typeparams 0`; this is identity, not a typed region binding. | Producer/thunk retain `1299`/`1316`, likewise with `sizeparams 0 typeparams 0`. |

**Where selection happens (source trace).** For the list literal, `lib/elaborate/calls.tersus:valueType:316–326` starts with a fresh region; the enclosing bounded call uses `lib/elaborate/traits.tersus:templateCallSeeded:3977–3992` to default against the active caller region and zonk `T`. For `String`, the literal starts borrowed and `Str::toString` allocates; its generic call defaults its context region in `lib/elaborate/expr.tersus:genericCall:5918–5928`. The outer `wrap` gets the resulting owned, resolved `String`. `lib/elaborate/state.tersus:defaultRegions:2335–2342` writes the frontend substitution. These are decisions of the typed compiler, distinct from the later runtime default. The scratch instrumentation observes the common post-resolution point, not the individual writes to the region substitution table.

**First loss of the explicit binding.** `lib/elaborate/out.tersus:tyToCodecType:621–631` takes the omit branch for a named type if `allRegionsSystem` is true. `lib/elaborate/state.tersus:allRegionsSystem:4391–4401` requires an actual region argument, resolves it, and checks its kind. The instrumented frontend replay of the exact user F0 request observed both `RegionSystem` arguments and emitted a **byte-identical** F0 reply to the uninstrumented frontend (`51eaf061e65e0d8555f210f91708ac43b4b1ba5e74d14df04dc0ecf4082f06bd`). That reply already had `List … 1 type int` and `String … 0`, rather than an explicit `region rsys`. This is an omission at typed serialization, **not** a loss first introduced by the storage eraser. The linked instance name also omits System; it is not a substitute for a per-call binding.

**Why the late passes cannot fill that gap.** `lib/mir/copies/keys.tersus:stripRegionsInKeyTySpanInto:175–190` removes region arguments from the copy key; `lib/mir/copies/transform.tersus:plainCopyHeader:450–474` introduces synthetic `@$r` for the generic copy. The prepared erase input still has that formal and the same shortened caller operands. The runtime key is empty for both edges, and `lib/mir/mono/functions.tersus:monoInstantiateWithDefs:1636–1642` supplies defaults for remaining region formals. That makes a usable storage instantiation; it does not establish what the caller selected. The draft's retained branch in `lib/mir/origins/workerpacks.tersus:workerTypedInstance:361–364` correctly leaves the original template unresolved instead of borrowing those defaults, so qualification cannot approve the dependent captures.

## Decision for the detailed subplan

**Record the evidence while still in the frontend, before the type codec boundary.** Start with the resolved bounded call's zonked substitution at the `templateCallSeeded` → `templateReference` handoff. Record the original typed argument and the position of its region within `T`, tied to the actual call operation; the later copier can map it to the synthetic `@$r` it creates. Do not try to capture `@$r` at F0: it does not exist there yet. Do not key the evidence by the instance name alone: multiple calls can share that name. Preserve the original binding separately from the compact storage type and runtime key, and audit the copying and handoff consumers in the next subplan. No need to change the compact named-type codec globally just to transport worker evidence.

The corresponding current-base paths are `lib/elaborate/templates.tersus:templateCallSeeded:65` (zonking at `175–180`) and `:templateReference:1059`, with the same omission in `lib/elaborate/out.tersus:tyToCodecType:607–617`. Current-base acceptance was measured; the per-stage dynamic trace was the matched historical pair. This spike did not establish a wire format, a rewrite-stable call identifier, function-value/cross-module recovery, or shared-instance policy. Those remain for 2C.2 and 2C.3.

## Reproduce the evidence

Private archive: `local-archives/send-sync-phase2cd-drafts/2c.1-spike-evidence.tar.gz`, SHA-256 `54741fee4b5edc3f66c1bed949e66f27c97000187a1207cf7e9b6b3e387fd8b7`. It contains the exact scratch scripts, fixtures, replay request, MIR slices, and logs. `build.sh` builds the matched seeds and the one-stage draft; its seed pins remain in scratch. These were the core commands (repo roots, seeds and isolated caches are set by the scripts or the corresponding checkouts):

```sh
bash scratch/2c-spike/build.sh
python3 scratch/2c-spike/compare.py base
python3 scratch/2c-spike/compare.py current
python3 scratch/2c-spike/compare.py draft
python3 scratch/2c-spike/isolated.py
```

With `p=scratch/2c-spike`, run the historical parent `check - < "$p/bounded.tersus"` once with `TERSUS_INPROC_WORKERS=0` and `TERSUS_DUMP_PASS_DIR="$p/probes/base/dumps"` to capture the user F0 request. The saved request is `17323_73_fe_elaborate.req`. With the parent runtime seed and `TERSUS_INPROC_WORKERS=0`, replay it with the historical parent and the scratch frontend probe and compare bytes:

```sh
req="$p/probes/base/dumps/17323_73_fe_elaborate.req"
"$p/bin/base-tersus" replay-pass fe "$req" -o "$p/probes/base/f0.reply"
# In the scratch ef6db366 worktree, apply the saved frontend-only instrumentation.patch.
# From that scratch worktree's tersus/ directory:
bash "$p/build-frontend-probe.sh"
"$p/frontend-probe-out/tersus" replay-pass fe "$req" -o "$p/frontend-probe-out/f0.reply" \
  2> "$p/frontend-probe-out/replay.log"
cmp "$p/probes/base/f0.reply" "$p/frontend-probe-out/f0.reply"
```

To reproduce `edges.log`, with the historical runtime seed and `TERSUS_ROOT` pointing to the draft's `tersus/` directory, build `edge-probe.tersus` using the historical parent with `-O1 --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" build "$p/edge-probe.tersus" -o "$p/bin/edge-probe"` from that directory, then run `"$p/bin/edge-probe" "$p/probes/draft/dumps/storage-worker.mir"`. The probe calls the unchanged `monomorphizeWithEdges(program, false, true, …)` on the runtime storage extracted from the actual framed `check` request; it observes edges, not transfer acceptance.
