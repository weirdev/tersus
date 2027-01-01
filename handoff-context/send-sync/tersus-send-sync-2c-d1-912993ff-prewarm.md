# MT-481 — Dec 30 pre-warm on `912993ffa1da`

> Historical plan snapshot. See [CONTEXT.md](CONTEXT.md) for the current branch map and resume steps. Recovery archives and scratch files mentioned here are not included.

Requested base: `912993ffa1da5d8d9eaae7f8f32480a22d9934fe`. D1 source candidate `c9174018b0b082fada765f27a31949eff9e81767`; pinned candidate `a4a6a79394e350e7136812865f0dc6198b544038`. Seed SHA-256 `54bc605c4a182c44e8cc9b54082a56b1f316f7a294b0d5894622456962122475`. No runtime or budget pin changed.

The pre-warm used the previously validated preview's bounded decoder offsets and separate MIR 2 suffix-strip helper. The one merge conflict was in `monoInstantiateWithDefs`: preserve the upstream `instFn` path and clear `boundRegions` in its metadata. Independent diff-only review found no blocking issue. Standalone `link copies` and typed/framed duplicate-site agreement are follow-ups before relying on sites, not active D1 behavior.

Lean Stage B: all three units emitted and validated; combined T1 equaled T2 byte-for-byte. Formatter passed on 17 changed `.tersus` files. Strict-base performance lint, `check-ir` (including memcpy and zero structural `clone.*`), `mir_passes_and_cli:checked`, `protected_payload_units:checked`, `check-alloc`, and `validate-self` (`eb24ea9f0c9d1d10`) passed. `frontend.ll` was 58,746,940 bytes, leaving 917,034 bytes below the unchanged size cap of 59,663,974 bytes. The verified bundle and seed replaced the older staged pair in `staging/MT-481/`; the old pair is backed up. The coordinator received `PREWARMED` with the cold RSS failure below. No direct push or PR.

## Cold frontend gate still fails on this worker

On the same Linux node and with the same T0 and four validator workers, cold frontend RSS was **8,588,056 KiB on clean base** and **8,611,656 KiB on D1** against the unchanged **8,400,000 KiB cap**. D1 was 23,600 KiB higher in this pair. Clean base also exceeded the cap, so D1 did not introduce the baseline failure; neither result clears cold CI certification. Scope: this was a cold A/B comparison on this Linux worker, not GitHub CI. Master advanced to `4bda78a7` while the pre-warm ran; no result is claimed on that base.

Private logs: `local-archives/send-sync-phase2c-d1/mt481-912993ff-prewarm-logs.tar.gz`.
