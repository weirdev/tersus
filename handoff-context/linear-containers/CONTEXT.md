# Linear runtime containers: restart here

**Snapshot: 2027-01-01 UTC. These are recovery branches, not releases.** The nine queued changes are distinct from their newer rebase previews. Four existing PRs were open for precheck at handoff. None of these snapshots establishes a merge, full GitHub CI, or working `List<Thread<Int>>` support. The source gate for conditional custom `Drop` remains closed. [PLAN.md](PLAN.md) gives the intended language rule, implementation order, acceptance cases and follow-on containers.

## Original queue

These are exact public backup branches. The PR links point to the original precheck heads, not the preview branches below. A quota waiver is not a successful review. Check current repository and train status before resuming work.

| Queue backup on GitHub | Commit | Depends on | Precheck |
|---|---|---|---|
| `handoff/mt/MT-568-runtime-conditional-drop-domains` | `0a99df627e75e435f9a209495af1a197043f849c` | — | [#853](https://github.com/weirdev/tersus/pull/853) — quota waiver |
| `handoff/mt/MT-570-runtime-conditional-drop-reader` | `91016d63bb541c03b7360da36e1855aed71d3893` | 568 | Not opened |
| `handoff/mt/MT-572-runtime-conditional-drop-interface-tests` | `029478c4a82a686b8142a911365d5c64d8fc2ea4` | 570 | Not opened |
| `handoff/mt/MT-575-runtime-conditional-drop-handoff` | `68b95fe2e62af4c38922ee4de0f2d48bc751eff0` | 570 | Not opened |
| `handoff/mt/MT-578-runtime-conditional-drop-printer` | `1d0c59206738428fecde18f37de05d3263743bb3` | 575 | Not opened |
| `handoff/mt/MT-579-runtime-conditional-drop-bounded-tests` | `9d1b73d1dafd3647401db193a3ceae773da0e084` | 578 | Not opened |
| `handoff/mt/MT-582-runtime-list-finish` | `5a57f367b178e653a2fc1f2ce8ee696583429cc0` | — | [#854](https://github.com/weirdev/tersus/pull/854) — quota waiver |
| `handoff/mt/MT-592-runtime-call-destination-loans` | `a3d848a29c4858ad9376e3dfa4152da0f501abc4` | — | [#855](https://github.com/weirdev/tersus/pull/855) — quota waiver |
| `handoff/mt/MT-596-runtime-thread-drop-liveness` | `fe8bf1335d693b6b94182ca3dbda9da03ecef953` | — | [#856](https://github.com/weirdev/tersus/pull/856) — clean precheck |

**Dependencies:** 568 → 570 → 575 → 578 → 579. Item 572 depends only on 570. Items 582, 592 and 596 have no queue dependencies. Do not apply a queue branch and its corresponding preview twice. The two thread changes share code at the terminator check; see the overlap branch below.

## Source branches for resuming work

Use these exact branches to inspect the latest handoff code. A row with a numbered parent depends on the *preview* of that item. Other rows identify their original base explicitly. History is sanitized; compare source trees, not just commit IDs. The compiler pins below are checksums in source, **not** uploaded bootstrap releases. Test-only tips inherit the parent pin. Two explicitly marked drafts have no matching build of their own.

| Branch | Commit | Base or parent | Compiler pin (prefix) |
|---|---|---|---|
| `handoff/work/6a05e029/mt-568` | `f6cff882a8b0f757efed4f2ce6bddf74b1aec7e7` | `d9e60aeea45a` | b6015360edc0 |
| `handoff/work/6a05e029/mt-570` | `51c6989206ad13bcdb9b5868be86a7de60f7e168` | `mt-568` | e9de7fa1581d |
| `handoff/work/6a05e029/mt-572` | `2e71e5638fb3176d75a74144b7c371ad052e0d9f` | `mt-570` | e9de7fa1581d |
| `handoff/work/6a05e029/mt-575` | `5ccdea5325e061d7b4ac5f59c24372209c96d93d` | `mt-570` | 3756ece279b2 |
| `handoff/work/6a05e029/mt-578` | `7698437c2a7d08aa6fa400218efef22e46d210cb` | `mt-575` | 9e046adcdcf9 |
| `handoff/work/6a05e029/mt-579` | `52633dfae5adabb9d42bbd5b7edca63fe57f0734` | `mt-578` | 9e046adcdcf9 |
| `handoff/work/6a05e029/mt-582` | `0bca7c893fc9520851336c46b90bf01b82f66065` | `a49e9c5de699` | b01909c11488 |
| `handoff/work/6a05e029/mt-592` | `b615c1b138a55d48e07ecdbd702dbaf69d7d8a25` | `d9e60aeea45a` | 292fb25e1f43 |
| `handoff/work/6a05e029/mt-596` | `225633aaa9f758acf5012cbad229d0b94e825964` | `d9e60aeea45a` | 2967e1280faa |
| `handoff/work/6a05e029/local-handle-moves` | `78c6c05dbe3e9cd4a53bdb40f87b499ad2a56e54` | `mt-596` | 8837649def47 |
| `handoff/work/6a05e029/loan-overlap` | `3baa0c94872c39a369cfdbed8bfe09a615b2f89f` | `d9e60aeea45a` | 22b10b753527 (inherited; rebuild) |
| `handoff/work/6a05e029/drop-verdict` | `dbb549750edee4be435655657629a26788800cb6` | `91016d63bb54` | e7aff2647a70 |
| `handoff/work/6a05e029/drop-moves` | `240b5d30767f100477291356140e78bb1b5a7bb7` | `drop-verdict` | e7aff2647a70 (inherited; rebuild) |
| `handoff/work/6a05e029/list-specimens` | `a77242792ece039b5312273b571580c064f3ca1d` | `e88b9a2eeb94` | 89513e36d7d4 (unchanged) |

The original conditional stack and the thread-liveness preview start from different ancestors. The verdict prototype branched from the original MT-570 reader, not from the preview printer. Each source snapshot is for a particular base. Rebase and generate a new matching seed before using a different base.

## What was verified

- **MT-568–579:** The classifier, metadata reader, handoff adapter, frontend printer and import fixtures are groundwork. Ordinary execution still rejects conditional records. The original compiler changes passed bootstrap fixpoints, self-validation, corpus and integrations. Absolute cold compiler RSS exceeded the local limit on the old candidates and their matched parents. No budget change. On `d9e60aee`, the four compiler previews each had T1 = T2 and passed IR checks. Their recorded pins are used here. The test-only 572 and 579 previews were checked with the base compiler. The revised 568 fixture proves its counters stay in range and checks both the explicit bound and the default `Drop`. Both `--with-context` and `--with-drop-domain` passed with the preview compiler. That fixture correction is carried into the descendant previews; the assembled stack did not get a new full run. Preserve the `UnitMeta` move on the map path and build definitions outside the scratch arena when rebasing 578. The handoff fixture checks actual worker delivery and rejects extended frames rather than executing them.
- **MT-582:** The original `List::finish()` precursor passed 9,234 corpus cases and 93 integration suites. Its old compiler and runtime seeds were unchanged. The old local cold RSS limit failed on both sides. The `a49e9c5d` rebase required a new compiler pin; T1 = T2, focused list tests (10), docs (137), self-validation, IR, formatting, lint and allocation checks passed. Keep the new list documentation, not the old paragraph.
- **MT-592:** The original checked 9,409 cases and 10 integration buckets. The warm emitter timing was 121.68 s against 120 s; clean-cache T2 passed at 108.88 s. The matched candidate invocation passed but the same-binary control failed, so no speedup was established. On `d9e60aee`, both profiles, fixpoint, IR, validator, 2,942 selected corpus cases, 12 integration jobs and 24 check/build controls passed. The non-pin delta was unchanged.
- **MT-596:** The original fixed redundant type walking after a measured 23.1% allocation increase in the first implementation. The corrected original passed 9,241 corpus cases and 93 integrations. On `d9e60aee`, 9,562 corpus cases and 96 integrations passed, as did the bootstrap and budget checks. The timing run had competing work. The final documentation and test follow-up passed separately. The projected poll test checks exactly the carried loans in both join orders; a field entry is not proof of complete attribution. The whole-owner fallback is deliberate.
- **`loan-overlap`:** Source-only merge aid on `d9e60aee`, not a release candidate. Both application orders produced the same source tree. A diagnostic build passed 571 targeted tests and both checker-state suites. This branch predates the last MT-596 poll fixture refinements and retains the parent pin. Use it to resolve the overlap, not as a substitute for both final patches. Keep the raw successor-live set distinct from effective liveness including pending drops. Retain both test functions, imports and calls. Repin and recertify the result.

## Unfinished work

- **`local-handle-moves` (Slice 3 v2) is not certified.** Both reviews requested changes. The published tree `f1c0f30d9ace2e600ae01d81a0a7f33836eac3c8` passed compiler and runtime fixpoints, self-validation, unit tests, 9,615 corpus cases, 96 integration suites, documentation, lint, formatting, memory, IR, all 19 allocation budgets and both timing comparisons. The 53 new cases also passed separately in checked mode. Against the MT-596 preview alone, `moves_cache` made 5.3% more allocations and `moves_check` made 0.2% more. The combined comparison against `d9e60aee` gave +5.3% and +0.7% respectively. No measurable build-time change was established. The emitter used 62,622,677 of 62,809,702 bytes.

  The suite did not distinguish five issues identified by source review. Add a direct checker-state assertion for each: distinguish direct and carried loans, including poll receivers; keep consumed handle operands live through assignments and replacements; account for handles in block-backed wrappers without destructors; check return origins before narrowing `from` sources; and preserve loans through erased callable captures. Measure the last change separately. Per-owner tracking may delay release for multi-part aggregates. General helper writeback through lent storage and shared interior-mutable cells remains separate. Keep the 48 safe helper controls and the safe early-remainder case.
- **`drop-verdict` (V)** separates the typed verdict from move enforcement. It uses `Selected`, `Absent`, `Malformed` and `Recursive`. Production move entry points remain closed. The verdict-only build reached T1 = T2 and passed 9,238 corpus cases across 16 shards, all 10 integration buckets, fresh self-validation, lint, formatting, IR, allocation checks and the opt-in verdict overlay. It still needs independent review. Recheck the old associated-type assumptions on current master. A projection without positive evidence is not permission to drop. The earlier unsplit implementation failed review; do not resume from it.
- **`drop-moves` (M)** applies the next experimental move rules on V. This draft is not ready to use as a compiler. Its pin is inherited from V, not a new verified M pin. Verify the conditional-hook body's independent field obligations, precise agreement at by-value calls, malformed and recursive evidence, generic contexts, variant consistency, async specifications, and explicit discharge. In particular, observation alone must never consume a value. Decide how fieldless cases are consumed before enabling them. The opt-in overlay passed 18 verdicts, four undecidable shapes and 15 refused move shapes. It checks transfer, await, recursion and metadata with synthetic MIR. In particular, the await case alters the state declaration after lowering; this does not show source acceptance. No new M compiler seed was built. Rebuild and repin M, run the full gates and obtain independent reviews before relying on this draft.
- **`list-specimens`** holds example inputs under `handoff-context/linear-containers/specimens/`, outside the test manifest. They are intended results for future support, not proof that the feature works today. Start with the growth/drain example, the early return of the remainder, and the cross-module worker. Pair them with the ordinary controls and all the refusal cases. Never count an early type-eligibility rejection as proof of the intended ownership diagnostic.

## Restart sequence

1. Fetch the published queue and work refs. Inspect the live master, open PR heads and existing queue before making new branches. The documentation branch starts at `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`; this is not an assigned base for the other changes.
2. Use a separate worktree for each assigned base. Reapply one logical change at a time in dependency order. For compiler work use the matching base compiler and runtime first, then emit and check the new seeds. Do not assume an unreleased checksum can be downloaded. Use `AGENTS.md` and `tersus/PERFORMANCE.md` at that revision. Keep bootstrap files, builds and raw logs out of source control except for the repository's normal pins.
3. Confirm exact import and wire contracts with the appropriate `scripts/check-impl-header-integration.sh` modes (`--with-context`, `--with-drop-domain`, `--with-drop-candidate`, `--with-drop-only`), `scripts/check_drop_reader.py` and `scripts/check_drop_producer.py`. For V and M use `scripts/check_conditional_drop.py`; the controls use synthetic metadata, not production permission. Check provisioning of every manual fixture separately from the integration manifest.
4. Finish the typed verdict, move, specialization, validation and cleanup work and the transfer checks in [PLAN.md](PLAN.md). Keep the source gate closed until the ordinary and linear cases agree end to end. Then implement the list slice, followed by the iterator, box and map work. Nothing in this handoff changes proof collections or synchronization protocols.
