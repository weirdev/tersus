# T1 borrow oracle · correction 4 · private · 2026-12-31

**Identity loss no longer drops the enclosing lock.** With only `19.n.x` kept, both explicit widening and a ninth reborrow in the other arm retain dependencies `19`, `19.n` and lock `19`. Neither exposes a target, hole, exclusion, access alternative or dependency on `19.n.x`. A real stored load still freezes the route. Python observations only.

## Read-only replay

Mac, Python 3.14.11+meta, standard library. Run separately, in order, one process per probe. The first command **must exit 1 and print the recorded failures**. Do not chain these commands with `&&` or discard the first status. `routes.py` exits 2 on different log bytes. No command below records files or writes bytecode.

```sh
cd handoff-context/borrowed-key-maps-provenance/oracle
(ulimit -t 20; python3 -B routes.py --base)  # 1: C3 red.log, 4179/4287
(ulimit -t 20; python3 -B routes.py)         # 0: C4 green.log, 4287/4287
(ulimit -t 20; python3 -B verify.py)         # 0: C4 run.log, vectors, patch and checksums
```

For the original recording, each command had `--record` appended **inside** the subshell. The first ran before editing the copied model. The probe imports the chosen sibling's `oracle` and `narrow` together, verifies the model path and runs the same assertions in both cases. `red.log` and `green.log` preserve stdout (examples, first mismatch in each failing family and counts). `verify.py` checks the saved red counts, not a live red run. Use the first command for live red. Old test CLIs own their old log names; run them through `verify.py`, not separately with `--record`.

| SHA-256 | File |
|---|---|
| `2ab4de7ba3de1d55748bbc3a67c1fe41cf7953169863193df908cf6c86ea9e7b` | C3 SHA256SUMS |
| `c5abba41af19524fc7d2a3faf81d1d69bcfd4af82f2e1c63abc533e421e3816e` | C3 oracle.py |
| `a2da15891d7cea0f726b9b6a8e4c7e31978c457c6ac251fa4039411ee587d72e` | C3 source.patch vs C2 |
| `36f7f919938fb2f8afac7d4a76f9c1af583cff55dee7e3f2e7126dfeafaf5ea6` | C4 oracle.py |
| `2d0d1ec179be43fda5c5c649505a2ffa8957d172c23c7f53f17157b2c8650c21` | C4 source.patch vs C3 |

`(ulimit -t 20; python3 -B ../correction-3/verify.py)` also exited 0. The C4 verifier pins and checks the C1–C3 manifests and every listed digest. C3's `laws.py`, `witness.py`, `controls.py`, `adversarial.py`, `narrow.py` and `compose.py` are byte-identical here. `source.patch` is the unified Python delta (`oracle.py`, new `routes.py` and `collision.py`, `verify.py`), not a compiler patch. `SHA256SUMS` covers all other C4 files, including this note.

## Paired evidence

`i = narrow.fixture()` supplies opaque exclusive `19` and shared opaque `i → 19.n` together, then selects i. Starting at `other = ref('b','7')`, run `other = project(other,str(j),())` for `j in range(LIMIT)`. Each next projection below uses site `q`, suffix `('x',)` and filter `t == '19.n.x'`.

| Input | C3 | C4 |
|---|---|---|
| Project `widen(i)` | Empty | Hidden: deps `19 19.n`, lock `19` |
| Project `join(i,other)` or its reverse | Empty | Same hidden result |
| Project each arm, then join, either order | Visible `19.n.x`, deps `19 19.n 19.n.x`, lock `19` | Unchanged |

The split case still has a visible row because i alone did not overflow. It is a control for the **restriction**, not an assertion that visibility commutes with global identity loss. With i independently hidden first, both orders and separate projections give equal states. The filter on `7.x` keeps only `7`. Re-entry, re-widening and a further `.y` do not restore access. No `.x` is appended to the independent enclosing guard at `19`.

## Why the filter and walk differ

C3 used one moving or fixed place for two decisions. Making every opaque edge direct would recover the filter, but incorrectly drop current owner contents outside the suffix. C4 keys a hidden zero-bit cell by `(probe, walk, motion)`. `keep` tests the probe. `contents` and the cycle worklist use the walk. Only visible rows can contribute retained targets, holes or exclusions. Neither coordinate is added to the carried bounds by projection.

| Identity or correspondence | Probe | Current owner walk |
|---|---|---|
| Direct root, lineage lost | Advance | Advance |
| Opaque root of a reference, lineage lost | Advance | Stay at the supported owner |
| Enclosing guard, erased named supplier, opaque pool of an unselected carrier, or correspondence lost | Fixed | Fixed |

An actual stored load, unsupported projection or lost path freezes both coordinates **as they stand**, even when different. A request beyond the place limit freezes at the last complete probe; a later shorter suffix cannot resume it. Ordinary pack/select round trips preserve the route. Selecting through an unmatched ancestor or truncating a prefix does not. Only `state` binds one producer's fresh restrictions; no lookup in neighboring rows, backing sets or current contents reconstructs an enclosing source. The carrier check is the reference-shape precondition (declared fields or named suppliers), not a match on target or mode. A missing mode on a real occurrence discharges a conservative lock at its old place before hiding. An excluded or absent occurrence creates no such guard. Receiver, contributing-root and slot exclusions still apply independently.

**Counterexample to moving both coordinates:** a stale opaque `19.n` has lock `1`, enclosing `31` and backing `77`. Current `19.n.r` locks `4`, while `19.n.x.y` leads to `2`. After `.x`, keeping only `4` retains `1 31 4 77` locked and `19.n` shared. The direct control misses `4` as intended; a stored route retains it. Keeping `2` through the opaque route retains the current replacement and the stale restrictions. `1 → 99` is never followed merely because `1` is backing. A graph back edge can supply a real `19.n.x.y` dependency; a filter alone cannot.

## Audit and limits

`routes.py`: 108 failing comparisons on C3, none on C4. The 432 filter checks cross six ordered arm choices on each side (opaque, direct, stored, missing mode, excluded, absent), two successive projections and six filters. The 3,600 owner checks use those same pairs and steps, five contents modes, cycle off/on and five filters. All 3,600 passed **before and after**. `vectors.json` (`T1-c4`) includes the actual paired examples, counts, all filter rows and the exclusive/no-cycle owner rows. The other graph cases run live. The prior vector payloads are compared in full after translating the three old context examples from `[place,direct]` to `[place,place,motion]`; no old effects are remapped.

`collision.py` adds one closed factor to the five unchanged families. Six independently tagged arms probe `19.n.x` with different walks or motions; two share the same route. Across 63 nonempty subsets the literal delivery table checks five observations each after `.y`. The existing law checker tests 63 states, 3,969 ordered pairs and 250,047 ordered triples for closure, least upper bounds in the tag-inclusion order, join laws and pack/selection parity. The original five families, all earlier green checks, mutants, stores, graph and authority controls still run. The factors are separate, not a Cartesian proof.

**Finite domain:** fixed finite root, field and definition-site alphabets, well-formed dot-free tokens, at most eight field steps and eight parent sites. For P bounded guard prefixes and T bounded places, the walk is a prefix of the probe. Direct has one possible walk per probe; filter and fixed have at most nine each. Thus at most `19 × P × T` hidden keys, each with two finite place sets and at most one bounds pair per contributing root. The worklist still has two visibility channels per input and visited place, revisited only as finite inherited bounds grow. No histories or new access alternatives. This is a size bound, not measured compiler cost.

Inputs supply the typed suffix, reference vs carrier shape, stored-load indication, producer occurrences, filter and closed pre-call owner graph. A missing root is terminal unless required; a missing projection on a supplied owner is not a known empty. The model does not infer those facts, validate arbitrary malformed inputs, prove general distributivity across unsupported or differently shaped inputs, or establish MIR reachability, verdict parity or compiler certification. All new files are private to this directory. No earlier snapshot or compiler edits.
