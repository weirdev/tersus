# Non-Haskell Native Component Rebuild Orchestrator (Development Only)

`component-rebuild.tersus` is a freestanding Linux x86-64 Tersus executable
(`--no-prelude --freestanding-checked`) that orchestrates the verified
from-source rebuild pipeline **without Haskell, Python, `/bin/sh`,
`sha256sum`, `curl`, or network access** during the entire traced compiler
subprocess tree.

## Trust & Verification Boundary

1. **Verified SHA-256 manifest (Step 0)**: before launching any tool or reading
   any seed/builtins file, `component-rebuild` hashes all 15 required entries
   (`builtins`, `native-snapshot`, `ownership-handoff`, `mir-moves`, `E0`,
   `link-receipt`, `proof-gate`, `stack-exec`, `validator`, `split-backend`,
   `mir-lists`, `seed-verify`, `runtime-ll`, `checked-shim-ll` or
   `system-shim-ll`, and `/usr/bin/clang`) plus an optional 16th `emit-tool`
   override (used solely for plain LLVM emission, preserving authoritative `E0`
   for link, validation encoding, erasure, prune/expand, mono-ownership, and
   verification) via `std::sys::sha256::sha256FileHex`. Any digest mismatch,
   missing key, or non-`/usr/bin/clang` toolchain path exits `9` with zero
   child execs.
2. **Live source through certified verdicts (Steps 1–6)**:
   - `stack-exec` → `native-snapshot` (standalone `--no-prelude`, or
     default-prelude package with `0`, `1`, or `2` explicit dependency roots
     plus explicit `--std-root`) → `ownership-handoff` → per-unit `mir-moves`
     (`pass finish-lowered`) → `E0` (`pass link`, `merge-copies <N> 0 record`)
     → `link-receipt` → `mir-moves` (`pass check-spawns`) → retained
     `orig-linked.mir3` (SHA-256 recorded before proofs).
   - When `std::core` is present, live Gate 1 proves extracted physical
     `std::core` storage (`extract-native-storage` → `E0 validation-mono-encode
     physical` → `proof-gate --pack-batch` → `stack-exec` → trusted `validator`
     → `proof-gate --check-verdict`). Gate 2 proves the whole unpruned linked
     program (`proof-prep` or `proof-prep-with-storage` → `E0` encode →
     `--pack-batch` → `stack-exec` → trusted `validator` → `--check-verdict`).
     Any refusal exits `3` immediately with zero backend/erase/emit/Clang execs
     and no `program.ll` or `seed.elf`.
3. **Split backend & private link (Steps 7–8)**:
   - Re-verifies `sha256(orig-linked.mir3)` unchanged, runs the split backend
     (`split-without-generic` → ghost erase + merge → prune → `prepare-storage-input`
     + prune or `prune-expand`/`restore` → `plan-storage` + `mir-lists` + checked
     storage link `2 1` when needed → `mono-ownership` + restore → `E0 pass verify`
     `OK\n` → final prune → plain LLVM emit with strict IR check), hashes
     `program.ll`, and links `seed.elf` via `seed-verify --link-seed`
     (`/usr/bin/clang`).
   - Before linking, `seed.elf` is checked absent (`O_PATH|O_NOFOLLOW`: any
     pre-existing file or symlink exits `8` without unlinking it) and then
     journaled as run-owned before spawning `seed-verify`. If the link fails,
     writes unexpected stderr, or fails the nonempty `\x7fELF` check, the
     run-owned `seed.elf` (along with `program.ll` and all intermediates) is
     removed. The ELF magic check is not an audit: independently audit a
     candidate before executing it or substituting it for a prepared tool.
4. **File ownership**: every intermediate is created `O_EXCL` and journaled
   (up to 192 owned paths), and cleanup unlinks strictly the journaled paths.
   An incumbent file that refuses creation is never unlinked or rewritten; only
   a fully successful run releases and retains `program.ll` and `seed.elf`.

## Invocation

Run from a fresh caller-owned mode-0700 directory:

```sh
# 4-arg standalone (--no-prelude), 5-arg 0-dep package (--pkg),
# 6-arg 1-dep package (<dep> <depRoot>), or 8-arg 2-dep package (<d1> <r1> <d2> <r2>):
unshare -Urn env -i PATH=/nonexistent HOME="$home" TMPDIR="$tmp" LC_ALL=C \
  /abs/component-rebuild /abs/manifest.txt /abs/entry-dir entry.tersus /abs/lib/std [--pkg | dep root ...]
```

Exit codes: `0` success (leaving `program.ll` and `seed.elf`), `9` manifest
verification refusal, `7` capture refusal, `8` ownership/move/incumbent
refusal, `4` link/receipt/spawn refusal, `6` proof-prep/encode/pack refusal,
`3` certified validator refusal, `5` split-backend/verify/emit refusal, `1`
link failure, `2` bad arguments or I/O error.
