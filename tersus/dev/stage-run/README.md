# Native post-`finishLowered` stage runner (development only)

`stage-run.tersus` is a freestanding Linux x86-64 Tersus executable that
orchestrates the native compiler pipeline without GHC, Python, or `/bin/sh`.

## Modes

### 1. Prepared-MIR mode (12 arguments)

Starts from an already linked/prepared checked MIR3 file:

1. Loads the trusted `builtins.ast` and prepared MIR3 into memory, writes
   `proof-batch <lines>\n` + `builtins.ast` + prepared MIR3 to a private input
   file, and runs `proof-batch`.
2. Runs the certified `validator` on the `proof-batch` output.
3. Enforces the proof gate in Tersus: requires exit status `0`, empty stderr,
   and exact stdout `0 -1 -1 -1\n0\n`. On refusal, forwards validator verdict
   bytes to stderr, removes transient files, and exits `3` without launching
   `erase-intake`, `E1`, `seed-verify`, or Clang.
4. Only after proof acceptance, prepends `erase-prepared\n` to the same
   in-memory original unpruned MIR3 and runs `erase-intake`; requires exit `0`,
   empty stderr, and trailing `\n0\n`, strips the `0\n` footer, prepends
   `pass mono-ownership-emit verify\n`, and runs `E1` to emit `program.ll`.
5. Hashes `program.ll` in Tersus with `std::sys::sha256` and runs
   `seed-verify <ir-sha> <abs-ir-path> --link-seed <rt-sha> <abs-rt-path> <shim-sha> <abs-shim-path> /usr/bin/clang`
   to link `seed.elf`.

### 2. Finished-units link-to-ELF mode (`--link-units`, 20 arguments)

Extends the pipeline upstream from two already-finished MIR3 units:

1. Reads both finished MIR3 units in dependency order and frames a
   `pass link` / `merge-copies 2 0 record` request with `unit "<pkg>" some "<mod>" <lines>` / `unit "<pkg>" none <lines>` headers.
2. Runs native `E0` (`pass link`) to produce `linked.mir3`, checking exit `0`,
   empty stderr, nonempty output, and checked `tersus-mir 3\n` framing. On
   failure, forwards any `E0` stderr, removes `linked.mir3`, and exits `4`
   with zero downstream launches.
3. Prepends `verify-mir3\n` to the linked MIR3 and runs checked `mir3-verify-dev`
   (`verify-intake`), requiring exit `0`, empty stderr, and exact stdout `OK\n`
   before proof. On refusal, forwards any verifier stderr, removes `linked.mir3`,
   and exits `5` with zero downstream launches.
4. Feeds that exact in-memory linked MIR3 directly into steps 1–5 of
   prepared-MIR mode (`proof-batch` → certified `validator` → `erase-intake` →
   `E1` → `seed-verify --link-seed` → `seed.elf`).

### 3. Native validation-encode mode (`--validation-encode`, 12 arguments)

Replaces the narrow scalar `proof-batch` + `builtins.ast` + `erase-intake`
path with `E0`'s full 24-module native MIR3 validation encoder
(`pass validation-mono-encode`, present in pinned `emitter.sha256` from
`587d879e` onward):

1. Reads `validation.mir3` (`validationView False` checked MIR3 — no
   `builtins.ast` required), prepends `pass validation-mono-encode\nprogram <lines>\n`,
   and runs `E0` to specialize validation generics and encode every proof frame
   (collections, `String`/`List`/`Box`, structs, enums, borrows, loops,
   mutual recursion, user rewrites, pointer/bitwise ops).
2. Strictly parses `OK <count>` and every `ENTRY "<name>" <bytes>\n<payload>\n`
   record in Tersus (rejecting `ERR`, truncated frames, or trailing bytes with
   exit `6`) and writes `<count>\n<payloads>` for the validator.
3. Runs certified `validator` (optionally via `--stack-exec` so `prlimit64`
   raises `RLIMIT_STACK` in the same PID with zero `/bin/sh`) and enforces the
   strict proof gate (`exit 0`, empty stderr, exact stdout `0 -1 -1 -1\n0\n`;
   exit `3` on proof refusal with zero backend/Clang launches and no `seed.elf`).
4. Only after proof acceptance, passes either the same in-memory
   `validation.mir3` (when `<backend.mir3>` is `-`, for non-collection programs)
   or the post-`MirLists` `<backend.mir3>` (for collection/prelude-enabled
   programs such as `examples/modules`) to `E1` (`pass mono-ownership-emit verify`)
   to emit `program.ll`, hashes `program.ll` with `std::sys::sha256`, and runs
   `seed-verify --link-seed` to link `seed.elf`.

### 4. Optional `--stack-exec` validator wrapper

Prefix any mode with `--stack-exec /abs/stack-exec` to invoke `validator`
through the freestanding `dev/stack-exec` launcher, which raises `RLIMIT_STACK`
via `prlimit64` and `execve`s `validator` in the same PID with no `/bin/sh`.
Wrapper failures (such as exit `127` on a missing validator) fail closed before
emission/erasure and leave no `seed.elf`.

## Scope & Remaining Host Responsibilities on `587d879e`

Upstream of `E0` `pass validation-mono-encode`:
- Filesystem snapshot capture and `F0` elaboration (`Modules`, `PackageCompile`)
- Per-module `finishLowered` move/loan checking (`MirMoves`)
- Link-receipt checked ownership/protocol and spawn/capture provenance checks (`Link`)
- `oneMarkerEach` and `validationView False` (`sourceContainerView`,
  `verifyCaptureEffects`, boxed-signature check in `SelfHostedMir`)

Downstream of certified proof acceptance before `E0` `pass mono-ownership-emit verify`:
- Non-collection programs can pass `-` and feed the same checked MIR3 directly
  into `pass mono-ownership-emit verify`.
- Collection/prelude-enabled programs (using `List`/`String`/`Box`) still
  require `eraseGhosts` (`withoutGeneric`, `abiView`, `pass erase`,
  `mergeErased` in `MirHousekeeping`) and `MirLists.lowerLists`
  (`prepareForNative`) to lower logical collection ops into calls to validated
  `std::core::storage` helpers until native `MirLists` lands inside the emitter.

Pre-built checked tools, certified `validator`, and finished/prepared MIR3
inputs remain host-prepared outside the measured native chain. This driver
proves that `E0` (`pass validation-mono-encode`) → `stack-exec` + certified
`validator` → strict proof gate → `E1` (`pass mono-ownership-emit verify`) →
in-Tersus SHA-256 → `seed-verify --link-seed` → audited `seed.elf` runs in
freestanding Tersus with zero GHC, Python, `/bin/sh`, `sha256sum`, or `curl`.

## Build

From a private scratch directory (using locally pinned seeds):

```sh
tersus-exe --no-prelude --freestanding-checked build dev/stage-run/stage-run.tersus -o /private/stage-run
```

## Invocation

Run from a fresh caller-owned mode-0700 working directory.

Prepared-MIR mode:
```sh
/private/stage-run \
  /abs/builtins.ast /abs/native.prepared.mir3 \
  /abs/proof-batch /abs/validator /abs/erase-intake /abs/E1 /abs/seed-verify \
  "$rt_sha" /abs/runtime.ll "$shim_sha" /abs/tersus_entry.ll /usr/bin/clang
```

Finished-units link-to-ELF mode (`-` denotes root module `none`; `--stack-exec /abs/stack-exec` is optional):
```sh
/private/stage-run [--stack-exec /abs/stack-exec] --link-units \
  app geo /abs/app::geo.finished.mir3 \
  app -   /abs/app.finished.mir3 \
  /abs/builtins.ast \
  /abs/E0 /abs/verify-intake /abs/proof-batch /abs/validator /abs/erase-intake /abs/E1 /abs/seed-verify \
  "$rt_sha" /abs/runtime.ll "$shim_sha" /abs/tersus_entry.ll /usr/bin/clang
```

Native validation-encode mode (`-` reuses in-memory `validation.mir3` for non-collection programs):
```sh
/private/stage-run [--stack-exec /abs/stack-exec] --validation-encode \
  /abs/validation.mir3 <-|/abs/native.mir3> \
  /abs/E0 /abs/validator /abs/E1 /abs/seed-verify \
  "$rt_sha" /abs/runtime.ll "$shim_sha" /abs/tersus_entry.ll /usr/bin/clang
```

Exit codes: `0` on success (leaving `program.ll` and `seed.elf`, plus
`linked.mir3` in `--link-units` mode), `4` on link refusal, `5` on structural
`verify-mir3` refusal, `6` on `validation-mono-encode` refusal or malformed
frame response, `3` on proof-gate refusal, `125`/`126`/`127` on
`stack-exec` launcher failure, `1` on digest mismatch / Clang link failure, `2`
on invalid arguments, missing inputs, collisions, or I/O errors. Transient
`stage-*` files are removed on all paths; preexisting incumbents are left
untouched.

## Verification

```sh
unshare -Urn python3 -B dev/stage-run/test-stage-run.py \
  /private/stage-run /abs/builtins.ast \
  /abs/import-valid/native.prepared.mir3 /abs/import-false/native.prepared.mir3 \
  /abs/finish-inventory/import-valid /abs/finish-inventory/import-false \
  /abs/E0 /abs/verify-intake /abs/proof-batch /abs/validator /abs/erase-intake /abs/E1 /abs/seed-verify \
  /abs/runtime.ll /abs/tersus_entry.ll [--stack-exec /abs/stack-exec]
```
