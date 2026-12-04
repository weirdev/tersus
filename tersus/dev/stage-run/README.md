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

### 3. Optional `--stack-exec` validator wrapper

Prefix either mode with `--stack-exec /abs/stack-exec` to invoke `validator`
through the freestanding `dev/stack-exec` launcher, which raises `RLIMIT_STACK`
via `prlimit64` and `execve`s `validator` in the same PID with no `/bin/sh`.
Wrapper failures (such as exit `127` on a missing validator) fail closed before
erasure and leave no `seed.elf`.

## Scope & Remaining Host Responsibilities

Per-module `finishLowered` (move/loan checking) and link-receipt spawn/capture
provenance for richer (non-scalar or library-bearing) programs remain host
responsibilities upstream of finished units; pre-built checked dev tools
(`verify-intake`, `proof-batch`, certified `validator`, `erase-intake`),
`builtins.ast`, and finished units remain host-prepared inputs. This driver
proves the entire post-`finishLowered` native link-to-ELF pipeline runs in
freestanding Tersus with zero Haskell or shell.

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

Exit codes: `0` on success (leaving `program.ll` and `seed.elf`, plus
`linked.mir3` in `--link-units` mode), `4` on link refusal, `5` on structural
`verify-mir3` refusal, `3` on proof-gate refusal, `125`/`126`/`127` on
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
