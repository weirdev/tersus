# `.tests` corpus format

One file per group under `corpus/`. A file is a sequence of cases; a line
starting with `#` before the first `CASE` is a comment and nothing else in the
file is.

Every blob is **length-prefixed in bytes** and followed by exactly one newline
that is *not* part of the blob, so a source containing `END`, `SOURCE`, CRLF,
NUL or any UTF-8 is carried losslessly with no escaping.

```
CASE <name>                       one line, free text
KIND <kind>                       one line
OPT <flag>                        optional, repeatable
OPT arg <n>                       optional, repeatable: a program argument
<n bytes>
EXPECT <n>                        optional
<n bytes>
EXIT <status>                     optional, runtime-fail only: decimal 1..255, no blob
STDIN <n>                         optional
<n bytes>
FILE <relative path> <n>          optional, repeatable (package cases)
<n bytes>
DATA <relative path> <n>          optional, repeatable: a file on disk before the run
<n bytes>
SOURCE <n>                        single-file cases
<n bytes>
END
```

Reading it needs no escaping logic: read a line, split on the first space,
if the keyword takes a blob read the decimal byte count, read that many bytes,
then discard one newline.

## Kinds

| kind | what the runner does | verdict |
|---|---|---|
| `check-pass` | `tersus check <entry>` | exit 0 and stdout `OK` |
| `check-fail` | `tersus check <entry>` | non-zero exit, and `EXPECT` (when present) is a substring of stderr |
| `run-eq` | `tersus run <entry> <args>` | exit 0 and stdout equals `EXPECT` exactly |
| `run-fail` | `tersus run <entry> <args>` | fails at any stage (capture, elaboration, validation, backend, build, or the program itself), and `EXPECT` (when present) is a substring of that stage's error or the program's stderr |
| `runtime-fail` | `tersus run <entry> <args>` | every stage through launch succeeds, the program exits non-zero, `EXPECT` (when present) is a substring of its stderr, and, when `EXIT` is present, the program exited normally (not killed by a signal) with that status |
| `assumptions-eq` | `tersus assumptions <entry>` | stdout equals `EXPECT` |
| `pkg-check-pass` / `pkg-check-fail` / `pkg-run-eq` / `pkg-assumptions-eq` | the same, over the `FILE` tree with `app/main.tersus` as the entry | as above |

Use `runtime-fail` for a program that must compile and then fail while it
runs; `run-fail` also passes when compilation fails, so it is for errors
caught before the program starts. A `runtime-fail` case needs a non-empty
`EXPECT`, an `EXIT`, or both, and an empty `EXPECT` is refused: a trap that
prints nothing (`intrinsic::trap(n)` exits with status `n`) is pinned with
`EXIT n`. `EXIT` matches only a normal exit, so `EXIT 139` does not match a
program killed by `SIGSEGV`. `DATA`, `STDIN`, and `OPT arg` apply to `run-eq` and `runtime-fail`
alike.

The runner builds programs in checked mode (`--freestanding-checked`) only
when `tersus test` itself is given `--freestanding-checked`; otherwise, as in
CI, cases run unchecked.

## Options

| option | meaning |
|---|---|
| `no-prelude` | pass `--no-prelude` before the command |
| `arg <n>` | append this argument after the entry file |

`STDIN` is written to the program's standard input. `DATA` files are written
into the directory the program runs in before it starts (the files it reads),
and `FILE` holds the sources of a package case; both are byte-exact, so a
file of all 256 byte values round-trips.

## What `run-eq` expects

A freestanding `tersus run` prints what the program wrote, then the value it
returned rendered as `Cli.renderValue` / `MirEval.renderMirValue` render it,
then one newline — and prints nothing at all when the program wrote nothing
and returned nothing:

| value | printed |
|---|---|
| `Int` | the decimal digits (`42`) |
| `Bool` | `true` / `false` |
| list | `[1, 2, 3]` |
| struct with fields | `Name { f: 1, g: true }` (no type arguments) |
| struct without fields | `Name` |
| enum variant with fields | `Enum::Variant { f: 1 }` (no type arguments) |
| enum variant without fields | `Enum::Variant` |
| a string | its struct, e.g. `std$string$string$String { bytes: [97, 98] }` |
| function | `<function>` |

So `EXPECT` for `run-eq` is the whole stdout including that final newline.
