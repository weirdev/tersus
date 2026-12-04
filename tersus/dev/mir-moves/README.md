# `dev/mir-moves` Differential Probe

Standalone MIR3 driver for the native `mir::moves` pass (`tersus/lib/mir/moves/`), used by `TestMirMoves` to verify parity against Haskell `MirMoves.finishLowered` and `MirMoves.checkSpawns` without altering production `MirMoves.hs` or `lib/mir/emit/emit.tersus`.

## Request Framing

The driver reads newline-delimited MIR3 records from `stdin` via `data::reader::reader::readRecords` and requires an exact two-token command header on line 1:

- `pass moves` (or alias `pass finish-lowered`)
  - Line 2: `program <N>` (exact two tokens; `<N>` is the number of MIR3 payload lines that follow)
  - Lines `3 .. 2 + N`: checked MIR3 payload (`writeCheckedLowered`)
  - Trailing name-profile lines (`nameProfilePrefix`)
  - On acceptance: prints position-stripped MIR3 to `stdout` (exit status 0, empty `stderr`).
  - On refusal: prints the diagnostic to `stderr` and `1` to `stdout` (no MIR output).
- `pass check-spawns`
  - Line 2: `program <N> "<libFn1>" ...` (quoted library function names)
  - Lines `3 .. 2 + N`: linked MIR3 payload (`programData`)
  - Trailing name-profile lines (`nameProfilePrefix`)
  - On acceptance: prints MIR3 to `stdout`; on refusal: prints the diagnostic to `stderr` and `1` to `stdout`.

Unknown commands, extra tokens on line 1 (e.g. `pass moves extra`), malformed `program` headers, tokenization failures, and record read errors are refused with a diagnostic on `stderr` and `1` on `stdout` (no MIR output).

## Record Size Cap

Input reading uses the shared `data::reader::reader::readRecords` helper (`lib/data/reader/reader.tersus`), which enforces a **1,000,000-byte per-record cap** (`readRecord`). Inputs containing a single line longer than 1,000,000 bytes are refused cleanly with a `stderr` diagnostic and `1` on `stdout`.
