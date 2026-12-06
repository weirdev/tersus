# Native Ownership Handoff Probe (Development Only)

`dev/ownership-handoff/` implements the native Tersus ownership-transport
handoff matching Haskell `AstData.readOwnershipFactsBytes`,
`Lowering.withFacts`, and `PackageCompile.uncoveredTypes` by reusing the
existing Tersus AST arena reader (`data::reader::parseAstLines`,
`OwnershipFacts` root) and MIR3 codec (`mir::full::full`).

It does not alter production Haskell callers, `lib/` sources, or bootstrap
seed pins.

## Modes (`driver.tersus`)

1. **Live package reply** (`tersus-elaborated 1` on `stdin`): consumes the
   complete reply from `dev/native_snapshot` (`native-snapshot`), decodes each
   module's raw MIR3 and optional `tersus-ast 2 ownership` block, runs
   `applyOwnershipHandoff`, and emits framed canonical checked per-unit MIR3
   (`checked-units <N>` / `unit "<pkg>" (some "<sub>"|none) <lines>`).
2. **Single unit** (`pass ownership-handoff "<mod>"` on `stdin`): reads
   `mir <M>` followed by `ownership none` or `ownership data <K>`, runs
   `applyOwnershipHandoff`, and prints canonical checked MIR3 (or prints the
   exact diagnostic on `stderr` and `1` on `stdout`, matching `dev/mir-moves`).

## Verification (`ownership-handoff-test`)

Builds and audits three freestanding checked binaries through the full linked
source proof gate (`validationRefusals (oneMarkerEach linked)` +
`auditFreestandingBinary`):
1. `native-snapshot` overlay (`dev/native_snapshot/*`)
2. `ownership-handoff` (`dev/ownership-handoff/{handoff,driver}.tersus`)
3. `mir-moves` (`dev/mir-moves/driver.tersus`)

Runs live end-to-end differentials on unmodified
`dev/stack-exec/stack-exec.tersus` + `lib/std` (exact checked per-unit MIR3
before `finishLowered`, then native `mir-moves` vs `packageLinkInputs` with
explicit `progCaptureStorage` accounting) plus focused refusal controls
(absent vs checked-empty ownership, malformed ownership AST, multiple protocol
providers, missing concrete and generic local coverage, and imported vs
declared/nested/instance `definedHere` filtering).

```sh
stack run ownership-handoff-test
```
