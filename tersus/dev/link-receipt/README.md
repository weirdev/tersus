# Native Link Receipt & Post-Link Spawn Check Probe (Development Only)

`dev/link-receipt/` enforces the host `Link.hs` invariants natively over MIR3
(`mir::full::full`) right after `E0 pass link`, before handing the verified
linked MIR3 to `mir::moves` `pass check-spawns`:

1. **`checkedReceipt`** (`Link.hs:156-160`):
   - `linked.checked == anyInputChecked` (refuses lost or invented checked
     ownership transport with `"the linker changed checked ownership transport"`).
   - `linked.protocols == leftBiasedUnion(input.protocols)` (refuses altered,
     dropped, or reordered protocol providers with
     `"the linker changed checked protocol providers"`).
2. **Explicit cached-library prefix** (`Link.hs:74,95`):
   - Only units at index `0 .. libCount - 1` carry trusted cached `std`
     library provenance; a module named `std::thread` or `std::core` in `own`
     (`index >= libCount`) never confers library status.
   - Collects `bounded` function names from explicit cached `std::thread`
     units and frames the exact `pass check-spawns\nprogram <N> "<fn>"...`
     request for native `mir-moves`.
3. **Non-dropping `progCaptureStorage` guard** (`Link.hs:83-93`):
   - If an explicit cached `std::core` library unit is present (`index < libCount`)
     and the linked program contains any `packclosure` instruction, refuses
     instead of silently dropping host-only `progCaptureStorage` metadata.

On any receipt refusal, prints the exact diagnostic to `stderr` and `1` to
`stdout` with no MIR forwarded downstream.

## Verification (`link-receipt-test`)

Builds, proves (0 refusals via `validationRefusals (oneMarkerEach linked)`), and
ELF-audits `link-receipt` (checked allocator), `ownership-handoff` (checked
allocator), `mir-moves`, and `native-snapshot`, plus audits pinned `E0`. Runs
the live unmodified `dev/stack-exec/stack-exec.tersus` + `lib/std` pipeline
(`native-snapshot → ownership-handoff → mir-moves → E0 pass link → link-receipt
→ mir-moves pass check-spawns`), compares the resulting canonical linked MIR3
byte-for-byte against `PackageCompile.lowerCompiledPackage`, and stops before
proof preparation, erasure, emission, or publication. Also runs synthetic
negative controls for lost/invented checked ownership, altered/dropped/wrong-
precedence protocol providers, failed spawn validation with explicit cached
`std::thread`, unprivileged `std::thread` in `own` (`libCount=0`), and cached
`std::core` + `packclosure` capture-storage refusal.

```sh
stack run link-receipt-test
```
