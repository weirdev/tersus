# Native Proof Preparation & Certified-Validator Verdict Gate (Development Only)

`dev/proof-gate/` advances the cold-rebuild dev pipeline from the verified live
linked MIR3 (`dev/link-receipt`) through `Pipeline.oneMarkerEach`,
`SelfHostedMir.validationView False`, pinned `E0` validation encoding, strict
`dev/stage-run`-style frame packing, and certified-validator verdict acceptance
via `stack-exec` — stopping right after the verdict (no erasure, emission, or
publication).

## Components

- `proofprep.tersus`: reuses `mir::full::full` and `mir::full::tokens`
  (`boxedClosureInFullRows`, `envEnd`, `keyOrder`, `intsEnd`, `typeEnd`,
  `namesEnd`):
  - Implements exact `Pipeline.oneMarkerEach` order (`main` blocks in ascending
    numeric `BlockId` order, then functions in ascending lexicographic name
    order).
  - Fails closed on any out-of-scope `SelfHostedMir.validationView False`
    feature (`closure`/`closuremut` boxed signatures, `packclosure` capture
    effects, or `List`/`Box` canonical `sourceContainerView` storage layouts).
  - Selects `pass validation-mono-encode` vs `pass validation-encode` matching
    `SelfHostedMir.needsValidationMono`.
- `driver.tersus`:
  - `pass proof-prep`: emits the exact pinned `E0` encode request from linked
    MIR3 without mutating the caller's original unpruned linked MIR.
  - `--pack-batch`: strictly validates E0's `OK <N>` / `ENTRY "<name>" <bytes>`
    framing (rejecting `ERR`, changed length, missing frame, or trailing bytes)
    and packs the validator batch.
  - `--check-verdict`: requires exact `0 -1 -1 -1\n0\n` verdict bytes from the
    certified validator.
- `Main.hs` (`proof-gate-test`): builds, proves (0 refusals via
  `validationRefusals (oneMarkerEach linked)`), and ELF-audits `proof-gate`
  (checked allocator) plus the live upstream tools and `stack-exec`, audits
  pinned `E0` and the certified `validator` (`emitterIdentity` + `validatorKey`
  + `withValidatorOperation`), compares canonical proof view and ordered entry
  names/bytes against host oracles on unmodified
  `dev/stack-exec/stack-exec.tersus`, verifies original linked MIR retention,
  and runs controls for duplicate marker order, out-of-scope views, frame
  tampering, and a false proof obligation.

```sh
stack run proof-gate-test
```
