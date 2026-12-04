# Native list and Box lowering differential

`testMirLists` builds the development-only `pass lower-lists` probe after structurally checking and validating its complete linked source. The probe consumes one post-erasure, post-prune/expand MIR3 program. It rewrites the declarations, signatures, and bodies, then writes a complete MIR3 program. It does not link library units or run ownership.

The probe shares the emitter's record reader. Each input record may contain at most 1,000,000 bytes, excluding the newline; this is not a limit on the complete MIR3 program. An overlong record is refused. `pass mono` and `pass link` use the same limit on standard input (`readEmitterInput` → `readRecords`) and in the persistent worker (`readWorkerFrame` → `readRecords`).

The transform uses the checked List and Box providers. It preserves the reference's block and temporary numbering, materializes constants at their point of use, and calls ordinary `std::core::storage` helpers. Constant nonempty Int, Bool, and Byte lists use the array `MakeBox` path. Length becomes a field read; element access remains a backend `listop get`. Comparisons, prints, and the storage semantics of boxed arrays stay with the same backend as before.

The opt-in test compares canonical MIR3 before linking and after both implementations use the same trusted storage-unit selection and linker. It reports raw wire equality separately. Normal compilation still uses `MirLists.lowerLists`; no seed bump or production emitter dispatch is needed for this differential.

The corpus covers source and package fixtures shared by the native, ownership, and emitter suites, plus examples, the importing modules example, and `mir_reader`. The initial run at `587d879e` matched byte-for-byte on all 411 inputs (347 source/package fixtures, 63 example entries, and `mir_reader`), including after storage linking. Whole-source validation had zero refusals. The larger elaborator tool was not included.

From `tersus/`, set `TERSUS_SEED_FILE`, `TERSUS_PARSER_SEED_FILE`, `TERSUS_FRONTEND_SEED_FILE`, and `TERSUS_RUNTIME_SEED_FILE` to the verified seeds for the checkout, and set `XDG_CACHE_HOME` and `TMPDIR` to private directories. The combined verification run used:

```sh
stack test tersus:test:tersus-test -j 6 \
  --test-arguments='-j 3 testMirLists testNative testOwnership testMirEmit testExamples'
```
