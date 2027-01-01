# Tersus Merge Train — Shutdown & Resumption Handoff State

- **Updated:** `2027-01-01T04:50:15Z`
- **Master HEAD:** `739e1b2830406e508a031bdd32b1a6d0bf8084eb` (`tersus_pin=67fe0158c722`, `runtime_pin=80847128a4da`)
- **Completed Merges:** `352`
- **Queued:** `8` Track 1 + `72` Track 2 (`80` pushed to `handoff/mt/*` branches)
- **All Remote `handoff/*` Branches:** `180`

## Track 1 (Active Slots)

| ID | Status | Topic | Branch | Deps | GitHub Handoff Branch | Commit SHA |
|---|---|---|---|---|---|---|
| `MT-603` | `needs_fix` | Tersus compile and CI times | `perf-v43-fast-lean-recert` | — | `handoff/mt/MT-603-perf-v43-fast-lean-recert` | `04e9d990c6c2` |
| `MT-451` | `needs_fix` | Tersus iteration improvements plan | `phase6c-for-in` | MT-442 | `handoff/mt/MT-451-phase6c-for-in` | `8f02aa3e5e61` |
| `MT-536` | `needs_rebase` | Validator soundness proofs | `car-compiler-proof-erasure-perf` | — | `handoff/mt/MT-536-car-compiler-proof-erasure-perf` | `a3c95308197d` |
| `MT-542` | `needs_rebase` | Tersus type layout support | `car-repr-c-recursive-assoc-proved-code` | — | `handoff/mt/MT-542-car-repr-c-recursive-assoc-proved-code` | `1d8dad468ae6` |
| `MT-226` | `needs_rebase` | Tersus numeric types support | `numeric-types-phase7` | MT-225 | `handoff/mt/MT-226-numeric-types-phase7` | `2714ede40843` |
| `MT-532` | `needs_rebase` | Validator soundness proofs | `car-mir-tcb-soundness` | — | `handoff/mt/MT-532-car-mir-tcb-soundness` | `b083399bbacd` |
| `MT-584` | `needs_rebase` | Tersus metaprogramming design | `car-mp-d1a-d1b` | — | `handoff/mt/MT-584-car-mp-d1a-d1b` | `9225eb764c57` |
| `MT-581` | `needs_rebase` | Compiler special casing instances | `sc-car-phase22-c-typed-protocols-and-models` | — | `handoff/mt/MT-581-sc-car-phase22-c-typed-protocols-and-models` | `11d219d51304` |

## Track 2 (FIFO Queue)

| ID | Topic | Branch | PRs | Deps | GitHub Handoff Branch | Commit SHA |
|---|---|---|---:|---|---|---|
| `MT-227` | Tersus numeric types support | `numeric-types-followup-sys-elf` | 1 | MT-226 | `handoff/mt/MT-227-numeric-types-followup-sys-elf` | `1ff15eb38adf` |
| `MT-228` | Tersus numeric types support | `numeric-types-followup-compiler-usize` | 1 | MT-226 | `handoff/mt/MT-228-numeric-types-followup-compiler-usize` | `529f054a1142` |
| `MT-295` | Tersus trait feature gaps | `static-generics-d2` | 1 | MT-262 | `handoff/mt/MT-295-static-generics-d2` | `8ba43c79d7fd` |
| `MT-543` | Validator soundness proofs | `car-validator-d2b-d5` | 5 | MT-536 | `handoff/mt/MT-543-car-validator-d2b-d5` | `99d43d7ef21b` |
| `MT-313` | Validator soundness proofs | `validator-d6-graph-research` | 1 | — | `handoff/mt/MT-313-validator-d6-graph-research` | `1725b840d28d` |
| `MT-334` | Validator soundness proofs | `validator-d3cd-loop-inference` | 1 | MT-301 | `handoff/mt/MT-334-validator-d3cd-loop-inference` | `dc204d6cdcd3` |
| `MT-338` | Tersus trait feature gaps | `static-generics-d3` | 1 | MT-295 | `handoff/mt/MT-338-static-generics-d3` | `a66ddefbe55b` |
| `MT-583` | Tersus native ABI design | `car-nativeabi-d4a-d4b2` | 3 | — | `handoff/mt/MT-583-car-nativeabi-d4a-d4b2` | `86b2ca269bf1` |
| `MT-343` | Validator soundness proofs | `validator-d4d-scope-index` | 1 | MT-301 | `handoff/mt/MT-343-validator-d4d-scope-index` | `d181f39041d2` |
| `MT-397` | Tersus trait feature gaps | `static-generics-d4` | 1 | MT-338 | `handoff/mt/MT-397-static-generics-d4` | `f87999ad4ba9` |
| `MT-405` | Validator soundness proofs | `validator-d3b-alias-completeness` | 1 | MT-543 | `handoff/mt/MT-405-validator-d3b-alias-completeness` | `24efca16b687` |
| `MT-424` | Validator soundness proofs | `compiler-logical-readers-model-boundary` | 1 | MT-298 | `handoff/mt/MT-424-compiler-logical-readers-model-boundary` | `a79014835075` |
| `MT-430` | Validator soundness proofs | `validator-solver-core-loop-contracts` | 1 | MT-334, MT-424 | `handoff/mt/MT-430-validator-solver-core-loop-contracts` | `4d0cb6848771` |
| `MT-433` | Validator soundness proofs | `validator-solver-core-scope-contracts` | 1 | MT-343, MT-424 | `handoff/mt/MT-433-validator-solver-core-scope-contracts` | `28d469e7104f` |
| `MT-446` | Trait bounds review Tersus | `hrtb-pr3-static-trait-bounds-generic-fns` | 1 | MT-438 | `handoff/mt/MT-446-hrtb-pr3-generic-fn-bounds` | `0703e590a431` |
| `MT-448` | Tersus trait feature gaps | `static-generics-d5` | 1 | MT-397 | `handoff/mt/MT-448-static-generics-d5` | `58a976697136` |
| `MT-453` | Validator soundness proofs | `validator-d6-open-edges` | 1 | MT-313, MT-536 | `handoff/mt/MT-453-validator-d6-open-edges` | `9aa21132aea6` |
| `MT-454` | Trait bounds review Tersus | `hrtb-pr4-structs-enums-traits-impls-async` | 1 | MT-446 | `handoff/mt/MT-454-hrtb-pr4-structs-enums-impls-traits-async` | `f97a76d2dd88` |
| `MT-466` | Tersus trait feature gaps | `static-generics-d6` | 1 | MT-448 | `handoff/mt/MT-466-static-generics-d6` | `b4dd4b72d439` |
| `MT-580` | Tersus asynchrony types | `car-phase3b-4` | 3 | MT-541 | `handoff/mt/MT-580-car-phase3b-4` | `ced2c4df08cd` |
| `MT-470` | Validator soundness proofs | `validator-quantifiers-rewrites-soundness` | 1 | MT-536 | `handoff/mt/MT-470-validator-quantifiers-rewrites-soundness` | `d166511753d6` |
| `MT-473` | Validator soundness proofs | `validator-joins-soundness` | 1 | MT-536 | `handoff/mt/MT-473-validator-joins-soundness` | `c443f3732a32` |
| `MT-529` | Validator soundness proofs | `car-encoder-soundness-e1-e3` | 3 | — | `handoff/mt/MT-529-car-encoder-soundness-e1-e3` | `b3ef55dafd49` |
| `MT-262` | Tersus trait feature gaps | `static-generics-d1c` | 1 | MT-238 | `handoff/mt/MT-262-static-generics-d1c` | `092b16ecc2ce` |
| `MT-481` | Rust Send/Sync review | `send-sync-phase2c-d1-proof-codec` | 1 | — | `handoff/mt/MT-481-send-sync-phase2c-d1-proof-codec` | `a4a6a79394e3` |
| `MT-485` | Tersus: fix range analysis miscompil | `range-analysis-soundness` | 1 | — | `handoff/mt/MT-485-range-analysis-soundness` | `e4829fcbe356` |
| `MT-531` | Validator soundness proofs | `car-encoder-soundness-e4-e6` | 3 | — | `handoff/mt/MT-531-car-encoder-soundness-e4-e6` | `813961a77661` |
| `MT-502` | Validator soundness proofs | `validator-linear-arith-soundness` | 1 | MT-536 | `handoff/mt/MT-502-validator-linear-arith-soundness` | `0cffc7365da9` |
| `MT-508` | Trait bounds review Tersus | `hrtb-pr5-callable-bounds-closures` | 1 | MT-454 | `handoff/mt/MT-508-hrtb-pr5-callable-bounds-closures` | `f8e74cd3aaac` |
| `MT-589` | Tersus type layout support | `car-addr-eq-null-perm-uninit-circular` | 4 | — | `handoff/mt/MT-589-car-addr-eq-null-perm-uninit-circular` | `e2fe28d27f7b` |
| `MT-526` | Trait bounds review Tersus | `hrtb-pr6-direct-named-fn-args` | 1 | MT-508 | `handoff/mt/MT-526-hrtb-pr6-direct-named-fn-args` | `8f5fbff2f8d8` |
| `MT-527` | Rust Send/Sync review | `send-sync-phase2c-d2a-bound-region-sites` | 1 | MT-481 | `handoff/mt/MT-527-send-sync-phase2c-d2a-bound-region-sites` | `9ddc3d2cee5d` |
| `MT-533` | Tersus while let and pattern matchin | `followup-const-pat-std-dogfood-and-edge-polish` | 1 | MT-515 | `handoff/mt/MT-533-followup-const-pat-std-dogfood-and-edge-polish` | `916eb61811dd` |
| `MT-539` | Validator soundness proofs | `validator-float-hull-soundness` | 1 | MT-536 | `handoff/mt/MT-539-validator-float-hull-soundness` | `a7d7947f9d83` |
| `MT-546` | Tersus numeric types support | `numeric-types-phase7a` | 1 | — | `handoff/mt/MT-546-numeric-types-phase7a` | `57d1f0af334c` |
| `MT-549` | Tersus native ABI design | `validator-cyclic-proof-termination` | 1 | — | `handoff/mt/MT-549-validator-cyclic-proof-termination` | `51e1a06e3754` |
| `MT-550` | Validator soundness proofs | `mir-mono-validationmono-prune-soundness` | 1 | — | `handoff/mt/MT-550-mir-mono-validationmono-prune-soundness` | `d563cac61b82` |
| `MT-555` | Tersus type layout support | `layout-step5-reorder-fields` | 1 | MT-542, MT-552 | `handoff/mt/MT-555-layout-step5-reorder-fields` | `3fda21cc10e7` |
| `MT-556` | Tersus type layout support | `layout-step6-narrow-tags` | 1 | MT-555 | `handoff/mt/MT-556-layout-step6-narrow-tags` | `303873b132ca` |
| `MT-557` | Tersus type layout support | `layout-step9-niche-tags` | 1 | MT-556, MT-589 | `handoff/mt/MT-557-layout-step9-niche-tags` | `6a60b13dda7e` |
| `MT-560` | Validator soundness proofs | `elaborate-ghost-proofs-soundness` | 1 | — | `handoff/mt/MT-560-elaborate-ghost-proofs-soundness` | `adacdf35535a` |
| `MT-564` | Validator soundness proofs | `mir-opt-copies-inline-cfg-soundness` | 1 | — | `handoff/mt/MT-564-mir-opt-copies-inline-cfg-soundness` | `f0b181bf0821` |
| `MT-566` | Tersus dynamic types support | `unit-1a-baseline` | 1 | — | `handoff/mt/MT-566-unit-1a-baseline` | `d99f8fad752e` |
| `MT-568` | Tersus: linear values in standard li | `runtime-conditional-drop-domains` | 1 | — | `handoff/mt/MT-568-runtime-conditional-drop-domains` | `0a99df627e75` |
| `MT-569` | Validator soundness proofs | `mir-verify-abi-emit-soundness` | 1 | — | `handoff/mt/MT-569-mir-verify-abi-emit-soundness` | `49f98a05cd9a` |
| `MT-570` | Tersus: linear values in standard li | `runtime-conditional-drop-reader` | 1 | MT-568 | `handoff/mt/MT-570-runtime-conditional-drop-reader` | `91016d63bb54` |
| `MT-572` | Tersus: linear values in standard li | `runtime-conditional-drop-interface-tests` | 1 | MT-570 | `handoff/mt/MT-572-runtime-conditional-drop-interface-tests` | `029478c4a82a` |
| `MT-575` | Tersus: linear values in standard li | `runtime-conditional-drop-handoff` | 1 | MT-570 | `handoff/mt/MT-575-runtime-conditional-drop-handoff` | `68b95fe2e62a` |
| `MT-576` | Language and proofs documentation up | `feature/integer-ergonomics` | 1 | — | `handoff/mt/MT-576-feature/integer-ergonomics` | `8b16ff11b5c9` |
| `MT-577` | Tersus: fix range analysis miscompil | `cfg-peek-bool` | 1 | — | `handoff/mt/MT-577-cfg-peek-bool` | `cd6f70a84670` |
| `MT-578` | Tersus: linear values in standard li | `runtime-conditional-drop-printer` | 1 | MT-575 | `handoff/mt/MT-578-runtime-conditional-drop-printer` | `1d0c59206738` |
| `MT-579` | Tersus: linear values in standard li | `runtime-conditional-drop-bounded-tests` | 1 | MT-578 | `handoff/mt/MT-579-runtime-conditional-drop-bounded-tests` | `9d1b73d1dafd` |
| `MT-582` | Tersus: linear values in standard li | `runtime-list-finish` | 1 | — | `handoff/mt/MT-582-runtime-list-finish` | `5a57f367b178` |
| `MT-587` | Ordering traits integration plan | `fix-proof-rule-builtin-name-shadowing` | 1 | — | `handoff/mt/MT-587-fix-proof-rule-builtin-name-shadowing` | `cec985131f0a` |
| `MT-588` | Tersus left-right port | `sync-d1a1` | 1 | — | `handoff/mt/MT-588-sync-d1a1` | `01c5bf6edb71` |
| `MT-590` | Networking stdlib primitives | `std-net-blocking` | 1 | — | `handoff/mt/MT-590-std-net-blocking` | `29a45557243b` |
| `MT-591` | Validator soundness proofs | `elaborate-patterns-consteval-soundness` | 1 | — | `handoff/mt/MT-591-elaborate-patterns-consteval-soundness` | `51c8a7f72474` |
| `MT-592` | Tersus: linear values in standard li | `runtime-call-destination-loans` | 1 | — | `handoff/mt/MT-592-runtime-call-destination-loans` | `a3d848a29c48` |
| `MT-593` | Tersus type layout support | `layout-step10-invariant-niches-box` | 1 | MT-557 | `handoff/mt/MT-593-layout-step10-invariant-niches-box` | `cec364defdd5` |
| `MT-594` | Tersus type layout support | `extern-fn-not-pure` | 1 | — | `handoff/mt/MT-594-extern-fn-not-pure` | `706aa10042ad` |
| `MT-595` | Tersus asynchrony types | `phase5c-ordered-locks-cancellation` | 3 | MT-580 | `handoff/mt/MT-595-phase5c-ordered-locks-cancellation` | `a34baec5fc8b` |
| `MT-596` | Tersus: linear values in standard li | `runtime-thread-drop-liveness` | 1 | — | `handoff/mt/MT-596-runtime-thread-drop-liveness` | `fe8bf1335d69` |
| `MT-597` | Validator soundness proofs | `compiler-validate-abi-elf-soundness` | 1 | — | `handoff/mt/MT-597-compiler-validate-abi-elf-soundness` | `4ef344bb2a60` |
| `MT-598` | Compiler special casing instances | `sc-car-phase22-d-structured-errors-and-compiler-cleanup` | 4 | — | `handoff/mt/MT-598-sc-car-phase22-d-structured-errors-and-compiler-cleanup` | `c0a52b6bb537` |
| `MT-599` | Associated types ergonomics | `adopt-opt1-pr4-dyn-format-stdlib` | 1 | — | `handoff/mt/MT-599-adopt-opt1-pr4-dyn-format-stdlib` | `4826598754a4` |
| `MT-600` | Associated types ergonomics | `adopt-opt1-pr2-into-entries-snapshot-elim` | 1 | MT-532, MT-542, MT-490 | `handoff/mt/MT-600-adopt-opt1-pr2-into-entries-snapshot-elim` | `5cd870bb27b9` |
| `MT-601` | Validator soundness proofs | `elaborate-traits-dyn-soundness` | 1 | — | `handoff/mt/MT-601-elaborate-traits-dyn-soundness` | `5390c79f0b0e` |
| `MT-602` | Associated types ergonomics | `adopt-opt1-pr1-bitset-iter-hotpath` | 1 | — | `handoff/mt/MT-602-adopt-opt1-pr1-bitset-iter-hotpath` | `b3a501aceaeb` |
| `MT-604` | Validator soundness proofs | `elaborate-lower-mir-soundness` | 1 | — | `handoff/mt/MT-604-elaborate-lower-mir-soundness` | `525df1ecc746` |
| `MT-605` | Associated types ergonomics | `adopt-opt1-pr6-native-tests-validation-mir-compiler` | 1 | MT-536, MT-542 | `handoff/mt/MT-605-adopt-opt1-pr6-native-tests-validation-mir-compiler` | `4a1e3325e27d` |
| `MT-606` | Associated types ergonomics | `adopt-opt1-pr5-native-tests-parser-data` | 1 | MT-605 | `handoff/mt/MT-606-adopt-opt1-pr5-native-tests-parser-data` | `43c7f17bcc63` |
| `MT-607` | Validator soundness proofs | `mir-copies-elision-termination-soundness` | 1 | — | `handoff/mt/MT-607-mir-copies-elision-termination-soundness` | `520d23ccdfa4` |

## Session Plans, Work Context & Additional Work Branches

| GitHub Branch | Commit SHA |
|---|---|
| `handoff/context/assoc-types-ergonomics` | `946244b58ca3671a16a95b0926b6ca8ff078aeec` |
| `handoff/context/asynchrony-types` | `ff6629042ed6c4e9e359e11619b4410b386affc7` |
| `handoff/context/borrowed-key-maps-provenance` | `59750f95072351919477b0fee7b2c8a7ea40cb43` |
| `handoff/context/compile-ci-perf` | `ede85cec1933eb52d453f572f837cf1e93947c5c` |
| `handoff/context/compiler-special-casing` | `5f7444ad8455150e67fadb5837b7809f77f6d501` |
| `handoff/context/docs-and-ergonomics` | `3d799a029c330c91f2a03c5b4eea6bbe07b51dee` |
| `handoff/context/dynamic-types` | `a21abe27ac075a5bdab021c63e995e86667961a7` |
| `handoff/context/example-problems` | `7160b60148549bbee4c10ba60ebba579e4dc7939` |
| `handoff/context/hrtb-trait-bounds` | `00b5a8ffb1fd57c2d3ea2a6828716237ac0bd30e` |
| `handoff/context/iteration-improvements` | `697ccfa992baaf4d64d6e7596bb0cd5dace25a77` |
| `handoff/context/left-right-port` | `69a5784c1a585edcd8d9ddd35d05ace9ad757ffd` |
| `handoff/context/linear-containers` | `fe78d7271bf3f17ca32669fa6d5809b09cb79883` |
| `handoff/context/metaprogramming` | `ec4260afdb8f945934f4717cb50c883450a32b94` |
| `handoff/context/native-abi` | `db39d6491f04f50cb714b8d08d2d25243f425370` |
| `handoff/context/networking-stdlib` | `0dcd468d452eef247ddd974604b89a0c9e180aa0` |
| `handoff/context/numeric-types` | `c2cd377dd76348ceb957743df3faaf23b91cf50d` |
| `handoff/context/ordering-and-soundness` | `3dce9513a380501f9db533f0a7fcf667293505d6` |
| `handoff/context/pattern-matching` | `52ebd73cb7a9a632b00b1499f3a1f201c09ff286` |
| `handoff/context/range-analysis` | `1975d764923952269b5614a70e45649d234a73e3` |
| `handoff/context/rust-comparison` | `af5dc660d9129aeabade5903ecd7adf27e3395ef` |
| `handoff/context/send-sync` | `c30dea4d3b5681122e4dd9b1aeb0e44822a49d74` |
| `handoff/context/trait-feature-gaps` | `eb836ec4d7876c8be32811e8bb4d53d6a5c5ce82` |
| `handoff/context/type-layout` | `62f88c285fe5f52fee5b6b38178020a2c7a09c9e` |
| `handoff/context/validator-soundness` | `f0f8d2e732874fbe0c23f0b9f7d7d14151b15277` |
| `handoff/work/0e9b7049/s1-proof-only-generics-v3` | `116bd363f0b55d57c1b70a888f0e6f3cfb811156` |
| `handoff/work/0e9b7049/s3-contract-proof-var-types-r5-frozen` | `f85223ba51d916458a9c48b2a3eb3ca3f25da7e3` |
| `handoff/work/0e9b7049/s3-prereq-assoc-size-identity-v2` | `3b3f09d63baaa8e27cd15985dbdf3cb0b75f1586` |
| `handoff/work/0e9b7049/s3-prereq-with-block-scan-v4` | `89f5358d48157f286a97759731136d47e5bcf9a0` |
| `handoff/work/0e9b7049/s4-enum-field-projection-blocked` | `cde1a60078341fa5f472143a84be3c206ab0e501` |
| `handoff/work/0e9b7049/s4-prereq-trusted-clause-casts-v2` | `971c1ca2b2a1eea032af68da2698054e56c8a90c` |
| `handoff/work/0e9b7049/s6-prereq-proof-call-where-v2` | `389f26c895c4560bd97d59388b8d8afe56f6337e` |
| `handoff/work/0e9b7049/s6-trait-contract-params-blocked` | `40e0994672fe80f90a22edbeb1f4d34d9de5817d` |
| `handoff/work/0e9b7049/typed-axiom-and-proof-declarations-v2` | `d7a758d04f96c4857d924d4000138163d73ef85e` |
| `handoff/work/0e9b7049/v1-slice1-direct-proof-independence-v1` | `8a3aa8f2257a188de34ca9ac5ad55664e2be86f4` |
| `handoff/work/207bc49b/hrtb-car-pr3-pr4-pr5-pr6-7b24` | `b44512fe7bf058b1f42a100b7db9fe1f1a46b373` |
| `handoff/work/207bc49b/hrtb-car-pr3-pr4-pr5-pr6-b4ac` | `865458ab3747625b703f36179bcf19022ba863c3` |
| `handoff/work/207bc49b/hrtb-pr7-quantified-lending-gats-mir-wip` | `66499dc50c9cf9aa6987a814805879222bbf773f` |
| `handoff/work/222a5033/feature/integer-ergonomics` | `8b16ff11b5c933b53881cce2f9fe0874bdecd2b0` |
| `handoff/work/482f078d/compiler-stddeps-bootstrap-backend-soundness-wip` | `16159c73244930a133d3939410c52e5dcb1b2c7f` |
| `handoff/work/482f078d/elaborate-async-coro-closures-soundness` | `6872c37a43255ca45a0c648e5ba709596fd099be` |
| `handoff/work/482f078d/elaborate-coro-lower-spec-soundness-wip` | `49a362b187ae9dd96013d31c720a5312b54da214` |
| `handoff/work/482f078d/elaborate-decls-derive-exports-soundness-wip` | `bb5b95107ecb14fb8602e160fa6cda5fe6f3b5e6` |
| `handoff/work/482f078d/elaborate-quantproof-rewrite-soundness-wip` | `ff289d482243229a6fe68ca2baa061ed412a0b7d` |
| `handoff/work/482f078d/elaborate-typecheck-calls-soundness-wip` | `447d43038f701cb0e5c731f9d43f150648d21fd2` |
| `handoff/work/482f078d/mir-copies-elision-termination-soundness` | `520d23ccdfa4909ab2409cfb4c828b1cab703316` |
| `handoff/work/482f078d/mir-full-analysis-link-pack-soundness` | `a74d63cdb3e1d01551b8370ee5b50fc6265332f2` |
| `handoff/work/5b0e7c14/gemm-opt-in` | `22da7087a51b6262dfbfe3b353cf312777a4e4b4` |
| `handoff/work/69df2706/car-mp-d1a-d1b` | `9225eb764c579878bbda7e6a96d586f134478a13` |
| `handoff/work/69df2706/mp-d1c-static-evidence` | `84a6abc08db9f3f77ed96fd15b4a16d512b74675` |
| `handoff/work/6a05e029/drop-moves` | `240b5d30767f100477291356140e78bb1b5a7bb7` |
| `handoff/work/6a05e029/drop-verdict` | `dbb549750edee4be435655657629a26788800cb6` |
| `handoff/work/6a05e029/list-specimens` | `a77242792ece039b5312273b571580c064f3ca1d` |
| `handoff/work/6a05e029/loan-overlap` | `3baa0c94872c39a369cfdbed8bfe09a615b2f89f` |
| `handoff/work/6a05e029/local-handle-moves` | `78c6c05dbe3e9cd4a53bdb40f87b499ad2a56e54` |
| `handoff/work/6a05e029/mt-568` | `f6cff882a8b0f757efed4f2ce6bddf74b1aec7e7` |
| `handoff/work/6a05e029/mt-570` | `51c6989206ad13bcdb9b5868be86a7de60f7e168` |
| `handoff/work/6a05e029/mt-572` | `2e71e5638fb3176d75a74144b7c371ad052e0d9f` |
| `handoff/work/6a05e029/mt-575` | `5ccdea5325e061d7b4ac5f59c24372209c96d93d` |
| `handoff/work/6a05e029/mt-578` | `7698437c2a7d08aa6fa400218efef22e46d210cb` |
| `handoff/work/6a05e029/mt-579` | `52633dfae5adabb9d42bbd5b7edca63fe57f0734` |
| `handoff/work/6a05e029/mt-582` | `0bca7c893fc9520851336c46b90bf01b82f66065` |
| `handoff/work/6a05e029/mt-592` | `b615c1b138a55d48e07ecdbd702dbaf69d7d8a25` |
| `handoff/work/6a05e029/mt-596` | `225633aaa9f758acf5012cbad229d0b94e825964` |
| `handoff/work/72bdc98f/t1-checked-borrow` | `7638d2eea534894768d297ef1fe6b50c861d16e8` |
| `handoff/work/72bdc98f/t2-direct-provenance` | `1a4692eb5f9e317b942346717693357957d8caa1` |
| `handoff/work/747f31e0/phase6c-for-in` | `8f02aa3e5e6167b3b452136646ab7abd67c06cc5` |
| `handoff/work/78e1a571/handoff-mt226` | `2714ede40843c96ff329ae2be43836e26626f5dc` |
| `handoff/work/78e1a571/handoff-mt227` | `1ff15eb38adf71298708924b535a7af66a1ae06c` |
| `handoff/work/78e1a571/handoff-mt228` | `529f054a1142c820100b95d3604e9740022ee018` |
| `handoff/work/78e1a571/mt226-bridge-v5` | `780ca640f4fe048e3d9a304152fab4354740894c` |
| `handoff/work/7c267985/sync-d0a` | `aabce71b62b6a2790863c0d961e6a12f3d3a8e86` |
| `handoff/work/7c267985/sync-d0b` | `910ac16ec50317a9cde6203940caa523b47fe9cd` |
| `handoff/work/7c267985/sync-d0c` | `20bf0038f65ac6d08a29cfe0d4e91687481c5a04` |
| `handoff/work/7c267985/sync-d0d` | `32b9753a2f3b957f12a54a11c86496daec462cba` |
| `handoff/work/7c267985/sync-d0e` | `7133a6139193f24a5c9b92a2f731ac99bcb9ce19` |
| `handoff/work/7c267985/sync-d0f` | `b684a5b025e21d2c931292cf31eec2a7afc275c7` |
| `handoff/work/7c267985/sync-d1a` | `a17a24622fdfdb063ae88a5864baa59d3fcae01e` |
| `handoff/work/7c267985/sync-d1a1` | `01c5bf6edb71623721b9dfef8e53764bc95a4f60` |
| `handoff/work/7c267985/sync-d1b` | `bad0e4d77f4351f8d4a5c2b3aecde1ee3a996730` |
| `handoff/work/7c267985/sync-d1b1-wip` | `ffe3ecd7478f81918e293b5f6fcc61532b382e1c` |
| `handoff/work/7c267985/sync-d2a` | `6fd9ba0c4c4f46625c9d587c583036c42e80c7c5` |
| `handoff/work/7c267985/sync-d2a1` | `7c0a0487c981ef563ea2369a2d872e87a1061f39` |
| `handoff/work/7c267985/sync-d2a2-wip` | `a7f11d92ba58883c8aa967a6baef80257e62f48e` |
| `handoff/work/7c267985/sync-d4a` | `ce9890ba77a05737fbd220c178d6fc0d7aba28fc` |
| `handoff/work/88bf2aec/perf-v43b-lock-in-lean-recert-and-ratchet` | `e73bbcdd169a35d8335e869e5936b3ae88f3b52e` |
| `handoff/work/90af1a8e/unit-1b-assoc-owner` | `d79b2e67675c6ace3c1fb3dcd202b92fe912fe56` |
| `handoff/work/9b8dc999/send-sync-phase2c-d2b` | `6b49bd920f8f113302fd6aac44706f78c6478e63` |
| `handoff/work/9b8dc999/send-sync-phase2c-d2b-lineage` | `b56b8b60c4a82af40f3ee433e1183ddf5751d463` |
| `handoff/work/aea72cad/adopt-opt1-pr3a-stdlib-iter-collection-matrix` | `d39770e85973cf1651e4f97cae337a90f7db61d2` |
| `handoff/work/b344c3ff/std-async-linux-reactor` | `29d158a1b0338ea99bb65f109773cddd029c913c` |
| `handoff/work/c5068929/handoff-mt583-7b24` | `86b2ca269bf1475f899f2e2df5882e9452812e1b` |
| `handoff/work/c5068929/handoff-phase1-d4b3` | `d82038c55a2e295c6f59528660454b7d69b0d1d0` |
| `handoff/work/c5068929/handoff-phase1-d5-r1` | `46a368e315ca62d8b7e58afe4c16a60a23f22d58` |
| `handoff/work/c5068929/handoff-phase1-d6` | `2d80c27e7e3360dc9b66a65953c312dcdfe746b0` |
| `handoff/work/c5068929/phase1-d4b3` | `d82038c55a2e295c6f59528660454b7d69b0d1d0` |
| `handoff/work/c5068929/phase1-d5-r1` | `46a368e315ca62d8b7e58afe4c16a60a23f22d58` |
| `handoff/work/c5068929/phase1-d6` | `2d80c27e7e3360dc9b66a65953c312dcdfe746b0` |
