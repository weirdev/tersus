# Tersus Formal Validator & Compiler Soundness Campaign — Handoff Context

**Last updated:** 2027-01-01 UTC
**Scope:** Tersus-only formal soundness proofs (0 `assume`/`axiom`/`extern`/`~` on proofs, 100%-erased `ghost fn` lemmas, Lean deferred) across the validator, MIR encoder, MIR TCB passes, elaborator/lowering frontend, and outer compiler TCB.
**Confirmed real soundness defects uncovered & fixed (2/2 reviewed):** **166** (153 counting M7 as 6 bug groups), plus ~25+ additional live bugs already reproduced & fixed in M5, F5, M8, and Wave 5 WIP.

---

## 1. Branch & Commit Mapping (All Pushed Under `handoff/*` on `weirdev/tersus`)

### Already Merged to `master` (10 PRs)
`MT-373` (early ghost strip), `MT-241` (D1a), `MT-296` (D1b), `MT-297` (D1c), `MT-298` (D1d — 1 bug), `MT-299` (D2a), `MT-300` (Byte contracts), `MT-301` (Map/local laws), `MT-302` (D3a mint), `MT-303` (D4a wire templates).

### Folded Tier-1 Train Cars (5 Cars covering 18 PRs — Ready to Rebase & Land)
| ID | GitHub Handoff Branch | Commit SHA | Contents | Bugs | Notes |
|---|---|---|---:|---:|---|
| `MT-536` | `handoff/mt/MT-536-car-compiler-proof-erasure-perf` | `d47e7abe253565d086f85a40218e08d5ef9874ee` | Car 2: `MT-501 + MT-443 + MT-449 + MT-450` (proof alloc & erasure perf: `-63% link_prune`, `-33%/-53% emit_mono`, `-17% fe_lower`) | 0* | **Land FIRST** — unlocks `MT-543`, `MT-502`, `MT-539`, and massive headroom; Codex Precheck P1s all resolved (`ModelKind`, active-path `seen`, no blanket `Clone` purity exemption, 60/60 `ghost_erasure_regression.py`). |
| `MT-529` | `handoff/mt/MT-529-car-encoder-soundness-e1-e3` | `b3ef55dafd4985f4ef3e422a32f511eb31d18420` | Car 4: Wave 1 `E1 + E2 + E3` (`references`/`lifetimes`, `checks`/`scalarblocks`, `composites`/`models`) | 17 | Codex Precheck P1 resolved (`ModelKind`/`modelKindFromWord` in `models.tersus`). |
| `MT-531` | `handoff/mt/MT-531-car-encoder-soundness-e4-e6` | `813961a7766117d88aca44ec73e27afedebd2b5c` | Car 5: Wave 2 `E4 + E5 + E6` (`calls`/`specs`, `loops`/`proofs`/`quantifiers`, `candidates`/`analysis`/`refstate`) | 28 | Certified on Linux, 2/2 reviewed. |
| `MT-532` | `handoff/mt/MT-532-car-mir-tcb-soundness` | `b083399bbacd1a23408486526587d347e2d60404` | Car 3: Wave 2 `M1 + M2 + M3` (`compiler/proof`, `opt/{earlydrop,arith}`, `moves`, `erase`/`ownership`) | 37 | Certified on Linux, 2/2 reviewed. |
| `MT-543` | `handoff/mt/MT-543-car-validator-d2b-d5` | `99d43d7ef21b3bd8863b0e37881f0bd380da38db` | Car 1: `D2b + D3b + D4b + D4c + D5` (`MT-306/304/305/307/308`) | 0 | Depends on `MT-536`. |

### Queued Singletons — Main Plan, Solver-Core, & Wave 1/2 (12 PRs — Recommended Fold into Cars 6–8 after `MT-536` Lands)
| Recommended Car | ID | GitHub Handoff Branch | Commit SHA | Area | Bugs |
|---|---|---|---|---|---:|
| **Car 6** | `MT-334` | `handoff/mt/MT-334-validator-d3cd-loop-inference` | `dc204d6cdcd39ec46e3365d7afb1b5b81feabcce` | D3c + D3d loop inference | 0 |
| **Car 6** | `MT-343` | `handoff/mt/MT-343-validator-d4d-scope-index` | `d181f39041d277975d33bfd7b447a14d82f44f17` | D4d scope/index restoration | 0 |
| **Car 6** | `MT-313` | `handoff/mt/MT-313-validator-d6-graph-research` | `1725b840d28df19c0c9aac1aaab47c69acbefbbf` | D6 graph valuation | 0 |
| **Car 6** | `MT-405` | `handoff/mt/MT-405-validator-d6-open-edges` | `9aa21132aea614d619fd0e3354794cc20687caa2` | D6 open edges (CC, tight-SCC, Big ValInt) | 0 |
| **Car 7** | `MT-453` | `handoff/mt/MT-453-validator-d3b-alias-completeness` | `24efca16b6878fa52eec3515562d05c80a6447b7` | D3b alias-completeness open edges | 0 |
| **Car 7** | `MT-424` | `handoff/mt/MT-424-compiler-logical-readers-model-boundary` | `a79014835075b0da434909d893054e391ae57d73` | Solver-Core S1 (`@model` reader boundary) | 0 |
| **Car 7** | `MT-430` | `handoff/mt/MT-430-validator-solver-core-loop-contracts` | `4d0cb6848771072cf6bd1685ca3da8a1327974e2` | Solver-Core S2 (`flow.tersus` loop contracts) | 0 |
| **Car 7** | `MT-433` | `handoff/mt/MT-433-validator-solver-core-scope-contracts` | `28d469e7104f92ac195e69767741a5593c15783f` | Solver-Core S3 (`scopedRunFor` laws) | 0 |
| **Car 8** | `MT-502` | `handoff/mt/MT-502-validator-linear-arith-soundness` | `0cffc7365da9590088681f862fe6af0792a9ff69` | Wave 1 V1 (`valint`, `linear`) | 0 |
| **Car 8** | `MT-473` | `handoff/mt/MT-473-validator-joins-soundness` | `c443f3732a3215c4b25c7e9195347d0f10ef0780` | Wave 1 V2 (`joins`) | 3 |
| **Car 8** | `MT-470` | `handoff/mt/MT-470-validator-quantifiers-rewrites-soundness` | `d166511753d6dc7d41f2208c4d946674934ffc5a` | Wave 1 V3 (`quantifiers`/`rewrites`) | 8 |
| **Car 8** | `MT-539` | `handoff/mt/MT-539-validator-float-hull-soundness` | `a7d7947f9d83143eace4e430ddd1d5cbd4f07fca` | Wave 2 V4 (`floatFacts`, hull) | 2 |

### Wave 3 — Post-Validation MIR TCB & Frontend Ghost/Proofs (4/5 Queued, 2/2 PASS; 1 in Final Rev 5)
| ID / Wave | GitHub Handoff Branch | Commit SHA | Area | Status | Bugs |
|---|---|---|---|---|---:|
| `MT-550` (`M6`) | `handoff/mt/MT-550-mir-mono-validationmono-prune-soundness` | `d563cac61b82f506bd80a2b1603c23d14e237064` | `mir/{mono,validationmono,reachability/prune}` | Queued (2/2 PASS, `-31.3% link_prune`) | 7 |
| `MT-560` (`F1`) | `handoff/mt/MT-560-elaborate-ghost-proofs-soundness` | `adacdf35535a623c35755e45604db1f096893863` | `elaborate/{checkghost,proofs,expr}` | Queued (2/2 PASS) | 6 |
| `MT-564` (`M4`) | `handoff/mt/MT-564-mir-opt-copies-inline-cfg-soundness` | `f0b181bf082150de3f62af735bad29afd65db230` | `mir/opt/{copies,inline,cfg,common,opt}` | Queued (2/2 PASS) | 8 |
| `MT-569` (`M7`) | `handoff/mt/MT-569-mir-verify-abi-emit-soundness` | `49f98a05cd9a6561d11e7ee828582eec91cae546` | `mir/{verify,abi,emit}` | Queued (2/2 PASS) | 19 (6 groups) |
| `M5` | `handoff/work/482f078d/mir-copies-elision-termination-soundness` | `8b189713bc146f22076e64f9d9b2eecb7f171864` | `mir/copies/*.tersus` | Rev 4 certified (`9,228/9,228`, Review 2 PASS); Rev 5 closing 2 small `termination.tersus` edge cases (whole-SCC `anyNonStdLangNoShrink` + all `inComp` calls) | 7+ |

### Wave 4 — Remaining Frontend, Lowering, Async/Coro, & Outer Compiler TCB (4/5 Queued, 2/2 PASS; `F5` Needs Rev 2)
| ID / Wave | GitHub Handoff Branch | Commit SHA | Area | Status | Bugs |
|---|---|---|---|---|---:|
| `MT-591` (`F3`) | `handoff/mt/MT-591-elaborate-patterns-consteval-soundness` | `51c8a7f7247403284f27ebbeb2b3b181ba160ff4` | `elaborate/{pat*,patterns,consteval,preds,invariants,refs}` | Queued (2/2 PASS, `9,425/9,425`) | 6 |
| `MT-597` (`C1`) | `handoff/mt/MT-597-compiler-validate-abi-elf-soundness` | `4ef344bb2a60854f5b1f9b7c5a3a5981a83427eb` | `compiler/{validate,selectedcheck,libbuild,nativeabi,elf,handoff}` | Queued (2/2 PASS, `9,408/9,408`, 9/9 integration) | 10 |
| `MT-601` (`F2`) | `handoff/mt/MT-601-elaborate-traits-dyn-soundness` | `5390c79f0b0e59ca82779ff2d25124fcaab7a0df` | `elaborate/{traits,traitresolve,traitimpl*,dyn*,implchecking}` | Queued (2/2 PASS, `9,428/9,428`) | 7 |
| `MT-604` (`F4`) | `handoff/mt/MT-604-elaborate-lower-mir-soundness` | `525df1ecc746369066061069a714e5320acf21bb` | `elaborate/lower/{lowerbuild,lowerexpr,loweriface,lowerout,lowerplace,lowerstate}` | Queued (2/2 PASS, `9,428/9,428`, `-9.0% fe_lower`) | 7 |
| `F5` | `handoff/work/482f078d/elaborate-async-coro-closures-soundness` | `6872c37a43255ca45a0c648e5ba709596fd099be` | `elaborate/{asyncfn,asyncspecs,asyncblocks,closures,callableargs}` + `lower/lowercoro{base,own,routine,spec}` | Rev 1 certified (`9,421/9,421`, Review 2 PASS); needs Rev 2 for 4 Review 1 findings (see §2 below) | 9 |

### Wave 5 — Remaining Compiler & Frontend Subsystems (All 6 Implemented/In-Progress on `dcfacbf0`)
| Wave | GitHub Handoff Branch | Commit SHA | Exclusive Scope | Status |
|---|---|---|---|---|
| `M8` | `handoff/work/482f078d/mir-full-analysis-link-pack-soundness` | `a74d63cdb3e1d01551b8370ee5b50fc6265332f2` | `lib/mir/{full,analysis,instances,link,nativeabi,origins,pack,reader,writer,support}` | **Certified (`T1 == T2`, `9,558/9,558`, 0/6 -> 6/6 incl. live `42 = 99` tuple `mayBe` exploit!)** — needs 2 independent reviews |
| `F6` | `handoff/work/482f078d/elaborate-quantproof-rewrite-soundness-wip` | `ff289d482243229a6fe68ca2baa061ed412a0b7d` | `lib/elaborate/{quantproof,rewrite,core,statenorm,state,elabstate}` | WIP snapshot (clearing final proof obligation before Stage 1 bootstrap) |
| `F7a` | `handoff/work/482f078d/elaborate-typecheck-calls-soundness-wip` | `447d43038f701cb0e5c731f9d43f150648d21fd2` | `lib/elaborate/{elaborate,expr,check,checkfn,calls,expcalls,expplace,exprmethods,exprnumeric}` | WIP snapshot (`perf_guard lint = 0`, in Stage 1 `frontend.ll`) |
| `F7b` | `handoff/work/482f078d/elaborate-decls-derive-exports-soundness-wip` | `bb5b95107ecb14fb8602e160fa6cda5fe6f3b5e6` | `lib/elaborate/{checkdecls,checklocals,derive,templates,records,exports,units,wire,out,transfer,snapshot,resolve,decls,builtins}` | WIP snapshot (clearing final proof obligation before Stage 1 bootstrap) |
| `F8` | `handoff/work/482f078d/elaborate-coro-lower-spec-soundness-wip` | `49a362b187ae9dd96013d31c720a5312b54da214` | `lib/elaborate/lower/lower.tersus` ONLY (strictly disjoint from `F4` & `F5`) | WIP snapshot (`T1` built, verifying imported `Instance` + `where 'a: 'b` UAF fix) |
| `C2` | `handoff/work/482f078d/compiler-stddeps-bootstrap-backend-soundness-wip` | `16159c73244930a133d3939410c52e5dcb1b2c7f` | `compiler/{stddeps,bootstrap,backend/{backend,wire,ownership},stdcache,os,receipt,proofassist,proofedit,proofreplay,cliargs,clioutput}` | WIP snapshot (`check compiler.tersus` + `fmt` + `perf_guard lint = 0`, in Stage 1 bootstrap) |

### Planned Wave 6 (Not Started — Completeness & Final Remaining `assume`s)
- **`P1`** (`lib/parser/{syntax/*,lexer/*,format/*}` — 2 `assume`s in `stmts`/`proofs`, 34 depth caps)
- **`D7`** (`lib/data/{reader,defs,validator,arena,ast,meta,codec/floatbits}` — fuel-bounded `nameValue`, 6 validator depth caps)
- **`M9`** (remaining `lib/mir/encode/{scalarblocks,types,variants,notes,quantifiers,request,literalfacts,sequencefacts,pointersteps}`)

---

## 2. Open Review Findings & Exact Resumption Steps

### Open Review Findings on In-Flight PRs
1. **`F5` (`handoff/work/482f078d/elaborate-async-coro-closures-soundness`, Review 2 PASS; 4 Review 1 findings to fix in Rev 2):**
   - **[CRITICAL] `lowercoroutine.tersus` / `lowercoroown.tersus`:** `entryInvLB` checks loop invariants only on entry; back-edges across `await` jump directly to `trampLB`, silently accepting broken invariants on iteration 2+. Also drop `f.term >= 0 ||` in `lowercoroown.tersus:741,1664,1889` so non-awaiting loops inside `~` async fns keep native `LoopRec` (`inv` + `shrinks`). Carry `lp.inv` across `State::LoopK` and check on both entry and back-edges.
   - **[HIGH] `lowercoroutine.tersus:1461`:** Totality gate checks `f.term < 0` instead of `AstTermination::MayDiverge`, allowing `async fn f(n: Int) shrinks n { while true [{}] ~ { await ... } }` to bypass it. Check payload via `coroTermIsMayDiverge`.
   - **[HIGH] `asyncfn.tersus:503`:** Remove `if !mutRefOnly` guard around `st.generics.lookupIndex(base)` in `asyncTypeHasInteriorMutGo` so generic structs with `&mut` fields are rejected cleanly.
   - **[HIGH] `closures.tersus:190-195, 265-295, 1295-1336`:** Do not rewrite `AstProof::BVar` (corrupts shadowed `forall` binders); keep capture-only `requires` in `restIns` when `&mut self` method calls or nested `&mut` fields can mutate the capture.
   - **[MEDIUM] Prune 3 redundant `ghost fn` lemmas** (`coroNodeIdValidNegative`, `coroScalarKindSoundness`, `closureRankOrderLaws`); keep/strengthen `coroOwnJoinLaws` & `capModeJoinLaws`; use `closureRankAllowsBound` in both `makeClosureImpl` & `synthesizeClosure`.
2. **`M5` (`handoff/work/482f078d/mir-copies-elision-termination-soundness`, Review 2 PASS; 2 tiny Review 1 closures in `termination.tersus:1059-1152`):**
   - Replace `anyNonCopyNoShrink` with whole-SCC `anyNonStdLangNoShrink` (closes 4-node indirect `Wrap -> Box -> Bad` user shrink-less `Clone`/`Eq` cycle).
   - In `nonStdShrinklessCallsUseStrictSelfPart`, check **all** `inComp` calls (not just `!hasShrinks`), fail closed on indirect `call`/`spawnTask`, fix `tupleindex` opcode, and verify `Parts` measure refers to `self` on 2-param `Eq::eq`.
3. **`M8` (`handoff/work/482f078d/mir-full-analysis-link-pack-soundness`):** Already certified (`T1 == T2`, `9,558/9,558`); run 2 independent fresh read-only reviews on `a74d63cdb3e1`.
4. **`C1` (`MT-597`):** Wire `python('compiler_validate_abi_soundness')` into `tersus/scripts/run_integration.py` once waves merge (intentionally omitted for strict file-disjointness).

### Exact Order to Resume on a Fresh Machine/Session
1. **Land `MT-536` (`handoff/mt/MT-536-car-compiler-proof-erasure-perf`) first** — rebase onto current `master`, re-converge `T1 == T2` (note `MT-603`'s `scripts/lean_recert.py` cuts recert time by >50%), verify `check-ir` 4/4 + `check-alloc` 19/19 + `60/60` `ghost_erasure_regression.py` + `cold == warm driver.ll`.
2. **Land the 4 remaining Tier-1 Cars:** `MT-529` (E1–E3), `MT-531` (E4–E6), `MT-532` (M1–M3), `MT-543` (D2b–D5).
3. **Fold & land Cars 6–8** from the 12 queued singletons (grouping in §1 table above), then fold **Wave 3 Car** (`MT-550 + MT-560 + MT-564 + MT-569 + M5`) and **Wave 4 Car** (`MT-591 + MT-597 + MT-601 + MT-604 + F5`).
4. **Review `M8`**, finish bootstrapping/reviewing **Wave 5 (`F6`, `F7a`, `F7b`, `F8`, `C2`)**, and optionally execute **Wave 6 (`P1`, `D7`, `M9`)**.

### Standing Verification & Policy Checklist (Every PR/Car)
- Zero `assume`/`axiom`/`extern`/`~` on proofs; zero `P => P` tautologies or disconnected/redundant wrapper lemmas; `0` leaked ghost defs & `0` dead proof-only runtime calls in `tersus.ll` / unit `.ll`; `0` `^define .*@.*clone\.`.
- `bootstrap/perf_budgets.json` and `bootstrap/runtime.sha256` UNCHANGED; bare 65B `bootstrap/tersus.sha256`; `T1 == T2`, `R1 == R2 == R0`.
- `scripts/check_format.py` PASS, `scripts/perf_guard.py lint --strict-base` = 0, `scripts/rename_duplicate_cases.py` = 0, `scripts/perf_guard.py check-ir` 4/4 OK, `scripts/perf_guard.py check-alloc` 19/19 OK, fresh uncached `validate-self` PASS, full 16/16 fresh corpus shards PASS, and 2 independent read-only reviews PASS before merge-train submission.
