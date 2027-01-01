# Tersus V1: what the verification experiment established

31 December 2026 · Decision record for `tersus-ordering-traits-implementation-plan.md`, §4. The plan and shipping compiler are unchanged.

**Stop both patch lines.** Do not submit R11 or C2. Both catch the six original circular ordering proofs, but both still accept false proofs. C2 also breaks ordinary array equality and exceeds the cold emitter memory ceiling. No R12 or C3. Keep the fixtures, the traces and the measurements. This decision does not change the equality or ordering trait contracts.

## A test that separates the designs

A program checks `affirm r = 7; return r;` and prints 8. Master accepts it. R11 rejects it with the implementation next to the caller and accepts it when the implementation moves into the installed library. C2 rejects it in both places. Change just the constant to 7 and keep the circular proof: C2 still rejects it. Supply an independent proof by induction: all 12 honest typed controls check and print 7.

The trace matters. In typed `define` and `affirm` proofs, C2 detects the cycle. In the untyped axiom it withholds an unresolved guarantee even for the honest program. An explicit checked call restores that program. Inhabited controls and traces · R11 boundary diagnosis

## Results on the same source base

The C2 prototype changes 16 files (+728/−82) on `526acf47`. C1 failed validator self-check before reaching any target and gets no scores. R11 (`a04fa75b`) and its axiom experiments use the older `b19db4b2` base. Only master `526acf47` versus C2 isolates the prototype.

| Test | Master | C2 |
|---|---:|---:|
| Repository corpus, 134 suites | 9,231 pass | 9,201 pass, 30 fail |
| Original E0a false laws accepted | 6 | 0 |
| R11 suite: 116 labelled negatives | 94 accepted, 20 proof refusals, 2 type errors | 3 accepted, 111 proof refusals, 2 type errors |
| R11 suite: 79 positives | 79 accepted | 50 accepted, 29 axiom losses |
| Split library: 18 negatives / 6 positives | 18 / 6 accepted | 8 / 6 accepted |

The 29 array regressions are encoder errors (27 equality, 2 hashing). One more program loses the proof for recursive `Chain<T>`; its cause remains untraced. The two E0a proof limits persist and `c3z` stops at a type error. The focused report and raw logs distinguish observed failures from inferred causes.

**Do not sum these suites.** The 1,130-program comparison overlaps 189 of the 195 dependency cases and contains no split-library fixtures. Of 395 master accepts that R11 refused on proof grounds, C2 refuses 375 on proof grounds. Among the other 20, source inspection found 18 apparent contradictions and two apparently valid cases. After removing identifier-only copies, seven of nine apparent contradiction examples involve invariants; the others involve an impl checker and generic `ExactEq`. These are checked sources, not nine independently traced causes. The two apparently valid controls use `None` or an empty list.

C2 additionally refuses one false `u6` claim, loses 41 valid axiom cases and stops on two more array programs before validation. Five previous proof failures instead hit a saturation limit. The same nine programs crash in every arm. Neither a crash nor an early refusal counts as a proof fix.

## What to keep

- **Record the actual use.** The V0 trace shows that a typed use already has the selected provider's call chain. What was missing was the edge back from the borrower. A union over every implementation also rejects honest proofs. Give the checker the actual comparator identity at construction: C2 carried it in `targetDef`, whereas C1 guessed from the component calls in its body.
- **Separate a request for proof from proof success.** The cache experiment shows a cached caller cannot mask failure of a provider in the submitted batch set. Omission and timeout failed in isolated completion tests. None of this covers a provider the compiler never scheduled. A frame marked `proved-here` in a trace was encoded, not yet validated.
- **Keep mandatory checks separate from borrowing a conclusion.** The axiom experiment on R11 withheld all implicit function promises inside axiom clauses. All 8,797 other corpus cases kept their outcomes. All 43 valid frozen losses were recoverable, 41 with a single inserted call. Removing axiom dependency analysis too reopened eight library cases. C2 used a narrower rule and still lends concrete promises. Neither experiment implemented typed declarations. The R8 controls show a rule's precondition can silently become an assumption inside an external contract, even for a checked rule.

## Why the next change should be smaller

A specialized copy can lack a dependency because no fact was used, because elaboration never requested an instance, or because the compiler removed the evidence. C2 treats all three alike. It also rejects a harmless recursive array helper just because its generic proof is absent. Requiring every library proof inside every caller is no remedy: s1 R3 broke valid runtime lookups when an unrelated implementation read input.

**First candidate to investigate:** enforce the documented rule-input obligation in externally assumed contracts. With a rule requiring `n > 0` and concluding only `n = n`, `ext(0)` must not let its caller prove `0 > 0`. Test the checked-rule twin, `ext(1)`, an explicitly trusted positive assertion and the same rule in an ordinary body. Preserve argument, range, constructor and definedness checks when no postcondition is borrowed. This isolates a concrete defect without waiting for new syntax. Keep typed `axiom` and `proof` signatures as a separate proposed language change, not a tested result.

For V1 itself, begin with directly resolved named guarantees whose provider proofs are required in the same request. Verify self, mutual and acyclic cases, and ensure cached results cannot discharge missing prerequisites. Before extending that claim to specialization, carry the selected implementation, substitutions and the invariant facts actually used through copies and elision. Distinguish a known empty set from missing information. Withhold an unsupported guarantee, not the term or unrelated computation. If a required proof has no owner, fail that obligation. Keep `g2n` (an absent generic proof with no cycle) as a separate library test. Neither an all-implementation search nor blanket trust in installed std is acceptable.

## Resource gate

Matched measurements ran one unit at a time with verified affinity to four cores and four validation workers, identical runtime and toolchain. Each cold/warm pair used its own initially empty Tersus cache. One C2 observation per cell, bracketed by master, does not estimate variance.

| Cold peak RSS, KiB | Master before | C2 | Master after | Ceiling |
|---|---:|---:|---:|---:|
| Compiler | 4,488,772 | 4,496,544 | 4,489,036 | 4,600,000 |
| Frontend | 7,876,916 | 7,875,632 | 7,873,720 | 8,400,000 |
| Emitter | 7,189,184 | **7,253,088** | 7,187,392 | **7,200,000** |

Cold emitter RSS rose 64,800 KiB over the mean of the two controls and exceeded the ceiling by 53,088 KiB. Warm emitter RSS rose 40,048 KiB but passed. Emitter validation encoding took 115.284 s of 120 s, between the controls. All 18 emits exited successfully. Both C2 recombinations reproduced seed `734ed7d1…` and all four master recombinations reproduced `ed8c1956…`. Seed consistency does not waive the memory failure. No budget changed, no full Stage A certification, no merge-train submission.
