# Documentation and examples plan

## Merged: MT-558, PR #816

Start with `tersus/WRITING_TERSUS.md` and `AGENTS.md`. Keep `tersus/LANGUAGE.md` as the language reference, `tersus/PROOF_HELPER.md` for refusal diagnosis, and `tersus/TESTING.md` and `tersus/compiler/fixtures/README.md` for executable test conventions. `tersus/examples/README.md` indexes working examples and intentional refusals.

The original work made the guides executable, modernized 47 programs, synchronized byte-counted example fixtures, and added guide checks to CI. No unmerged changes from this phase remain. When updating a proof, preserve inputs, postconditions, termination and arithmetic semantics. Show the failed obligation instead of adding an assumption, relaxing a claim or changing a checked operator to wrapping.

## Implemented on the arithmetic branch: MT-576

The arithmetic follow-up updates the writing and proof guides, language reference, numeric design notes, example index and 19 programs. Examples to inspect first:

- `examples/hashmap.tersus`: an `I128` return type sets the width for a weighted sum without converting each operand.
- `examples/strings.tersus`: `sum += *s.getRef(i)` has inferred loop bounds and retains the output contract.
- `examples/build_list.tersus` and `examples/parallel_sum.tersus`: `Int::fits` replaces paired bounds under `forall`. Type the initially empty lists because the proof uses them before the first `push`.
- `examples/rejected/forall_invariant_gap.tersus` and `examples/rejected/unmet_contract.tersus`: keep the intended refusal rather than a parse or type failure.

Across the same 47 programs, the arithmetic changes removed 51 `I128::from` calls and 13 hardcoded signed 64-bit limits. Wrapping operators stayed at 35. Source size changed from 48,377 to 47,382 bytes. All 41 runnable examples had identical outputs and assumption reports. Forty had no assumptions and one retained its existing illustrative axiom. The six negative examples still failed on their intended proof obligations.

## Remaining checks on the next base

1. Reconcile the arithmetic guide with newer `LANGUAGE.md` text on scoped proofs, constants and predicates. Recheck the `Option` example and the function-pointer contract grammar rather than copying old limitations into revised docs.
2. From `tersus/`, run `./tersus test WRITING_TERSUS.md LANGUAGE.md PROOF_HELPER.md TESTING.md examples/README.md compiler/fixtures/README.md tests/corpus/examples.tests`. These checks overlap corpus coverage. Run `./tersus test` on files with test declarations; `check` alone skips test bodies.
3. For each modified example run `check`, `run` where appropriate, `assumptions` and `fmt --check`. Compare to the base. Keep `SOURCE` lengths and bytes in `tests/corpus/examples.tests` synchronized. Preserve refusal stages and reasons for negative fixtures.
4. If additional changes are needed, refresh the corresponding executable examples and evidence alongside the implementation. No other documentation rewrite is pending.
