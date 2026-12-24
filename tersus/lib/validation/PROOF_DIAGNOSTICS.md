# Validator proof diagnostics (version 1)

The validator's regular stdin format is a nonnegative batch count followed by
that many wire functions. Its verdict line and legacy exit line do not change.

The diagnostic entry point is built and certified on demand for `tersus proof`.
It shares the ordinary sweep and accepts the same batch framing for its
self-check, but its JSON formatter is not linked into the normal validator.
The normal validator rejects diagnostic requests and keeps its existing verdict
protocol and cache behavior.

To diagnose a single function, send `-1 1 <block> <step> <deep>` followed by
whitespace and **one** wire function (no batch count). `deep` is `0` or `1`.
Selectors use wire block IDs and zero-based indexes into `ExecutionBlock.steps`:

- `-1 -1`: the failure returned by the normal sweep, if it can be observed.
- `<block> <step>`: the first observed visit to that real top-level step.
- `<block> -1`: the first observed visit to that block's terminator, after its
  steps and before handling its outgoing edges. It is not a proof result.

Stdout is one JSON object plus a newline. `normal` is the normal verdict
(`code`, `hints`, `block`, `step`); its indexes can refer to synthetic lists and
must not be treated as selectors. `visit` names the instrumented site, including
whether it was visited during a loop sweep. An unsupported site can yield
`status: "partial"` with no visit or no goal. `coverage: "partial"` means this
isn't a log of every visit. In particular, scope bodies, branch arms, synthetic
loop checks, empty jump shortcuts and loop terminators are not instrumented.

A relational `Check` visit includes its resolved goal and a bounded sample of
stored facts, not the solver's derived closure. `stored_facts.source_counts`
distinguishes the selected slice from the full state (`state_counts`). There
are at most 16 displayed facts per kind and at most 8 arguments or limbs per
entry. `trace` reports the normal goal-slice walk, replayed at the observed
site; it does not trace template instantiation, case splits or inference.
`candidate_relations` are syntactic probes, not proofs or proposed source edits.

Deep mode retries an unproved relational `Check` against the same stored facts
with one larger slice budget (4096, rather than the default ladder ending at
1024). It introduces no assumptions, does not update the sweep, and does not
change the normal verdict. `deep: "unproved"` means this bounded retry did not
find a proof, not that the goal is false.
