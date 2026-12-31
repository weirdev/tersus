# Debugging proofs with `tersus proof`

`tersus check` decides whether a program validates. `tersus proof` is a
read-only tool for understanding that decision. It does not run the program
or turn a diagnostic result into a compiler verdict.

## Find the obligation

```sh
tersus proof explain example.tersus
tersus proof explain example.tersus --at 12:5
tersus proof explain example.tersus --at 12 --function checkIndex --json
```

Without `--at`, `explain` looks for the first validation refusal in frame order.
With `--at`, use a one-based line and column in the entry file. Leave off
the column to see all mapped statement boundaries and checks on that line.
`--function` narrows those coordinates to a validation frame; it does not
switch the source file. Location queries cover the entry body and source-authored
functions and methods with retained source marks. The output keeps different frames,
blocks, and checks separate: a statement boundary is before the statement;
a check may come after some of the statement has already been lowered.

Try it from `tersus/` on a copy of [frame_facts.tersus](examples/frame_facts.tersus):

```sh
work=$(mktemp -d)/work.tersus
cp examples/frame_facts.tersus "$work"
./tersus proof explain "$work" --at 10:1
```

The `affirm` about element zero has both a boundary and a check. Now change
`items.set(2, 99)` to `items.set(0, 99)` in the copy and run
`./tersus proof explain "$work"` without a location. The write overwrote
`10` with `99`, so the assertion that element zero is unchanged is false.
For a symbolic write index, the explanation instead names the missing fact:
the read and write indices must differ. See [Writing Tersus](WRITING_TERSUS.md)
for how to track the old value without cloning the list.

Use `--json` to see the facts in the attempted slice, counts for the full
stored context, and the limits of the search. A boundary reports the stored
context, not the set of all statements the solver could derive from it. Terms
are numbered within a visit; the same source name can denote a different term
after a write or a shadowing declaration. Compare term IDs only within one
visit. A branch join reports the joined state, not all the facts from each
branch. When the tool can explain a failed check, `diagnostic.visit.explanation`
reports a reason and, where known, the read index and the two integer values.
When a check fails or hits a search budget (`slice`, `sat`, `row`, or
`template`), `diagnostic.visit.crowding` attributes the pressure across all
four budgets: stored and skipped templates (`templates.by_origin`),
saturation instance producers (`saturation.by_origin`), admitted relevance
slice facts and hub terms (`slice.by_kind`, `slice.by_origin`,
`slice.top_hubs`), and read-over-write split targets (`row_splits.by_target`),
annotated with source coordinates, call origins, and symbol names.

`--json` emits one versioned object. `snapshot_sha256` identifies the captured
compiler input. A source site includes its coordinates, frame and diagnostic;
package/module identity is present only when known. Look at the per-site
status as well as the top-level status: `mapped` means a location was found,
not that validation reached it. `unproved` means no proof was found, not that
the goal is false. A previous failure can prevent a later statement from being
reached. Scoped obligations, synthetic loop checks, and source locations that
do not survive lowering can have partial or no coverage. Failed obligations
inside `affirm ... by { ... };` proof blocks (including `define`, `affirm`,
bare ghost lemma call preconditions/decreases, and `if` condition definedness
checks) retain their inner source line and column mappings in both `tersus check`
and `tersus proof explain`.

## Try a larger search

```sh
tersus proof explain example.tersus --at 12:5 --budget deep --json
```

Deep mode first runs the ordinary check. If a supported relational check is
unproved, it retries the same goal from the same pre-check facts with a larger
slice budget and a wider search radius. Deep mode does not change later checks or write a normal verdict
cache entry. A result of `deep: proved` means the larger search found a proof;
the file still needs to pass `tersus check` at the ordinary budget. If no proof
is found, inspect whether the needed fact is absent, or try writing and
checking a smaller `affirm` that connects the existing facts to the goal.

## Try a smaller `affirm` without changing the source

Save this as `example.tersus`:

```tersus test:check-pass
x = 5;
return x;
```

Probe the goal just before the return:

```sh
tersus proof probe example.tersus --at 2:1 --goal 'x === 5' --json
```

A probe inserts one `affirm` into an in-memory copy of the captured entry file.
The parser and validator check it with the ordinary budget. `verified` means the
inserted goal was reached and the edited snapshot passed `tersus check`.
`observed_visit_proved_file_refused` means an observed visit proved the goal,
but the whole edited file failed validation. The refusal can be the same goal
on another incoming path; the tool does not infer that it was unrelated.
`not_confirmed` means the tool could not identify a
reached check for the inserted goal. A probe accepts a single ordinary proof
condition, not a scoped implication, a block of code, or an `assume`.

For a longer proof, replace the file and location below with the failed check
reported by `explain`. Ask the tool to try a short chain:

```sh
tersus proof suggest chain.tersus --at 12:5 --budget deep --json
```

Suggestions are deliberately limited. For a goal like `a0 < a20`, the tool
can split a long chain of nearby inequalities into shorter checks such as
`affirm a0 < a10;` and `affirm a10 < a20;`. It also tries a renderable goal
or a nearby `affirm` or branch guard. It prints a patch only if ordinary
checking succeeds and the original check is still reached and proved. It does not invent contracts or assume an unproved intermediate. No
patch means no tested edit passed, not that no proof exists.

A verified JSON patch gives `patch.path`, `patch.expected_sha256`,
`patch.byte_offset`, and `patch.insert`. Check the file hash before applying the
insertion, and run `tersus check` on the resulting file. The helper never applies
the patch. It currently edits only the captured entry file, not an imported
module or stdin.
