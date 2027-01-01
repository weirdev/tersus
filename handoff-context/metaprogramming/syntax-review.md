# Tersus metaprogramming: which syntax earns its place?

Second review · December 30, 2026 · [Design, revision 3](./metaprogramming.md) · [Worked examples, revision 3](./by-example.md) · [Compiler baseline `4bda78a753`](https://github.com/weirdev/tersus/tree/4bda78a753/tersus)

**Keep a new form only if replacing it with ordinary Tersus changes what the compiler must check, when it checks it, or what an API promises.** That removes the extra assertion form, eliminates one kind of partial impl, and gives a much narrower justification for `const if`. The largest remaining problem is a codec API that tries to recover a record schema from an arbitrary implementation.

This is a review of the two drafts, not an implemented language change. Examples marked as proposals use hypothetical library APIs.

## 1. Two different things already happen at compile time

### Proving a fact is not computing a value

Drop `const affirm`. `affirm` is checked statically using the facts at that program point. It may refer to values only available at runtime. If evaluation is itself required, name the computed result and then prove the property:

```tersus
const WIDTH: Int = twice(4);
// In a checked body:
affirm WIDTH = 8;
```

This exposes two useful failure locations: computing `WIDTH` could fail, or the computation could succeed and the assertion be false. A second assertion keyword does not improve either diagnostic. The [current evaluator](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/consteval.tersus#L697-L706) skips validation statements. Keep it that way: evaluating does not grant proof authority.

One qualification to the earlier answer: `affirm record.hasUniqueFieldNames()` inside a general generator is a proof obligation, not an input filter. If the property follows from the record API, supply the contract. If a particular input file may contain duplicates, check for them and return an error with both source locations. After a successful check, prove or use the uniqueness guarantee. Never let a failed proof decide to emit a different program.

### An actual mismatch in `ready`

The draft writes `affirm return === (g.parsed && g.authorized);`. On the pinned parser, [conjunctions are split into clauses](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/parser/syntax/proofs.tersus#L1413-L1438) and [a connective nested as an equality operand is rejected](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/parser/syntax/proofs.tersus#L1001-L1021). Splicing a quoted `Expr<Bool>` containing `&&` into the same position does not fix this. It would either fail or bypass a restriction on handwritten proofs.

Use the existing implication language. Write the exact contract as:

```tersus
[{
    affirm return = true => g.parsed = true;
    affirm return = true => g.authorized = true;
    affirm g.parsed = true && g.authorized = true => return = true;
}]
```

For a structural specification generate proof clauses, not a runtime Boolean expression masquerading as a proof. At zero fields emit `affirm return = true;`. For the two-field policy above, adding a third checked flag should break the last implication until the author revises the policy.

I enumerated all 30 input/result assignments for records with zero through three Boolean fields. The clauses matched conjunction in every case. Removing any one clause admitted a wrong result. This checks the logical equivalence independently, not Tersus parsing or proof acceptance.

### The exact codec law needs a projection, not another equality

The example says `decode(encode(x)) = Ok(y)` with `y === x`. If `=` is read as Tersus equality, this can accept a lossy result. The [standard `Result` impl](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/std/eq/eq.tersus#L474-L476) uses the payload's `Eq`. Take the draft's `Key`, where equality ignores `cache`. Decode `(7, 9)` as `(7, 0)`. The result can compare equal to `Ok(x)` even though the decoded value is not identical to `x`.

Bind the actual result `r`, then check two existing propositions, in order:

```tersus
affirm r is Result::Ok;
affirm (r as Result::Ok).value === x;
```

The tag check rules out a vacuous implication when decoding fails. The projection checks the actual payload without requiring `Eq` on the error type. Retain the full-input consumption and budget obligations. A public-view law should project both values through that view explicitly.

## 2. The deciding example for `const if` is a type error

The draft's `firstOr<n>` is a better example of when **not** to use a static conditional:

```tersus
fn firstOr<n>(xs: &Array<Int, n>, fallback: Int) -> Int {
    if n = 0 { return fallback; };
    return get(xs, 0);
};
```

Both operations are meaningful for `Array<Int, n>`. Only the bounds proof depends on the path. Tersus already [validates with a symbolic size and specializes native copies](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#L2206-L2208). The existing [variadic `leading`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/examples/variadic.tersus#L38-L42) uses ordinary `if` for the analogous case. This is not a claim that all known tests are optimized away.

Now consider a record whose fields are *different types*:

```tersus
// Proposal. Accept a flag only when true and an attempt count only when positive.
struct Checks { authorized: Bool, attempts: Int };

fn ready(c: &Checks) -> Bool {
    const for field in type(Checks).fields() {
        const if field.ty = type(Bool) {
            if !field.get(c) { return false; };
        } else {
            if field.get(c) <= 0 { return false; };
        };
    };
    return true;
};
```

For `authorized`, only `!c.authorized` is legal. For `attempts`, only `c.attempts <= 0` is legal. Ordinary `if` plus later constant folding would have to type-check both, which is too late. The desired result contains two **runtime** tests and no type test. The `else` is deliberately only valid for the present shape. Adding a string must produce a diagnostic at the field; a production recipe should explicitly reject unsupported types. An ordinary trait such as `Ready` is preferable when every type has one reusable policy. Per-field, per-profile decisions are the compelling reason to support expansion.

| Alternative | What it buys | Decision |
|---|---|---|
| Infer static selection whenever ordinary `if` happens to fold | No extra word | Reject. Replacing a parameter with a constant must not silently waive type checking of an arm. |
| `inline if` / `inline for` | Signals expansion | Prefer `const`. `inline` already suggests an optimization to Tersus readers. Here failure to decide must be an error. |
| One `const if` for both known and symbolic guards | Guaranteed specialization at every call | Do not start here. The same spelling would skip an ill-typed arm in one function but require both arms in another. Start with guards known at the expansion site. Ordinary `if` handles symbolic facts. |
| Ordinary `for` over fields, like a variadic pack | Fewer words and a strong precedent | Keep `const for` for per-element elaboration. [Pack loops](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#L1026-L1043) check one body against shared bounds. Field expansion can give each occurrence different operations. An ordinary loop in a generator iterates data without generating copies of its body. |
| One `const if` for imports and statements | Two conditional forms instead of three | Keep `cfg if`. An optional dependency must be absent before [import seeding](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/load.tersus#L568-L594). A program constant may itself require that import. Top-level entry files also contain executable statements; position is not a reliable phase marker. |

Keep `cfg if … else …` over paired `@cfg` attributes: the latter make the programmer maintain two complementary guards. Allow a single feature spelling in the closed marker/guard scope. Do not make unqualified feature names visible to ordinary code.

## 3. `by` works best when it replaces exactly one body

`impl Codec<Cart> for CartJson by json::record();` puts the declared interface first. `@derive` is shorter only when it implies a target and a trait. It would require expanding [the existing attribute grammar](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#L40-L59). `= recipe()` looks like a returned runtime value; `= splice(recipe())` asks every consumer to learn the syntax for composing open code. Keep `by` for functions, complete impls and named modules.

**Drop the hybrid `impl … by recipe() { … };` in the first version.** It infers what gets generated by looking at what is missing. Delete a handwritten decoder and a different one can silently appear. Add a required trait method and a wildcard recipe can supply it without a visible decision. Prefer ordinary mixed impls with `by` on individual generated methods:

```tersus
impl Codec<Cart> for LegacyCart {
    fn encode(self: &Self, cart: &Cart) -> Json
        by json::encodeRecord();

    fn decode(self: &Self, input: &Json) -> Result<Cart, DecodeError> {
        return readLegacyCart(input);
    };
};
```

The extra signature is worth it here: removing `decode` now produces an ordinary missing-method error unless the trait itself provides a default. For complete impls the recipe must declare which methods and ghost methods it supplies. New required slots are not an implicit request to synthesize arbitrary code.

## 4. Project a field from a recipe, not from a codec type

`json::field(PublicV1, Order.updated)` assumes every `Codec<Order>` exposes a member called `updated`. A legal codec could encode the whole order as one string, an array, or a versioned union. Even if it was generated, the consumer should not need a private implementation body or compiler history. This is the most important library API correction.

Even a structural codec is ambiguous. `PublicV1` can implement both `Codec<Order>` and `Codec<Shipment>`. Both records may contain a `Line` and have different rules for `Line.quantity`. Adding the root to the projection fixes ambiguity but not opacity. Project from a typed plan instead.

**Make type operands explicit.** `onType(List<Line>)` and `onField(Pair<Int>.first)` are hard cases for the original rule “look at the callee's parameter type.” The [parser reads expressions as arguments](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/parser/syntax/syntax.tersus#L2839-L2855) before the callee is checked. Angle brackets already express comparisons, and a [local can share a type's name](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#L1198). `type(Pair<Int>).first` gives the parser a definite type operand. It uses the reserved `type` token, scopes the operand, and works with aliases, qualified names and nested generics. A bare `Order.updated` keeps its ordinary value meaning. Handle equality in a static guard compares canonical type identity, never user-defined equality on the reflected values.

The library can then replace `onType` and `onField` with one `on` helper bounded by a selector interface. The two handle types still differ. This costs a few characters for simple names but removes context-dependent parsing and duplicate rule methods.

```tersus
// Proposal: a typed, reusable plan, separate from the runtime adapter.
meta fn publicV1() -> json::RecordRecipe<Order> {
    order = type(Order);
    return json::record(
        on(type(vendor::OrderId)).using(IdText { }),
        on(type(Instant)).using(EpochSeconds { }),
        on(order.updated).rename("updated_at").using(UtcText { }),
        on(type(Line).quantity).rename("qty").decodeWith(IntOrLegacyDigits { }),
        on(order.rush).missing(false)
    );
};

struct PublicV1 { };
impl Codec<Order> for PublicV1 by publicV1();

// Inside a function:
updated = splice(json::field(publicV1(), type(Order).updated));
```

Retain `by json::record()` for the common case. Name the plan only when it is reused, projected or exported. The expected result determines `Order`; a nested selector such as `Line.quantity` cannot infer the root. A consumer with only the compiled codec can call it, not interrogate it. Export a plan or a typed accessor explicitly if clients need one.

| Question | Proposed rule | Counterexample |
|---|---|---|
| Which field? | `type(Order).updated` has a static type like `Field<Order, Instant>`. Check owner, variant and value type. | `on(type(Line).quantity).missing(false)` fails at the rule, not in a generated decoder. |
| Which occurrence? | `type(Line).quantity` covers all `Line` occurrences. Override `type(Order).returned` with a separate list/element recipe to change only that subtree. | Purchased and returned lines can have different wire formats despite identical field declarations. |
| Where does the adapter value come from? | Supply an actual provider, not just its type. Initially allow closed reconstructible values, or an explicit factory for configured providers. | A date formatter may need a timezone. Inferring its type does not supply that value. |
| Is the representation stable? | Use inferred fields for local defaults. A public versioned schema should opt into explicit inclusion/exclusion and fixed wire names, including nested records. | Adding `internalNote` can change what is sent while exact round-trip validation still succeeds. |

Keep local adapters rather than one global derive on the data type. They work for foreign types under the [orphan rule](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#L158) and let two profiles coexist. Prefer a library helper to inventing a new adapter-declaration keyword.

## 5. Which advanced forms can wait?

- **`field.get(c)` versus `c.(field)` or `c.[field]`.** Keep `get` for reads and shared borrows in the first release. It must not materialize or clone the field. Do not promise all place semantics: [the assignment parser](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/parser/syntax/stmts.tersus#L1654-L1731) recognizes field chains, not method-call destinations. `field.get(c) = false;` is not a supported field assignment. If mutation becomes essential, prefer one real projection form such as `c.(field)` in both the expression and assignment grammars, rather than adding methods for every access and compound assignment. Test mutable borrowing and alias conflicts too.
- **`meta fn` versus inferring the stage from `const fn`.** Keep the explicit boundary for exported generators. A helper with only scalar arguments and a scalar result can still consult a compile-time input internally. Inferring its stage from the body could silently remove its runtime API after a refactor. Ordinary `const fn` promises runtime usability; `meta fn` promises no runtime entry. Enforce the distinction transitively, with one evaluator.
- **`quote` and `splice` versus typed builders.** Start with typed builders for methods, declarations and proof clauses. A record traversal alone does not justify general quotation. Add it when libraries need to store, combine and reinsert open expressions. Prefer `meta::quote(expr)` and `splice(expr)` for expressions. A bare `quote { … }` can swallow the block in `if quote { true } else { false }` when `quote` is a Boolean. [The parser already guards similar ambiguities](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/parser/syntax/syntax.tersus#L2514-L2530), and [an unrelated `quote` function exists](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/lowerstate.tersus#L541). Resolve the intrinsic by identity, before ordinary argument evaluation. `quote! { … }` is unambiguous but introduces a macro convention for one operation. Keep separate categories for executable expressions and proof clauses.
- **`module … by … to …` versus a separate export command.** Keep the destination in the marker so reviewers see which file is authoritative. The command performs the write; it never chooses a second path. Define virtual and saved module identity consistently, including [single-file collapse](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#L154). Adding a sibling file must not silently change what an import denotes between the two modes.

The first acceptance test should be the mixed `Bool`/`Int` record, with an invalid third field, a deliberately wrong generated branch, and a separate handwritten proof. If ordinary constructs pass the same test with the same guarantees, prefer them. Otherwise the remaining syntax has a concrete job.
