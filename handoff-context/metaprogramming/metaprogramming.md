# Checked metaprogramming and conditional compilation for Tersus

Design proposal · December 30, 2026 · [source baseline `4bda78a753`](https://github.com/weirdev/tersus/tree/4bda78a7536bc569f0c96e1ac1fb7c50184af1b8/tersus) · No compiler changes. All new syntax below is illustrative.

**Give libraries the same ability to generate implementations and proof steps that the compiler uses for `Eq` today. Keep the authority to decide whether they are correct in the ordinary checker and validator.** A library should be able to derive a codec and help prove its round trip. It should not be able to declare the round trip true.

Start with two common jobs: compile against an optional dependency without loading it in the default build, and write a function over every field of a record without repeating the field list. Neither needs a plugin API or a preprocessor. The first requires a decision before imports. The second requires resolved types. Putting both decisions in one phase creates an import cycle in the language design.

[Worked examples](./by-example.md): a serialization library with per-type and per-field overrides, an entire state-machine module from a file, typed SQL, and Tersus's own AST visitors. The workflow demo includes the input, generated Tersus source and a runnable host model.

## Reading the syntax

**Put the decision where the reader expects it.** A build choice starts with `cfg if`. Compile-time work inside a function starts with `const`. A declaration whose implementation comes from a library says `by` where its body would go. Only the person writing a generator needs to learn quotation.

```tersus
// Choose which import exists.
cfg if accelerated {
    import fast::bits { popcount };
} else {
    import app::portable { popcount };
};

// Inside a function: choose code or repeat it.
const if WIDTH = 8 { return narrow(x); } else { return wide(x); };
const for field in meta::fields(Gates) { visit(field.get(g)); };

// Supply a body without changing its public declaration.
impl Codec<Cart> for CartJson by json::record();
fn parse(s: &String) -> Result<Command, Error> by cli::parser();

// In package.tersus: give a generator a module of its own.
input orderFlow = "spec/order.flow";
module order by flow::compile(orderFlow);
```

These are separate examples. `by` never means “run this at runtime.” The compiler knows the requested output from the declaration on its left. A recipe returns a checked kind of syntax, not source text. A `fn` wants a body, an `impl` wants method bodies, and a package `module` wants declarations. The rules inside `json::record(…)` are library calls. The language doesn't grow a grammar for JSON, SQL or every future customization.

## 1. What a programmer writes

### One public contract, two builds

```tersus
// package.tersus — finite, package-local build inputs
feature accelerated: Bool = false;
```

```tersus
import app::spec { countSpec };
cfg if accelerated {
    import fast::bits { popcount };
} else {
    import app::portable { popcount };
};

fn count(x: Byte) -> Int
    [{}]
    [{ affirm return = countSpec(x); }]
{
    return popcount(x);
};
```

`countSpec` is an independently written ghost specification shared by both implementations. Its definition **and transitive dependencies** must be configuration-invariant for an equivalence claim. If a helper changes with a feature, identical contract text is insufficient; prove the two specifications equivalent or report two separate results. The two implementations are ordinary functions; each must provide enough evidence to prove the same postcondition. With the feature off, no `fast` package is required. With it on, an absent dependency, an unproved call precondition or a result contract too weak to establish `countSpec` fails that build. A foreign routine with an assumed contract is not a proved implementation: surface that difference in the assumptions report.

This is stronger than comparing outputs on a few inputs. For this deterministic function, two validated implementations satisfying the same exact, total specification agree on the result for every legal input, relative to their assumptions. A contract that merely says `0 <= return <= 8` would not establish agreement. Nor does equal return value prove equal effects, costs or termination for a potentially diverging function.

### Reflect on a type, operate on a value

```tersus
struct Gates { parsed: Bool, authorized: Bool };

fn ready(g: &Gates) -> Bool
    [{}]
    [{ affirm return === (g.parsed && g.authorized); }]
{
    const for field in meta::fields(Gates) {
        if !field.get(g) { return false; };
    };
    return true;
};
```

`field` is known at compile time; `g` is read at runtime. `field.get(g)` denotes a **place**: it becomes `g.parsed` or `g.authorized` before borrow checking. It does not call a runtime getter, copy the field or index a table. `&field.get(g)` borrows that place, and `clone(field.get(g))` explicitly clones it. Only the resolved field operation has that meaning. A user method called `get` acquires no special behavior. The compiler checks the equivalent of:

```tersus
if !g.parsed { return false; };
if !g.authorized { return false; };
return true;
```

Three edits distinguish the guarantees:

- Omit `authorized` from the implementation. It still type-checks, but the postcondition fails when `parsed` is true and `authorized` is false.
- Add `reviewed: Bool`. Expansion visits it automatically. The **old exact contract** should fail because it no longer describes the result. The author must decide whether the new field belongs in the policy.
- Add `attempts: Int`. The type checker rejects `!field.get(g)`. Name the exact expansion: “`Gates.attempts` is `Int`; `!` needs `Bool`.” Point to both the traversal and the field declaration.

I enumerated the Boolean inputs independently of the compiler. The missing-field version disagrees with the contract only on `(true, false)`; the three-field version disagrees only on `(true, true, false)`. Those are regression cases, not Tersus test results.

When the policy really is “all current and future flags,” a contract can instead say `affirm return === splice(allFlags(meta::recordPlace(g)));`. The library recipe in §4 inserts a finite conjunction, with `true` for zero fields. In a contract, the inserted expression must also pass the usual proof-expression restrictions. No implicit splice or new lambda syntax is needed. Keep the explicit contract above when policy and representation should evolve independently. Generating the implementation and its entire oracle from the same buggy traversal can hide an omission.

### A library derive with a proof obligation

```tersus
struct Key { id: Int, cache: Int };
// A manual Eq compares only id.
impl Hash for Key by keys::hashFields();
```

The source declares the impl. The generator fills its required slots, including `ghost fn hashEq`; it cannot change `Hash`, change `Eq`, strengthen the caller's preconditions or invent a second impl. A recipe mixing both fields cannot justify equal hashes **from equality on `id` alone**. Two keys `(7, 0)` and `(7, 1)` expose the missing premise. Require a different recipe selecting `id`, with a proof using the actual `Eq` contract. Do not infer the selected fields by inspecting the private body of `eq`.

This is a demanding second demonstration, not the first implementation. Even a correct derivation may need a lemma connecting the generated method to its expression; the solver cannot just inspect arbitrary callees. A constant hash meets the consistency law too. Proving that law says nothing about distribution quality.

## 2. Which `if` do I want?

| Question | Write | What gets checked |
|---|---|---|
| Does this import or declaration exist in this build? | `cfg if accelerated { … } else { … };` | Before import discovery. Check the guard and lexical structure of skipped regions, without resolving their imports. |
| Which body code do I need for a known value or type? | `const if WIDTH = 8 { … } else { … };` | Both arms parse and ordinary names resolve. For a known guard only the selected arm is elaborated. |
| Which path should the running program take? | `if x = 8 { … } else { … };` | Type-check both arms and use ordinary proof path conditions, even if optimization removes one. |

All three use the existing block shape. Write the guard once, use `else` for the complement, and put one `;` after the whole statement. The prefix applies to the whole chain, including `else if`. Omitting the final `else` means do nothing when no guard matches. Only ordinary and `const` conditionals also have a value form: `width = const if compact { 4 } else { 8 };`. A value needs a final `else`. `cfg` never appears inside a function or supplies an expression.

The same `const` prefix works on `for` and `affirm`. `const for` repeats the body once per element in a known finite sequence. `const affirm` requires a closed Boolean that evaluates to true; `affirm` asks the validator to establish a proposition. A failed evaluation is different from a false value or an unproved proposition.

`const` asks for a compile-time result. `ghost` asks for proof-only reasoning. They are independent. A ghost fact, unproved precondition, solver timeout or failure to find an impl must never select executable code. `if provable(P)` would make compilation depend on the validator's search order and budget. A proof may justify a selected optimization; it must not be the mechanism that chooses the optimization.

### Diagnostics should name the decision, not a compiler phase

| What went wrong | Proposed diagnostic |
|---|---|
| `cfg if accelarated` | Unknown feature `accelarated` in package `app`. Did you mean `accelerated`? Show the marker declaration. |
| A runtime argument in `const if` | `width` comes from parameter `width: Int`. Use `if` for a runtime choice. |
| A generic size before symbolic selection is supported | `n` is a size parameter, not a known value here. Both arms must work for all `n`; use ordinary `if` for now. |
| An inaccessible field | Cannot enumerate all of `vendor::Order`. Use its public adapter or request an explicitly partial view. Do not print private field names. |
| Wrong recipe result | `members` needs a function body. `flow::compile` produces a module. Declare the module in `package.tersus`. |
| `recordPlace(load())` | This call has no stable place. Bind the result once with `let row = load();` and pass `row`. |

Do not apply a suggested fix automatically. Changing `const if` to `if` changes which code gets checked and can introduce runtime work.

### Configuration is finite data, not an early call into the program

- Accept a restricted, typed subset of the ordinary expression syntax: Bool, finite enumerated choices, equality, `!`, `&&`, `||`, parentheses, declared features and compiler-provided target facts. Reuse scalar operations; introduce no arithmetic interpreter for flags. A target fact describes the selected backend, never the machine running the compiler. Do not advertise unsupported targets.
- In `cfg if` and marker constraints, bare names refer only to declared features of the current package. Target facts are qualified, e.g. `target::arch`. No program name is visible. Write `require !simd || accelerated;` in the marker. A proposed `tersus --feature app::accelerated=true check app/main.tersus` chooses one assignment. Bind a dependency's features explicitly by package identity, once per graph. Reject conflicting assignments, unknown names even in nested inactive guards of a scanned file, invalid values, unsatisfied constraints and empty families. No feature union, environment reads, directory probes, `canImport`, timestamps or automatically enabled packages.
- `cfg if` wraps a group of imports in the import prefix **or** whole declarations in the declaration section. Do not mix sections, split expressions, change individual fields, or attach it to proof clauses. Lex inactive regions using the real lexer, tracking balanced delimiters, strings, comments and nested guards. Do not require missing constructors to parse there. An inactive imported module is not visited just to lint its guards. A guarded group in the current file does not hide an unclosed string.
- Project a single position-preserving token view per file/configuration. Feed it to import-prefix discovery, metadata/name probes, declaration seeding, full parsing, re-exports, implicit library selection, `std` dependency discovery and standalone/stdin paths. The formatter preserves both branches. Never use a regex or parse-everything-then-delete. Current parsing uses imported declarations to recognize syntax; discarding items after resolution is too late.
- Use `cfg if` for dependency selection. `const if` requires both arms to parse and ordinary nondependent names to resolve in the selected graph. It can discard a type-specific field operation before member lookup, not hide an absent import. Do not put a second feature interpreter in the resolver. Prefer one unconditional public signature with private alternatives. A conditional public API is allowed but recorded as such. All ordinary duplicate, orphan, ambiguity and coherence checks apply to the selected graph, including dependencies.

### Two kinds of generic program

Keep the promise of `fn f<T: Trait>`: the definition must work from the bounds alone. Never silently switch it to “wait for the first call and see.” A record like `Pair<T>` has two known fields even if `T` is unknown. Expand once and check the resulting generic body using `T`'s bounds. An unknown `T` is not a record just because the current callers supply records.

For a symbolic size guard, design for **both arms checked under refinements**:

```tersus
fn firstOr<n>(xs: &Array<Int, n>, fallback: Int) -> Int {
    const if n = 0 { return fallback; }
    else { return get(xs, 0); };
};
```

Retain the ordinary branch in proof MIR, with `n = 0` and its negation as the respective path conditions. The second arm needs `size(xs) = n` and `n >= 0`. Both arms must resolve and type-check, agree on the function's interface and satisfy normal move/loan joins. After substitution, specialize the same checked test, reject residual static choices before emission and check that selection agrees with the validated program. The proof engine need not solve the guard to choose code. Until this end-to-end rule exists, reject a non-ground `const if` and suggest ordinary `if`. Do not silently emit a runtime branch.

True shape-dependent generators belong at **explicit expansion sites**, initially a concrete impl or function body. They can generate heterogeneous code without making all generic functions templates. Later, if needed, allow a named recipe over an unknown shape with a structural requirement such as “every field implements `Format`.” That is a positive obligation over a known field set, not a global search for the absence of a trait. No general overlapping specialization or speculative `compiles(expr)`.

## 3. Build on today's const evaluator, not a second language

The baseline matters. The [associated-constants design](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/ASSOC_TYPES_CONSTS.md#6-const-associated-constants--validated-f0-const-fn-evaluator) describes the intended guarantee. The code has a narrower one.

| Observed on the pinned revision | Consequence |
|---|---|
| [`evalConstExpr` and `ConstVal`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/consteval.tersus#L37-L88) already interpret typed expressions with frames, checked numeric operations, loops, pattern decisions and function calls. Constants set limits of 100,000 steps, 128 call depth and 8,192 words. | Extend this evaluator. Keep `const fn` usable at runtime for ordinary inputs. Bound expansion nodes, nesting, total work and instantiated bodies separately; a small value can request a huge expansion. |
| [`checkConstDefItem` and `emitConstInitFn`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/check.tersus#L1056-L1171) retain the original typed expression in a hidden initializer. [`emitConstValProof`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/consteval.tersus#L1404-L1411) produces a result witness only for scalar cases. | An initializer for a tuple, record, array or string is not by itself a proof of the folded aggregate's exact contents. Do not use such a value transitively to decide a branch until its relevant data is checked. |
| [`ceEvalConstFnCall`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/consteval.tersus#L1023-L1059) needs a registered body. [`exports`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/exports.tersus#L892-L913) can fold constraint RHSs before export. | Importing a value or folded bound does not give importers an executable `const fn` with its private dependencies. A function accepted as a template is not necessarily available to the evaluator. |
| [Expression sizes](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/expr.tersus#L6396-L6444) and [proof sizes](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/proofs.tersus#L1832-L1865) have separate folders. [Non-strict associated constraints](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/traits.tersus#L2835-L2845) can return without recording an unsupported RHS. | Route ground uses through a common checked query. Keep unresolved, unsupported, invalid and proved-false distinct. Do not grow another type arithmetic language. |
| [`arraySizeInfo`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/mir/encode/composites.tersus#L211-L227) recognizes literal and parameter sizes. [`fromList`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/mir/encode/composites.tersus#L1174-L1200) finishes successfully without a length check for other shapes. | **Fix this before widening size syntax.** Distinguish genuinely unsized from unrecognized fixed sizes. Normalize, encode a checked term, or reject. The source still has this fallthrough; the prior mismatched-length reproducer was not rerun on this revision. |

### One `const fn`, three uses

```tersus
const fn twice(n: Int) -> Int
    [{ affirm n >= 0; affirm n <= 1024; }]
    [{ affirm return = n * 2; }]
{ return n * 2; };

const WIDTH: Int = twice(4);             // ordinary const today
struct Row { data: Array<Byte, twice(4)> };  // proposed ground size expression
// Inside a function:
const if twice(4) = 8 { return true; } else { return false; };
```

All three uses should check the same call, get the same `8`, and retain the same evidence that `4` meets the precondition. Replacing `4` with `1025` must fail in every context, even though `2050` is representable. In an ordinary runtime call the function still takes a runtime argument; validation still checks the precondition. For a static requirement with no alternative, use `const affirm twice(4) = 8;` rather than an `else` full of deliberately invalid code. Reserve ordinary `affirm` for proof goals that need not compute to a closed Boolean.

### The contract of a compile-time query

A query takes a resolved expression, expected type, canonical substitutions, lexical equalities, target/configuration, access context and purpose. It returns one of:

```text
Known(value, dependencies, obligations)   // provisional until the proof gate
Residual(typed term, definedness)         // only in explicitly supported symbolic contexts
Error(span, cause, evaluation stack)      // includes unsupported, cycle and budget exhaustion
```

1. Type-check the original expression, including the actual callee and all transitive effects. Only deterministic terminating const operations may execute. No I/O, FFI, ambient state, raw memory, solver inspection, ghost-to-runtime flow or execution of arbitrary host code. Check eligibility even for paths not exercised by this particular call. Use intrinsic identities, not user-spellable function names.
2. Evaluate the ground part with `consteval`. Evaluation may guide elaboration **provisionally**. Record each semantic use: folded value, branch, size, constraint, loop bound or generated literal. For `const if validWidth(0)`, a function returning `true` with precondition `x > 0` must still cause a refusal. A false result needs evidence too.
3. Keep independent, unconditional proof roots for the original typed computations, not copies of the answers. Validate call preconditions, definedness and exact result. A guard must not be proved under the selected arm's assumptions or rely on an impl it enabled. A checked result may depend on earlier checked queries; reject evidence cycles, including cycles through interfaces. A missing root, pruning, stale cache entry or inconclusive proof is a failure, not success.
4. Begin with Bool and Int plus previously checked scalar inputs. Extend to products by exact field identity, enums by tag then payload, arrays and strings by length and elements/bytes, retaining compressed repetition. Reject unsupported components. `Eq` may intentionally ignore data. Use validator identity where defined, not user `=` as a general certificate. If callee contracts are too weak, require a stronger contract or a separately checked evaluation trace; never trust an interpreter result on that account.
5. For sizes check nonnegativity, target layout limits and all intermediate operations. `(n + 1) - 1` is not equivalent to `n` at `Int::MAX` unless addition is defined. Preserve that obligation independently of normalization. Share this path with the proposed general const-size work. Do not require symbolic `const fn` evaluation to ship reflection.
6. For imported calls later, export a versioned, closed evaluation unit keyed by definition identity, including referenced private helpers, constants, types, bounds, contracts and substitutions. Private names never enter caller lookup. Validate the producer and the actual call. Reject missing dependencies and unsupported generic cases instead of using a host fallback.

Configuration facts come from the recorded build input. Reflection facts come from the resolved declaration table. Neither is an ordinary arithmetic theorem. Check every observed field list, order, type substitution and access right against the frozen declarations. Never construct both the claim and its only evidence from the generator's answer.

## 4. Semantic reflection and reusable generation

### Start smaller than a public compiler AST

The existing [`resolveDeriveShape`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/derive.tersus#L203-L260) already substitutes generic field types and normalizes projections. The same file constructs [runtime field expressions and proof terms](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/derive.tersus#L451-L472). Generalize the **resolved shape**, not the raw arena indices, generated strings or privileged access of the built-in derive.

- A type handle denotes a canonical declaration plus its full substitutions. A field handle belongs to one owner and optionally one variant; it records declaration identity, type, declaration order and accessibility. Use a typed compiler-owned table scoped to one expansion. Handles are nonforgeable, not integer IDs, cannot be persisted as runtime values and cannot be recovered from display names. Use the same evaluator frames with a separate static value kind; ordinary literal emission rejects static handles and code.
- Begin with complete, locally visible records. Later distinguish `fields` (complete or error) and `publicFields` (explicit partial view). Never silently skip private, ghost, permission or opaque fields in an exhaustive derive. Initially reject shapes needing unsupported capabilities. Do not expose ABI padding, addresses, hidden witnesses, compiler-generated captures or private layouts through aliases. Ordinary library code gets no more authority than the explicit derive site grants it; check the resulting references again there.
- `const for` expands once per element in declaration order with fresh lexical bindings. Outer variables retain their identity; no dynamic dispatch or implicit clone. Runtime `return` returns from the enclosing function. Initially reject `break`/`continue` targeting a static loop; nested runtime loops have ordinary rules. Empty expansions cannot initialize a local or discharge a linear obligation. An enum expansion must construct an exhaustive ordinary `match` before projecting payload fields. A field descriptor alone is never evidence of a live variant.
- Use one-level reflection by default. A recursive `Tree` exposes its immediate fields, not an infinite traversal of `Box<Tree>`. Normal calls through field traits handle recursion and must satisfy termination checks. Avoid inspecting implementation bodies or enumerating every visible impl. Use existing traits, associated types, GATs, sizes and variadic packs when they already express the abstraction.

### How a library author writes a generator

Most code should stop at `const if` and `const for`. For reuse, let a `meta fn` be a **compile-time-only** function running on the same evaluator, with typed handles and quotation available. The separate spelling prevents a reflection capability from accidentally appearing in a runtime signature. This is a proposed second layer, not required for the first field iteration.

```tersus
// The library gets the record shape and a scoped reference to the caller's place.
meta fn allFlags<T>(record: RecordPlace<T>) -> Expr<Bool> {
    body = quote { true };
    for field in record.fields() {
        flag = record.readAs(field, Bool);
        body = quote { splice(body) && splice(flag) };
    };
    return body;
};

// In ready, under the same independently authored postcondition:
return splice(allFlags(meta::recordPlace(g)));
```

Read `quote { … }` as “build code” and `splice(expr)` as “insert code here.” Inside a quote the argument to `splice` runs one stage earlier. In a runtime function the argument is a compile-time recipe. The parentheses delimit the whole argument; no punctuation for interpolation, no implicit capture and no guessing how far an unparenthesized splice extends. Start with expressions and one staging level. A recipe that supplies an entire declaration body uses `by`, not a block containing a splice.

`meta::recordPlace(g)` packages the authorized shape with a stable, shared place. It never evaluates `g` at compile time. The library helper `readAs(field, Bool)` checks the owner, access and canonical type identity, then returns an `Expr<Bool>` for that projection or reports an error at the field. It never coerces the value. This is the code-building counterpart of `field.get(g)`. `for` runs in the generator; `&&` runs in the generated code. Internally the result is closer to `Expr<scope, Bool>`: each free variable is a binder with provenance and a usage mode. The surface notation infers the scope. A fragment cannot escape its enclosing scope, be cached with stale binders, or reference a field of a different owner. Do not accept strings as code.

Use definition-site binding for helper names, explicit splices for caller bindings and fresh identities for generated locals, including proof locals. A `place` must already be stable. Require the caller to bind an effectful argument once; never duplicate it or insert `clone`. A reusable fragment takes resources as parameters. Recheck the **composed** body: two individually valid fragments moving the same owner together fail. The same applies to simultaneous exclusive loans, `from` provenance, `writes`, allocator identity, lifetime, `Drop`, permission and ghost-erasure rules.

### `by` supplies the missing implementation

```tersus
impl Hash for Key by keys::hashFields(Key.id);

fn count(x: Byte) -> Int
    [{}] [{ affirm return = countSpec(x); }]
    by bits::lookupTable();

impl Codec<Cart> for LegacyCart by json::record() {
    fn decode(self: &Self, input: &Json) -> Result<Cart, DecodeError> {
        return readLegacyCart(input);
    };
};
```

The `Hash` example is an alternative to the intentionally failing one above. `Key.id` is a checked selector, not a string. In `count`, the signature, effects, contracts and termination clause precede `by` exactly where they precede a handwritten body. The recipe checks against them. It cannot change them.

On an impl, register handwritten members first. Ask the recipe for the remaining required slots, including required ghost methods. Keep trait defaults unless the source explicitly requests a replacement. Reject an unsolicited output, a collision or a missing required method. When everything is generated, end the call with `;` rather than an empty block. A function has either a body or `by`, never both. Existing empty impls such as `impl Eq for Point { };` retain their current meaning; `by` requests a named recipe, not an alternative spelling of that built-in behavior.

Freeze headers and ordinary imports first. Recipes see the same input declarations, not sibling output. Merge all proposed bodies deterministically and reject collisions. No new imports, unadvertised names, privileged attributes, implicit bounds, global registration, manufactured `assume`/`axiom`/`extern` or access to a validator verdict. Reject any transitive assumption beyond the set explicitly authorized by the caller, empty by default for generated proof steps. Check the resolved dependency graph, including ghost helpers, trait dispatch and imported bodies; an unknown assumption set is not an empty one. A recipe calling a lemma proved with `assume false` must fail, even though the expansion contains no `assume`. Report authorized assumptions with their origins. Later, allow declared output slots for named types or methods; a record constructor from a checked schema is a better first type generator than arbitrary module mutation.

### Keep special syntax small

- `by` takes a recipe call. The declaration to its left supplies the expected output and the declared slots. No implicit search for generators. Longer configurations use an ordinary named `meta fn` returning the recipe, not an ever larger attribute. Attributes remain metadata: [today's forms](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#declaration-attributes) take a bare name, a string or an identifier, not arbitrary expressions.
- In a static call, the formal argument type determines whether `Gates` names a type and `Gates.parsed` names a field. `Type::member` still names a static member. `value.member` still reads a value. A field selector must identify its owner, and a variant payload selector must identify its variant too. No strings, global name search or implicit “last type mentioned.” Require a qualified owner on ambiguity. Check access again at use. Handles cannot flow into runtime data.
- Keep `cfg if`, `meta fn`, `quote { … }` and `by` contextual. `meta` is already a [local variable](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/elaborate.tersus#L2588) and [`quote(name)`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/elaborate/lowerstate.tersus#L541) is already a function. Neither spelling breaks. Resolve `splice` as an imported, compiler-recognized operation, not by string matching. `const` already introduces declarations and functions; look ahead for `if`, `for` or `affirm` before falling back to the declaration grammar.
- Keep a local adapter explicit for foreign types: `impl Codec<Foreign> for LocalAdapter by json::record();`. One extra local type buys multiple independent profiles and follows ordinary coherence rules. No global registration, new impl priority or mutation of the foreign type.

**Formatting and tools.** Keep a short `by` call on the signature line. With contracts put `by` on the next indented line. For a long recipe, wrap the arguments one per line and keep related settings on one selector. Format both sides of `cfg if` without discarding inactive text; preserve the original tokens if a skipped region cannot be parsed. Go-to-definition on a generated call should show its declared signature first, then offer the recipe and expansion. Renaming a declaration updates typed selectors, never a quoted wire key.

### File inputs and new modules

A full module generator is **not** a body recipe. Reserve a named module in the package marker, alongside immutable, declared inputs such as a schema. The build driver captures those bytes; a separately available generator library runs on them using bounded const computation and typed declaration builders. It cannot inspect its consumers or discover dependencies by probing the filesystem. Resolve the declared generator dependencies before running it, reject cycles, and register its output headers before importers seed their declarations. The ordinary program still sees a closed graph. This needs a bounded growable representation for compile-time data and scoped declaration handles, not runtime file I/O in `const fn`.

```tersus
// package.tersus
input orderFlow = "spec/order.flow";
module order by flow::compile(orderFlow) to "order/order.tersus";
```

The marker is a closed scope. `orderFlow` denotes a declared input there; body recipes in package source refer to it as `inputs::orderFlow`. This namespace is only for compile-time input handles, not ambient file access. Omit `to` for a virtual module. With `to` the destination is package-relative and owned by this declaration. `tersus generate app --module order` writes formatted source; add `--check` to compare without writing. Normal builds consume the saved file instead of running its producer. They never generate it implicitly or accept both copies. In CI, regenerate and check freshness, reparse the serialized form, and compare resolved bodies, bindings, contracts and assumptions. The workflow example shows why even a perfect match between generated code and generated contracts cannot by itself prove that the original specification was interpreted correctly.

### What validation adds beyond safe syntax

Let recipes provide proof **steps** in a distinct ghost position: e.g. calls to field lemmas, `affirm`s, invariant candidates and a `shrinks` expression. The ordinary validator must derive the same original goal from the same premises. A generated assertion is a check, never an assumption. Private helper specifications may be generated but must themselves be proved. A recipe cannot replace the public specification it is judged against. A later proof assistant API can propose a list of steps for a goal; replay them under the original binders and path conditions. No calls back into proof search while deciding which executable program exists.

Support two useful levels of reuse:

1. **Validate the expansion.** A generator may be wrong; its residual program still must pass. A generator satisfying its own contracts is not a proof of all possible outputs. Ordinary arithmetic and resource obligations on generator execution still apply. For new static operations, a small structural checker verifies binding, shape, role and splice consistency; never pass opaque handles to the arithmetic solver as unconstrained integers.
2. **Prove a structural recipe once where possible.** For a finite field fold, prove the empty case and a step over a fresh field type with its trait laws and an invariant on the accumulated result. At expansion, check exact field coverage, the required field evidence, order and binding of the instantiated step. The [existing pack loop rules](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/LANGUAGE.md#variadic-functions) are a precedent. Initially use this to generate reusable lemmas, not to skip ordinary validation. Skipping it needs a separately justified substitution theorem covering ownership and effects too.

A useful long-term test is `decode(encode(x)) === x` for a fixed-layout record. Require a source-owned round-trip law, each component's round-trip proof, bounds and disjoint ranges for every write, and a proof of exact final cursor position. A bad offset must fail even if the program type-checks. Do not claim byte compatibility across configurations merely because both codecs round-trip: that needs a shared wire specification or an explicit cross-version theorem.

## 5. One expansion must reach validation and emission

```text
captured source + finite build input + declared files
  → project active imports/items → generate named modules from closed inputs
  → resolve and freeze headers
  → evaluate closed queries + record obligations → expand into ordinary source-level nodes
  → check bodies against original contracts → lower units → link and make bounded copies
  → check moves, trait obligations and proof roots on the validation path
  → erase ghosts → native monomorphization, ownership and emission
```

This is a dependency order, not a request for a second whole-program elaboration. Expand each slot before checking its body. Register generated definitions by structured identity, with an origin chain `(use site, recipe definition, field/variant, iteration, configuration)`. The emitter never reruns generators. There must be no `meta` handle, quote or unresolved compile-time branch in executable MIR.

**Check that the compiler expanded the requested program.** Suppose both arms return a nonnegative integer and the contract only says `return >= 0`. A proof of `guard === true` and a valid `else` body can both pass. Neither shows the compiler kept the `then` body. Require a small, separate expansion checker for the language primitives. Given the original syntax, selected configuration, verified decisions and frozen shapes, reconstruct the expected source arm, ordered iteration bindings and splice substitutions. Compare their scoped trees with the actual expansion before lowering, modulo fresh binder identities. Match the selected import/item set as well. A log emitted by the expander alone is not evidence. Mutation tests must swap arms **after** evaluation and drop, reorder or duplicate an iteration **after** reflection, even with a vacuous postcondition. All must fail. This check establishes fidelity of the primitive operations, not that a library author chose the right algorithm. Its implementation is part of the compiler's correctness boundary, not a theorem supplied by the current validator.

**Beware generic proof reuse.** [The copy pass runs during linking](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/compiler/pipeline.tersus#L395-L398), before validation. [`finishCopies`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/mir/copies/finish.tersus#L827-L886) can mark copies covered by a generic proof. [`isValidatedFunction`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/mir/encode/program.tersus#L475-L482) does not normally revalidate a covered copy. Expand before generic checking. For generated code, allow coverage only when the compiler has checked that the copy is a permitted substitution of the validated expansion, including resolved calls, field identities and control flow. If that correspondence cannot be established, require separate validation of the concrete body, lifted functions, trait checks and call boundaries. Never let a different body inherit coverage. The validation and native paths must agree on the selected instance and expansion identity.

**Make caching boring first.** Include the canonical configuration, target, inputs, tool versions, resolved dependencies including private const closures, shape and access context, substitutions, original contracts, proof roots and expansion identity in the relevant cache keys. Begin with conservative invalidation. Cache neither raw arena indices nor an unchecked verdict. A warm result must match a cold result after changing a feature, field order, impl, private helper or proof contract. Preserve provenance separately from semantic identity.

**Make failure explainable.** A proposed `tersus expand file.tersus --at line:column` shows the chosen guard, field iterations, expanded code and retained obligations. Extend [`tersus proof explain`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/PROOF_HELPER.md) to map failures back through that origin chain. Distinguish “could not prove” from a concrete counterexample and from a budget refusal. Show assumptions per build, including those reachable only through generated code.

## 6. Validate a family of builds, not just the default

`check` means this configuration. Proposed `check --all-configs` means every legal assignment in a **declared finite domain** for named supported targets and a fixed dependency universe. Enumerate first. Partition by exact checked inputs later. For each assignment, select dependencies, check the program and record the configuration, interfaces, assumptions, proof result and skipped/unavailable inputs. A constrained-out assignment is different from a missing dependency or an untested assignment. An exhausted budget, unknown result or unsupported target makes family coverage incomplete, never green.

Two features make the need clear. With `A`, pass an owned non-`Copy` value `x` to `consume`. With `B`, independently do the same. Assume `x` is droppable. The default, A-only and B-only all succeed. The A+B program moves `x` twice. Testing every arm once missed the failure. The family checker should report `A=true, B=true` and both source locations. If the marker forbids A+B, show that exclusion explicitly.

For scale, attach Boolean presence conditions to guarded names. Under feature model `F`, a use `U` requires `F ∧ U ⇒ (D₁ ∨ … ∨ Dₙ)` for eligible declarations; conflicting definitions require `F ∧ Dᵢ ∧ Dⱼ` to be unsatisfiable. Use this to explain bad assignments and prune work, not to certify bodies. Merge validation work only for identical obligations **and their relevant environments**. Compare against exhaustive projection on small families. No family claim for every possible future generic input, arbitrary external package or compiler version.

A separate, opt-in stable-interface check compares canonical public signatures, bounds, effects, contracts, exported impls and explicitly promised layout across configurations. Equal API is not behavioral equivalence. Report changed assumptions even when signatures match.

## 7. What to borrow and what to leave out

| Source | Useful result | Tersus decision |
|---|---|---|
| C++26 [reflection and expansion adoption](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2025/n5016.pdf), [member queries](https://eel.is/c++draft/meta.reflection.member.queries), [expansion statements](https://eel.is/c++draft/stmt.expand) | `^^T` yields `std::meta::info`; `[:…:]` splices a represented entity. `template for` instantiates distinct bodies. Access and order matter. | Typed owner-specific handles and heterogeneous expansion. Keep [general token injection](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2024/p3294r1.html) separate from the adopted reflection model. |
| Zig 0.15.2 [comptime](https://ziglang.org/documentation/0.15.2/#comptime), [inline for](https://ziglang.org/documentation/0.15.2/#inline-for), [typeInfo](https://ziglang.org/documentation/0.15.2/#typeInfo) | Ordinary control flow over static inputs, types as compile-time values, skipped analysis for known branches, explicit resource limits. | Reuse ordinary code and the evaluator. Make skipping analysis explicit. Preserve definition-site checking of ordinary bounded generics. |
| Swift [conditional compilation](https://docs.swift.org/swift-book/documentation/the-swift-programming-language/statements/#Conditional-Compilation-Block), [SE-0382](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0382-expression-macros.md), [SE-0389](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0389-attached-macros.md) | Build predicates, typed call boundaries, additive syntax macros with declared roles and names. Syntax alone lacks full semantic information. | Separate early selection from semantic generation. Fill known slots and preserve a toolable source view, without running native plugins. |
| [Rust check-cfg](https://doc.rust-lang.org/1.90.0/rustc/check-cfg.html), [Scala 3 mirrors](https://nightly.scala-lang.org/docs/reference/contextual/derivation.html) | Expected configuration names and values; compiler-provided product/sum shape for library derivation. | Make misspelled features errors. Move reusable derive policy into libraries. |
| [Environment classifiers](http://www.fos.kuis.kyoto-u.ac.jp/~igarashi/papers/pdf/classifiers-TLCA09.pdf), [BER MetaOCaml](https://okmij.org/ftp/meta-programming/ber-design.pdf), [Lean hygiene](https://pp.ipd.kit.edu/uploads/publikationen/ullrich20beyond.pdf), [contextual linear code](https://link.springer.com/chapter/10.1007/978-3-032-22720-1_2) | Open code depends on binding context. Hygiene also matters for proofs. Reusable code and resources supplied to it have distinct usage rules. | Track scopes and modes, then recheck ownership after composition. |
| [Meta-F★](https://raw.githubusercontent.com/mtzguido/mtzguido.github.io/master/pubs/metafstar.pdf), [variability-aware modules](http://www.cs.cmu.edu/~./ckaestne/pdf/oopsla12.pdf), [family analysis](https://researcher.itu.dk/ws/files/74512903/TR_2014_170.pdf) | Check proposed evidence against goals; preserve typing under configuration projection; share family analyses with a sound relation to individual runs. | Proof steps are proposals. Define family success by ordinary validation of every legal projection. |

## 8. Smallest useful sequence

1. **Close the holes before adding power.** Reproduce the associated-size `fromList` case against the working base, fix refusal for unrepresented fixed sizes, and test matching, mismatched, unsized and literal controls. Unify evidence for ground Bool/Int queries. Deliberately invert a folded guard, remove its proof root and violate a `const fn` precondition; all three must fail even if both branch bodies are otherwise valid.
2. **Ship the build boundary.** Marker/CLI schema, `cfg if` on imports and declarations, closed `const if` and `const affirm`, diagnostics, exact configuration identity and exhaustive checking for small finite families. Test absent optional dependencies, guarded re-exports, same-module parse rounds, feature conflicts, malformed inactive text and the two-move example. No need for arbitrary generators yet.
3. **Ship local semantic reflection.** Complete record shapes, field projection, `const for`, finite proof folds and expansion diagnostics. Demonstrate `ready`, a heterogeneous record using field trait bounds, an empty record, moved fields, an inaccessible field, a generic `Pair<T>` and an expansion exceeding budget. Compare against handwritten MIR and prove that reflection adds no runtime metadata.
4. **Make derivation a library feature.** Typed expression and proof fragments, declared impl slots and closed evaluation units. First reproduce a non-recursive record `Clone` with explicit field clones and the actual identity contract; then `Eq` with ghost laws and the `Hash` negative case. Do not retire the built-in paths until recursive types, variants, bounds and failure diagnostics match. Test wrong-but-well-typed outputs, access leaks and cross-module cache invalidation.
5. **Generalize only with evidence.** Symbolic guarded specialization, reusable structural proof rules, schema-derived types and family sharing. Require the same outcomes as directly checked expansions before using any summary to avoid work. Measure compiler IR, memory, validation time and generated code size against the pinned baseline; do not buy expressiveness by raising existing budgets.

The first milestone worth calling metaprogramming is a user-written field traversal whose expansion the programmer can inspect and whose wrong-but-well-typed version the validator rejects. A general macro system can wait until that works.
