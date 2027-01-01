# Tersus metaprogramming by example

Companion to the [language design](./metaprogramming.md) 

These examples test two different promises. **A library can supply code for a declaration I own. A specification can supply an entire module I name.** The first needs access to resolved types. The second must make types available before the importing code can be checked. Both end in ordinary Tersus.

The syntax and library APIs below are proposals. `json`, `flow`, `sql` and `walk` are libraries, not new compiler subsystems. Examples omit routine imports. The downloadable demo generates the example module using a small Python model; it does not implement the proposed compiler features.

## 1. Serialization without requiring every type to opt in

### Start with no annotations

```tersus
struct Line { sku: String, quantity: Int };
struct Cart { lines: List<Line>, rush: Bool };

struct CartJson { };
impl Codec<Cart> for CartJson by json::record();
```

```tersus
codec = CartJson { };
bytes = codec.toBytes(&cart);
result = codec.fromBytes(&bytes);
```

```json
{"lines":[{"sku":"A7","quantity":2}],"rush":false}
```

The codec belongs to a **local adapter type**, `CartJson`. It borrows a `Cart` to encode and constructs a new owned `Cart` to decode. It doesn't add methods to `Cart` or require `Cart` to implement a JSON-specific trait. Another module can give the same type a different wire representation without a global conflict. `by json::record()` supplies the impl body. Its input type is already in `Codec<Cart>`. No second type argument, empty impl block or annotation on `Cart` is needed. `toBytes` and `fromBytes` are library helpers for rendering and parsing; `encode` and `decode` below work with individual JSON values.

The default recipe maps records to objects, lists to arrays, and supported scalars to their documented wire forms. It derives `Line` recursively, retaining the current profile. For an enum, use an explicit variant tag and named payload rather than the compiler's discriminant. For fixed protocols, pin those labels or numeric IDs in a schema. Never use field offsets or iteration ordinals as wire IDs.

A field can also be encoded alone. `splice(json::field(CartJson, Cart.rush))` inserts the selected field codec as an expression. Both arguments are resolved at compile time. This is a **typed field selection**, not a string path. Its value encoder produces `false`; its object-member writer emits `"rush":false` into an existing object; its decoder returns a `Bool`, not a partially initialized `Cart`. The enclosing object writer owns commas and delimiters. Projecting the field from the profile preserves the same renaming and codec decisions as the full record.

### A realistic public API

The application owns `Order` and `Line`, but not the vendor's opaque `OrderId`. `Instant` represents whole UTC seconds in a documented finite range.

```tersus
struct Order {
    id: vendor::OrderId,
    created: Instant,
    updated: Instant,
    lines: List<Line>,
    rush: Bool
};

struct PublicV1 { };
impl Codec<Order> for PublicV1 by json::record(
    onType(vendor::OrderId).using(IdText),
    onType(Instant).using(EpochSeconds),
    onField(Order.updated).rename("updated_at").using(UtcText),
    onField(Line.quantity).rename("qty").decodeWith(IntOrLegacyDigits),
    onField(Order.rush).missing(false)
);
```

Read each line left to right. First pick **what** changes: every occurrence of a type or one field of its owner. Then say **how** it changes. `using` selects both directions; `encodeWith` and `decodeWith` select one. The selector appears only once, even when you rename a field and change its representation. Moving the lines cannot change the result. If two lines compete for the same setting, diagnose both, with no last-one-wins rule.

`onType` and `onField` are imported library functions. In a recipe an argument expecting a type accepts a type name; one expecting a field accepts `Owner.field`. `Order.updated` identifies a declaration, not the contents of a particular order. Renaming that declaration updates the selector through ordinary symbol refactoring, not the literal wire key. No input declaration needs annotations.

| Field | Selected behavior | Why |
|---|---|---|
| `id` | `IdText` in both directions | Full custom codec for a foreign type |
| `created` | Integer UTC seconds | Profile-wide `Instant` choice |
| `updated` | UTC text named `updated_at` | Local override of that same type |
| `lines` | Generated list and record code | Recurse with this profile, not the default profile |
| `lines[*].quantity` | Write an integer; read an integer or legacy digit string under `qty` | Override only the decoder for one member of every `Line` |
| `rush` | Use `false` if absent; always write the Boolean | Generated code plus an explicit missing-field rule |

**Accepted legacy input**

```json
{"id":"ord_17","created":1735689600,"updated_at":"2025-01-01T00:01:00Z","lines":[{"sku":"A7","qty":"2"}]}
```

**Output after decoding and re-encoding**

```json
{"id":"ord_17","created":1735689600,"updated_at":"2025-01-01T00:01:00Z","lines":[{"sku":"A7","qty":2}],"rush":false}
```

The application can also use just one of those decisions:

```tersus
updatedCodec = splice(json::field(PublicV1, Order.updated));
value = updatedCodec.encode(&order.updated);        // "2025-01-01T00:01:00Z"
readBack = updatedCodec.decode(&value);            // Result<Instant, DecodeError>
updatedCodec.writeMember(&mut out, &order.updated); // writes the updated_at member
```

An audit log might use `EpochSeconds` for both timestamps. Both representations can be used in one process. There is no ambient registration order and no need for language-level overlapping trait impls.

### What the library actually generates

The library resolves a plan once, then emits a pair of ordinary bodies. Here is the core of the encoder with errors and writer state factored into library helpers. This is explanatory pseudocode, not a request for runtime reflection.

```text
beginObject(out)
writeMember(out, "id",         IdText,           &order.id)
writeMember(out, "created",    EpochSeconds,     &order.created)
writeMember(out, "updated_at", UtcText,          &order.updated)
writeMember(out, "lines",      ListOf(LineV1),   &order.lines)
writeMember(out, "rush",       BoolJson,         &order.rush)
endObject(out)
```

The generated decoder has one typed slot and one presence bit per field. It scans keys in any order, rejects duplicates, passes the value to the selected decoder, and returns a path-qualified error such as `lines[2].qty: integer out of range`. It applies `missing` only to an absent key. `null`, a wrong type and overflow are not absence. With this strict profile an unknown key fails. A separate compatibility policy may skip one complete unknown value under the same depth and input limits. It does not promise to preserve it on re-encode.

Only after the required slots are full does the decoder construct the record. Validate invariants or call its declared fallible factory. A failure must release already decoded values exactly once; a linear field requires an explicit cleanup protocol or the recipe refuses it. Use `Result` for malformed input, not a validator precondition that asks callers to prove untrusted JSON is well formed.

At generation time the essential algorithm is small:

```text
for each field in the complete, authorized record shape:
    choose its wire name and missing-value policy
    independently resolve its encoder and decoder, with that field's type
    check the two agree on what the encoder can produce
    add exactly one member writer and one reader case to the plan
reject duplicate wire keys, unused selectors and uncovered required fields
emit checked method bodies and proof steps from the plan
```

For each direction, resolve **exact field → exact type in this profile → library scalar/container rule → structural derivation**. A paired codec supplies both directions at its priority. A one-direction rule inherits the other direction from the next applicable rule. Two competing rules at the same level are an error. `using` replaces the whole traversal for that selection. Reject a nested rule it makes unreachable. `encodeWith` and `decodeWith` may instead accept a `next` adapter for the lower-priority behavior in that direction. A field rename or missing-value rule belongs to the enclosing object; it still applies when the field value has a custom codec. Recursion through `List<Node>` or `Box<Node>` refers back to the same pending adapter keyed by type, profile and direction, not an infinitely expanding recipe. Runtime recursion still needs a decreasing input or bounded depth.

### Full and partial overrides by type

**Full:** `IdText` calls `id.asText()` on write and `vendor::parseOrderId(text)` on read. Neither reflection on private representation nor an impl for a foreign trait on a foreign type is required. The shape of a provider is ordinary Tersus:

```tersus
struct IdText { };
impl Codec<vendor::OrderId> for IdText {
    fn encode(self: &Self, id: &vendor::OrderId) -> Json {
        return json::text(id.asText());
    };
    fn decode(self: &Self, input: &Json) -> Result<vendor::OrderId, DecodeError> {
        return vendorIdFromJson(input);
    };
};
```

`vendorIdFromJson` checks the JSON kind, invokes the public parser and maps its errors. This minimal adapter uses an intermediate JSON value for clarity. The same profile can be compiled against a streaming writer/reader. A real pair promising round-trip behavior also supplies the proof described below.

**Partial, for every instance of a type:** add a type rule without moving its field rules:

```tersus
struct ImportV1 { };
impl Codec<Order> for ImportV1 by json::record(
    onType(vendor::OrderId).using(IdText),
    onType(Instant).using(EpochSeconds),
    onType(Line).decodeWith(ReadOldLine),
    onField(Line.quantity).rename("qty").decodeWith(IntOrLegacyDigits)
);
```

Here `ImportV1` is another local adapter. The generated encoder still writes a `Line` object. `ReadOldLine` can accept the old array `["A7",2]` itself. For an object, it calls the supplied `next.decode(input)`, which skips only `ReadOldLine` for this call. It retains the `qty` field policy. Calling the original profile on that same input would recurse. `encodeWith` works symmetrically.

If the **whole record** needs a handwritten decoder, put the exception where a reader would look for it:

```tersus
struct LegacyCart { };
impl Codec<Cart> for LegacyCart by json::record() {
    fn decode(self: &Self, input: &Json) -> Result<Cart, DecodeError> {
        return readLegacyCart(input);
    };
};
```

The explicit method owns `decode`. The recipe supplies the missing encoder, not a second decoder. Both are checked against `Codec<Cart>`. An exact round-trip claim, if requested, must hold for this particular pair.

**Format independence:** keep `Codec<T>` as a concrete JSON example, not the only abstraction. A shared record traversal can target a format's record/sequence/scalar interface, while JSON key handling, binary field numbers and byte order remain format policies. A JSON-specific `IdText` is not automatically a binary codec. Do not claim that a default JSON layout is a stable binary schema.

### When source is unavailable

| What the consumer has | What works |
|---|---|
| Uneditable source with accessible fields and constructor | Derive a local adapter from the authorized shape. Put all overrides beside the adapter. |
| Checked interface exposing the full public record shape and construction permissions | Same derivation, if that metadata is actually exported and bound to the selected library generation. No implementation source needed. |
| Opaque type with getters and a public factory | Use a local wire record plus `toWire(&T)` and `tryFromWire(Wire)`. The library derives the wire record. The adapter proves the conversion law using exported contracts. |
| Only a getter or display function | Encoding only, if the public operation is suitable. No generated decoder without a construction API. |
| Native layout or symbols only | No structural inference. Require a provider-supplied codec or an explicit foreign boundary with its assumptions. |

For example, suppose a vendor `Money` has private storage and a currency invariant, but exposes `minorUnits()`, `currencyCode()` and `tryNew`. You only need this much local policy:

```tersus
struct MoneyWire { minor: Int, currency: Int };
fn toWire(m: &vendor::Money) -> MoneyWire {
    return MoneyWire { minor: m.minorUnits(), currency: m.currencyCode() };
};
fn tryFromWire(w: MoneyWire) -> Result<vendor::Money, vendor::MoneyError> {
    return vendor::Money::tryNew(w.minor, w.currency);
};

struct MoneyJson { };
impl Codec<vendor::Money> for MoneyJson
    by json::via(MoneyWire, toWire, tryFromWire);
```

The adapter maps the vendor's error into the decode error at the current path. It cannot bypass `tryNew` by assigning fields or reconstructing storage. To prove an exact round trip, the vendor must establish that `tryNew(m.minorUnits(), m.currencyCode())` succeeds and returns a value identical to `m`. Without that promise, a weaker projection law may still be provable.

The checked native interface proposal matters here. Source-free reflection needs a deliberate public shape export, not just bytes sufficient to link. This is a design requirement, not a claim that the pinned compiler supports every case. If a provider can express a stable public view but cannot expose exact identity, prove a round trip of that view only. For a handle whose identity cannot be reconstructed, claiming an exact round trip would be wrong.

### What should be proved?

Separate three capabilities. An encoder or decoder can exist alone. A paired codec can additionally claim a checked law. The user chooses the strongest law the format supports:

| Law | Required evidence |
|---|---|
| Exact round trip | `decode(encode(x)) = Ok(y)` with `y === x` on the documented representable domain, given adequate output/input budgets. Prove success and consumption of the entire encoding. Avoid the vacuous guarantee “if decoding succeeds.” |
| Round trip by view | `view(y) === view(x)` for opaque types or intentionally omitted caches, with the same success requirement. Never use a possibly coarse `Eq` as a substitute for identity. Truncating milliseconds to seconds requires a weaker law or a narrower domain. |
| Canonical wire form | For accepted input `b`, `encode(decode(b))` equals the specified canonical form, not necessarily `b`. The example deliberately changes both `"2"` and the missing field. A byte-level claim also needs precise escaping, numeric rendering and ordering rules. |

Check the laws after composing overrides. A decoder accepting only digit strings paired with the default integer encoder fails even if both methods type-check. If the library lacks the relevant lemma, refuse the *proved* capability and explain which field needs evidence. Never silently downgrade a request for it. Bounds, progress, ownership, effects and declared contracts still apply to ordinary codecs. Error paths, depth limits, key collisions and version compatibility are separate obligations.

## 2. Generate a full Tersus module from a file

An impl-filling derive cannot introduce a previously unknown `OrderState`. Give a file generator a **declared module name** instead. Here is a tiny state-machine language. The same mechanism would support a protocol definition, database schema, API description or grammar.

**`spec/order.flow`**

```text
machine Order
states Draft Submitted Cancelled
events Submit Cancel
default stay
Draft Submit -> Submitted
Draft Cancel -> Cancelled
Submitted Cancel -> Cancelled
```

A missing transition means stay in the same state because the input explicitly says so. Without a default, an incomplete table is an error. Reject duplicate pairs, unknown names, invalid identifiers, overlapping outputs and excessive expansion before generating methods.

### In the build

```tersus
// Proposed package.tersus entries
input orderFlow = "spec/order.flow";
module order by flow::compile(orderFlow);
```

```tersus
// Application code, whether the module is virtual or on disk
import app::order { OrderState, OrderEvent, advance };

s = advance(OrderState::Draft, OrderEvent::Submit);
affirm s is OrderState::Submitted;
return 0;
```

The build driver captures the declared file. The generator receives immutable bytes with source locations. It has no `open`, directory listing, network, shell, clock or arbitrary write access. Spec includes must resolve through declared inputs. The generator is a separately available compile-time library, not part of the application graph it is about to generate.

```tersus
// Proposed library author API. ModulePlan contains scoped declarations, not text.
meta fn compile(input: Input) -> ModulePlan {
    machine = parseFlow(input.bytes());
    table = completeAndCheck(machine);
    m = meta::module();
    states = m.addEnum("OrderState", table.states);
    events = m.addEnum("OrderEvent", table.events);
    m.addFunction("advance", signature(states, events, states),
                  transitionContract(table), transitionMatch(table));
    return m.finish();
};
```

Here `parseFlow` and `completeAndCheck` use the ordinary const evaluator over finite data. The builder methods take validated names and return handles. `transitionContract` constructs implications; `transitionMatch` constructs exhaustive matches. The two methods cannot introduce undeclared imports or refer to inaccessible compiler-internal IDs. This requires a bounded, growable compile-time data representation for parsers and builders, beyond today's scalar const witnesses.

### Complete example output: `order/order.tersus`

```tersus
enum OrderState { Draft, Submitted, Cancelled };
enum OrderEvent { Submit, Cancel };

fn advance(s: OrderState, e: OrderEvent) -> OrderState
    [{}]
    [{
        affirm (s is OrderState::Draft && e is OrderEvent::Submit) => return is OrderState::Submitted;
        affirm (s is OrderState::Draft && e is OrderEvent::Cancel) => return is OrderState::Cancelled;
        affirm (s is OrderState::Submitted && e is OrderEvent::Submit) => return is OrderState::Submitted;
        affirm (s is OrderState::Submitted && e is OrderEvent::Cancel) => return is OrderState::Cancelled;
        affirm (s is OrderState::Cancelled && e is OrderEvent::Submit) => return is OrderState::Cancelled;
        affirm (s is OrderState::Cancelled && e is OrderEvent::Cancel) => return is OrderState::Cancelled;
    }]
{
    return match s {
        OrderState::Draft => match e {
            OrderEvent::Submit => OrderState::Submitted,
            OrderEvent::Cancel => OrderState::Cancelled,
        },
        OrderState::Submitted => match e {
            OrderEvent::Submit => OrderState::Submitted,
            OrderEvent::Cancel => OrderState::Cancelled,
        },
        OrderState::Cancelled => match e {
            OrderEvent::Submit => OrderState::Cancelled,
            OrderEvent::Cancel => OrderState::Cancelled,
        },
    };
};
```

The library generates a full declaration unit. A caller needs neither the generator nor runtime reflection to use the saved module. A separate application law can say that cancellation is terminal, regardless of what a future revision of the spec says:

```tersus
fn afterCancel(e: OrderEvent) -> OrderState
    [{}] [{ affirm return is OrderState::Cancelled; }]
{
    return advance(OrderState::Cancelled, e);
};
```

The author may need an explicit event case split to help the validator use the two conditional postconditions. This law belongs outside the generator. If a new row reopens a cancelled order, the generated code may faithfully implement the new spec and still violate the application requirement.

### Two ways to deliver the same module

| | During compilation | Saved source |
|---|---|---|
| Proposed command | `tersus check app/main.tersus` | `tersus generate app --module order` |
| Producer | In-memory declaration unit | Deterministic pretty-printer over the same unit |
| Consumer | Normal resolver, body checker and validator | Parse the saved source and run the same checks |
| Best for | One-step local builds, no stale generated files | Reviewing diffs, shipping source, debugging or using a build without the generator |

For checked-in output, keep the same recipe and name its destination once, relative to the package root:

```tersus
input orderFlow = "spec/order.flow";
module order by flow::compile(orderFlow) to "order/order.tersus";
```

`to` means the saved file is the module. Omit it for an in-memory module. The CLI never has to repeat the output path. A normal consumer uses the saved file alone. A generation job runs `tersus generate app --module order --check` to compare with a clean regeneration. Do not load both definitions. `check` and `build` never rewrite user files. Only the explicit driver command may atomically replace its nominated generated output, with ownership and stale-edit checks. Keep handwritten extensions separate.

**Ordering:** project configuration first, reserve the output module and allowed imports, then run a closed generator before ordinary importer declaration seeding. Register all generated headers together, check collisions and cycles, then resolve and validate bodies. An input generator cannot inspect a declaration that depends on its output. Reflection-based body derives still happen later. This is the one new phase the original body-only design lacked.

**Parity:** pin the input bytes, include graph, generator and helper versions, configuration, target and schema policy. Reparse printed output and compare canonical declarations, resolved references, contracts, assumptions and bodies with the virtual module, ignoring positions and fresh binder names. Reject code that depends on a privileged name the saved source cannot spell. Map diagnostics back to both the input row and generator location. An error never publishes a partial module.

**Two ways to be wrong:** change one generated match arm and the corresponding postcondition should fail. Change the parser so both the arm and the postcondition are wrong, and they may agree. To claim conformance to the file, independently check the parsed transition map against the source rows and defaults, or verify the parser against a separate grammar and semantics. Ordinary validation alone proves the code against its contracts, not arbitrary DSL semantics.

**What I exercised:** the standalone workflow model regenerated the file byte-for-byte. Four Python tests passed: the six emitted clauses and six match arms against a handwritten table, a wrong arm, the same mistake in both outputs, and six invalid inputs. These are text and model checks, not a Tersus compiler run or proof.

## 3. Typed SQL with a checked schema snapshot

```tersus
// package.tersus
input catalog = "db/catalog.sql";
```

```tersus
struct Summary { id: Int, nickname: Option<String> };

fn members(team: Int, db: &Db) -> Result<List<Summary>, DbError>
    by sql::query(inputs::catalog, "SELECT id, nickname FROM users WHERE team_id = ?");
```

`inputs::catalog` denotes the declared schema snapshot, not a live connection. Read the function signature first. Even without opening the SQL, the reader knows the parameter types, possible failure and result type. No dummy function body suggests that an empty implementation might run. The generator parses the literal in a specified dialect, resolves names and parameter types, checks the selected columns against the record and produces a prepared statement, an integer binder and a row decoder. It can reuse the same field-selection and sidecar adapter machinery as the codec. Query text stays fixed; `team` is a runtime parameter.

- Change `nickname` to `String` while the column is nullable: reject at the field. A left join may make even a non-null column nullable.
- Rename `team_id` in the snapshot: point to the exact token in the query. An unsupported query form is a diagnostic, not a guess.
- Prove the decoder reads valid positions after checking row metadata and handles nulls and errors. A schema snapshot does not prove that the deployed database matches. Bind to a migration version or check the actual schema at connection time and return a mismatch error.

The query generates a body under a known signature. It needs a body recipe, not a whole module or a new SQL grammar in the compiler.

## 4. Exhaustive visitors for Tersus itself

In [`AstExpression`](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/data/ast/ast.tersus#L55-L73), `Range.start`, `Range.end`, `TupleIndex.target` and `TupleIndex.index` are all `Int`. Only three of those four are expression edges. Today [the arena remapper](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/data/arena/arena.tersus#L474-L487) and [the reader's reference walk](https://github.com/weirdev/tersus/blob/4bda78a753/tersus/lib/data/reader/reader.tersus#L2355-L2365) both encode that distinction by hand. Reflection knows their types; **it cannot infer what those integers mean**.

```tersus
// Excerpt of the role map supplied to an exhaustive visitor recipe.
walk::roles(AstExpression)
    .child(AstExpression.Range.start)
    .child(AstExpression.Range.end)
    .child(AstExpression.TupleIndex.target)
    .scalar(AstExpression.TupleIndex.index)
    .child(AstExpression.F.f)
    .children(AstExpression.F.xs)
```

Use the complete map to generate `visitChildren`, `remapIds` and structural consistency checks. For `TupleIndex { target: 4, index: 1 }`, a remapping `4 → 40, 1 → 10` must produce `{ target: 40, index: 1 }`, not `{ target: 40, index: 10 }`.

A new enum variant or field without a role should fail generation in every affected walker. For each declared child, check the old index and node category before access, then prove the new index names the expected category in the new arena. Require that scalar fields are unchanged. A visitor must not acquire a catch-all arm that silently ignores future variants. Handwritten logic still decides whether a pass may reorder operations or cross a binding scope.

This would be an early self-hosting test. The serializer needs a policy for fields it can see, the workflow needs new declarations, SQL needs a controlled external input, and the compiler visitor needs semantic annotations that types alone cannot provide.

## What these examples change in the language design

1. **Support local adapters and typed selectors first.** They cover foreign types, multiple representations and per-field overrides without global specialization or private access.
2. **Give a recipe a typed output slot.** In addition to complete impls, support a function body, individual missing methods and proof steps. Resolve the slots before generation; prevent conflicting overrides. Keep format policy in libraries.
3. **Allow declared immutable inputs and named module outputs.** Make input capture and output writes driver operations. The const evaluator stays deterministic. Reuse the same checked module representation for virtual and printed results.
4. **Require independent evidence for the strongest claims.** A structurally complete codec may violate the wire protocol. A correct state machine may implement the wrong file. A typed query may target a stale schema. A complete walker may misclassify a child. Each needs an independently specified law or reference, not just a second pass over the same generator's answer.
