# Tersus Phase 12: Proof-Gated Lifetime Rebinding (Plan)

> **Status:** Planned (stacked after Phase 10 `MT-076` Named Lifetimes and Phase 11 `assoc-phase11` Lending GATs).
> **Core Principle:** Just as `x as Enum::Variant` emits a proof obligation (`ExecutionStep::RequireVariant`) that the Tersus validator must prove before permitting the narrowed view, **lifetime rebinding** lets a program assert a lifetime outlives relation (`'a: 'b`) or liveness/provenance relation (`live('a)` / `rebind<'b>(expr)`) that the syntactic borrow checker cannot see on its own — **only when the validator proves the relation holds on every reachable execution path**. Zero runtime cost; zero unsoundness escape hatch.

---

## 1. Motivation & Problem Statement

After Phases 10 and 11, Tersus enforces lifetimes through two syntactic/dataflow layers:
1. **Elaborator (`lib/elaborate/`)**: checks nominal lifetime outlives bounds (`'a: 'b`, `T: 'a`, `where Self: 'a`) using only declared `where` clauses, RFC 2093 implied parameter/field outlives, and `'static`.
2. **MIR Move/Loan Checker (`lib/mir/moves/`)**: performs flow-sensitive borrow/loan/escape checking over lexical places and `from` provenance, erasing nominal lifetimes afterward (`MirMono` / `ValidationMono`).

Because neither layer consults path-sensitive arithmetic/value facts proved by the validator (`lib/validation/`), valid programs are rejected when lifetime validity depends on **runtime/branch-level invariants**:
- **Branch-selected borrows:** Returning `if flag { r1 } else { r2 }` as `&'b T` when `flag` implies `r1` actually came from a longer-lived `'b` source, or when a struct holds `Option<&'b T>` / an enum carries a longer-lived reference in one branch.
- **Data-dependent container/arena/index lifetimes:** Proving that a backing allocation or slot is still alive (and unmutated / unmoved) across a call or loop boundary where the borrow checker's conservative lexical alias set marks it expired or potentially overwritten.
- **Conditional outlives in generic/GAT code:** Proving `'a: 'b` (or `T: 'a`) inside a branch or after a ghost/contract witness establishes that lifetime token `'a` encloses `'b` (e.g. a dynamic region/arena epoch `epoch('a) <= epoch('b)` or a proven owner-still-live fact).
- **Lending GAT reborrows across calls:** Proving a reference derived from a lending GAT (`Self::Item<'a>`) remains live for a call expecting `'b` when the borrow checker only knows the local loop-iteration scope.

---

## 2. Semantic Model: What Must Be True for a Lifetime Rebind to Be Sound?

A lifetime `'a` in Tersus represents a **contiguous interval of program execution** during which every referent borrowed under `'a` is:
1. **Allocated & live** (its owning binding / region / heap block has not been dropped, moved, or deallocated).
2. **Aliasing-valid** (for `&'a T`, no mutable write/reallocation mutates the referent during `'a`; for `&'a mut T`, no other reference reads or writes the referent during `'a`).

Therefore, **rebounding** `'a` to `'b` (or declaring `'a` live across a call `C`) is sound **if and only if** the validator proves **both**:
1. **Liveness / Outlives (`'a >= 'b`):** Every execution point in `'b` (or every point during call `C` and any returned borrow tied to `'b`) strictly precedes the death/drop/move/reallocation event of every referent backing `'a`.
2. **Exclusivity / Non-Mutation (`NoConflict`):** No intervening write, move, drop, or conflicting `&mut` borrow touches any place backing `'a` during `'b` (or during `C`).

> **Critical Soundness Rule:** Rebinding **cannot** conjure `&'static mut T`, bypass `&'static` interior-mutability restrictions, alias two live `&mut` references to the same place, or bypass `NoRef` on non-lifetime associated types. Those invariants remain unconditional.

---

## 3. Surface Syntax Analysis & Chosen Design (Zero New Keywords)

In Tersus (`lib/parser/syntax/syntax.tersus:3800`), `as` is **already exclusively proof-gated narrowing** (`x as Enum::Variant` emits `ExecutionStep::RequireVariant`; numeric conversions use `toInt`/`toByte`/`toU32`, never `as`). Similarly, `[{ affirm ...; }]` is already the universal syntax for validator-checked proof obligations.

### Syntax Options Considered for Expression-Level Rebinding

| Option | Single lifetime | Multi-lifetime / nested | Trade-off |
|---|---|---|---|
| **A. `expr as Type`** (with `_` inner-type inference: `r as &'b _`) | `r as &'b Int` or `r as &'b _` | `p as PairView<'c, 'd>`<br>`s as Slice<'c, &'d Int>`<br>`v as Self::Item<'b>` | **Best general form:** zero new keywords; mirrors `x as Enum::Variant` 1-for-1; unambiguous for arbitrary multi-lifetime and nested types; `&'b _` keeps single-ref rebinds short without repeating large inner types. Disambiguates `Enum::Variant` vs `Self::Item<'b>` via `<...>` / elaborator ctor-vs-type lookup. |
| **B. `expr as 'b` shorthand + `expr as Type`** | `r as 'b` | `p as PairView<'c, 'd>` | `TokenKind::Lifetime` after `KwAs` is LL(1) unambiguous; concise for `&'a T` / `Str<'a>`, rejects multi-lifetime types with a diagnostic asking for `expr as Type`. Optional ergonomic sugar on top of Option A. |
| **C. `expr as <'a => 'c, 'b => 'd>`** | `r as <'a => 'b>` | `p as <'a => 'c, 'b => 'd>` | Compact on huge container types, but **cannot name anonymous/local `'_` borrows** (`&local`) when multiple anonymous lifetimes appear. |
| **D. `rebind<'b>(expr)`** | `rebind<'b>(r)` | Ambiguous (`PairView<'a, 'b>`) | **Rejected:** cannot express which lifetime slot is rebound when a type carries multiple lifetimes. |
| **E. `[{ affirm 'a: 'b; }]` only (no expression cast)** | `[{ affirm 'a: 'b; }]` | `[{ affirm 'a: 'c; affirm 'b: 'd; }]` | Ideal whenever both lifetimes are already named (no per-expression cast needed; existing subtyping coerces automatically), but **cannot rebind anonymous/local `'_` borrows** or narrow one branch-selected value without asserting `'a: 'b` globally. |

### Recommended Design: Combine Option A (`expr as Type`) + Option E (`[{ affirm ...; }]`)

Zero new keywords; two orthogonal, composable primitives that cover every case cleanly:

1. **Proof-block outlives & liveness witnesses (reuses existing `[{ affirm ...; }]`):**
   ```tersus
   // Local scope assertion — proves 'a outlives 'b (or T outlives 'a) here,
   // then adds it to st.lifetimeOutlives / st.typeOutlives for the rest of the scope:
   [{ affirm 'a: 'b; }]
   [{ affirm T: 'a; }]

   // Function / trait-method precondition — checked at every call site by the validator:
   fn useLonger<'a, 'b>(x: &'a Int) -> &'b Int [{ affirm 'a: 'b; }] { return x; }

   // Call-site liveness witness (PR 2 / Phase 12.4) — lets MirMoves defer a conservative
   // conflict/expiration check on r to a validator proof obligation:
   [{ affirm live(r); }]
   f(r, other);
   ```
   When both lifetimes are already named, `[{ affirm 'a: 'b; }]` needs **no cast at all**: ordinary subtyping and GAT `where` checking immediately use the proven bound.

2. **Expression-level rebind narrowing (extends existing `expr as ...`):**
   ```tersus
   r as &'b Int                // shared rebind (proves referent live & unmutated through 'b)
   r as &'b _                  // optional inner-type wildcard sugar (infers inner type from r)
   r as &'b mut Int            // mutable rebind (PR 2: proves live & exclusively held through 'b)
   p as PairView<'c, 'd>       // multi-lifetime struct rebind (unambiguous for every slot)
   s as Slice<'c, &'d Int>     // nested lifetime rebind
   v as Self::Item<'b>         // lending GAT projection rebind
   ```
   Optional sugar (easy to add or omit): `r as 'b` for single-lifetime types (`&'a T`, `&'a mut T`, `Str<'a>`, `Slice<'a, T>`), rejected with a diagnostic on multi-lifetime types.

   **Parsing rule in `withFieldsExpr` (`syntax.tersus:3800`):**
   After `KwAs`:
   - `&` (`&'b T`, `&'b mut T`) or `<` (`<T as Tr>::Item<'b>`) -> unambiguously a type rebind (`AstExpression::RebindType`).
   - Identifier -> if it resolves to an enum variant (`declaredCtorNode`, e.g. `Option::Some` without `<...>` lifetime args) keep existing `AstBuiltin::Cast` (`RequireVariant`); if it carries lifetime arguments or names a struct/type/GAT (`PairView<'c, 'd>`, `Str<'b>`, `Self::Item<'b>`) parse as `AstExpression::RebindType`. (Disambiguated cleanly at parse/elaboration time so existing `x as Option::Some` is 100% unchanged.)

---

## 4. Validator Model (`lib/validation/` & `lib/mir/encode/`)

Currently `lib/validation/` has **zero** representation of lifetimes (lifetimes are completely erased in `ValidationMono` before `MirEncode`). To validate lifetime rebinding soundly without bloating the core arithmetic solver, introduce a lightweight **Ghost Lifetime & Loan Epoch Model** in `MirEncode` + `lib/validation/`:

### 4.1 Representation in `data::validator::validator` & `lib/validation/`
Model each lifetime/borrow origin as a **ghost integer pair `(birth, death)`** (or symbolic epoch `end('a) : Int`) plus a **place-version counter `ver(place) : Int`**:
- **Program-point clock (`pc` / monotonic step counter):** Every lexical scope exit, `Drop`, `Move`, or `Realloc`/`Free` of a place `p` increments/fixes `death(p)` (or sets boolean fact `alive(p) = false`).
- **Mutation version (`ver(p)`):** Every write or `&mut` loan to `p` increments `ver(p)`.
- **Borrow creation (`&p` / `&mut p` producing ref `r`):** Records ghost facts:
  - `origin_alive(r) == alive(p)`
  - `origin_death(r) == death(p)` (for `'static`, `death('static) = +INF`; for parameter lifetime `'a`, symbolic `death('a)` with `death('a) >= call_exit`, plus `death('a) >= death('b)` for every declared/implied `'a: 'b` bound!)
  - `origin_ver(r) == ver(p)` (for shared borrows: immutable snapshot version)
  - `origin_mut_owner(r) == r` (for `&mut` borrows: exclusivity token)
- **Branches & joins (`lib/validation/joins.tersus`):** Path-sensitive facts (`if flag { r = &long; } else { ... }`) naturally carry exact `origin_death(r)` on each branch! When a branch proves `flag == true`, the validator knows `origin_death(r) == death(long) >= death('b)` and `ver(long) == origin_ver(r)`.

### 4.2 New `ExecutionStep` Obligations (Mirroring `RequireVariant`)
Add 2 minimal `ExecutionStep` variants in `lib/data/validator/validator.tersus` and `lib/validation/execution.tersus`:
1. **`RequireOutlives { lhs: ValueRef, rhs: ValueRef }`** (or desugared directly into `ExecutionStep::Check` over ghost `death(lhs) >= death(rhs)` + `no_mutation_between`!):
   - *Design preference:* Desugar directly into existing `ExecutionStep::Check` / `Assume` steps over ghost lifetime/version symbols in `MirEncode` wherever possible! That keeps the **trusted validator kernel (`lib/validation/`) tiny** and avoids adding new decision-procedure rules unless linear/difference inequalities (`differences.tersus`) need a dedicated transitivity axiom.
   - Check `lib/validation/differences.tersus`: Tersus's validator **already has a difference-logic solver (`x - y <= c`)**! Encoding `death('a) >= death('b)` as `death('b) - death('a) <= 0` gives **automatic transitive closure (`'a: 'b` & `'b: 'c` => `'a: 'c`) for free** inside `differences.tersus`!!
2. **`RequireLive { refVal: ValueRef, targetEnd: ValueRef, exclusive: Bool }`**:
   - Proves `alive(origin(refVal))` AND `death(origin(refVal)) >= targetEnd` AND (if shared) `ver(origin(refVal)) == captured_ver(refVal)` AND (if mutable) no conflicting active loan on `origin(refVal)`.

### 4.3 Interaction with `ValidationMono` & `MirMoves`
This is the most delicate soundness boundary in the compiler:
- **Today's pipeline:** `Elaborate` -> `MirMoves` (rejects borrow/escape errors) -> `ValidationMono` (erases lifetimes!) -> `MirEncode` -> `Validation`.
- **Phase 12 pipeline:**
  1. **Elaborator (`lib/elaborate/`):** Recognizes `rebind` / `[{ outlives 'a: 'b; }]` / `[{ live(r); }]`, type-checks the target type (still enforcing no `&'static mut`, no `&'static` interior mutability, and `NoRef`), records the rebind node in MIR (`rebind_lt` / `req_outlives` / `req_live` MIR statements), and allows the elaborator to use the asserted bound downstream.
  2. **MIR Moves (`lib/mir/moves/`):**
     - Continues to reject all **unannotated** borrow/escape/aliasing violations as hard errors (zero regression in ergonomics or safety).
     - When an explicit `rebind_lt` / `req_live` MIR marker is present, `MirMoves` validates the **non-overridable structural invariants** (no aliasing `&mut`, no dangling return of a strictly-local stack variable unless proven via a live non-local origin) and tags the marker with the exact **set of candidate origins & conflicting places** that the validator must disprove!
  3. **ValidationMono (`lib/mir/validationmono/`):** Preserves `rebind_lt` / `req_outlives` / `req_live` MIR markers and lifetime annotations on those markers (while still erasing lifetimes from ordinary runtime types).
  4. **MirEncode (`lib/mir/encode/`):** Translates each preserved marker into `ExecutionStep::Check` / `Assume` obligations over the ghost `(death, alive, ver)` epoch model, and emits `Assume` facts for function entry `where 'a: 'b` / implied bounds and callee return provenance.
  5. **MirEmit (`lib/mir/emit/`):** Erases `rebind_lt` / `req_outlives` / `req_live` to zero-cost identity/no-op (identical to `affirm` / `ghost`!).

---

## 5. Two-PR Phased Implementation Plan

### PR 1 — Shared Rebinding & Outlives Witnesses (Phases 12.1–12.3)

#### Phase 12.1 — Specification, Grammar & AST/MIR Wire Representation
- Extend `[{ affirm ...; }]` (`proofStatement`) to parse `affirm 'a: 'b;` and `affirm T: 'a;`.
- Extend `withFieldsExpr` (`syntax.tersus:3800`) after `KwAs` to parse `expr as Type` (`r as &'b Int`, `r as &'b _`, `p as PairView<'c, 'd>`, `v as Self::Item<'b>`) alongside existing `expr as Enum::Variant`.
- Add AST nodes (`AstProof::AssertOutlives`, `AstExpression::RebindType`) and MIR markers (`req_outlives`, `rebind_lt`) in `lib/mir/full/` with zero-cost no-op erasure in `lib/mir/emit/`.
- Hard-reject proof-gated lifetime rebinding when validation is disabled (`--no-validate` / unchecked mode).

#### Phase 12.2 — Ghost Lifetime Epoch Model in `MirEncode` & `lib/validation/`
- Encode symbolic lifetime endpoints `death('a)` (`death('static) = +INF`, function-entry `death('a) >= exit_epoch`, declared/implied `'a: 'b` => `death('a) >= death('b)`) using `differences.tersus` (giving transitive closure for free).
- Track per-local/per-origin `origin_death(r)`, `origin_alive(r)`, and `origin_ver(r)` across copies, borrows, field projections, struct construction, enum variants (`Option<&'a T>`), control-flow branches, joins, and loops.
- Discharge `[{ affirm 'a: 'b; }]` and `[{ affirm T: 'a; }]` via `ExecutionStep::Check`; unprovable bounds fail validation with `"Could not prove: lifetime 'a outlives 'b"`.

#### Phase 12.3 — Expression-Level Shared Reference & Multi-Lifetime View Rebinding
- Support `expr as Type` for `&'a T` (and `&'b _` wildcard), `Str<'a>`, `Slice<'a, T>`, multi-lifetime structs (`PairView<'c, 'd>`), nested lifetime types (`Slice<'c, &'d Int>`), and lending GAT projections (`Self::Item<'b>`).
- Enforce unconditional elaborator invariants: reject `&'static mut`, `&'static` interior mutability, and non-matching inner type skeletons.
- Emit `MirEncode` proof obligations checking **both** `origin_death(expr) >= death(target_lt)` **and** `ver(origin) == captured_ver` (no intervening mutation/drop/move) for every rebound lifetime slot.
- Wire into `MirMoves` so proven rebinds update loan provenance without permitting unproved stack escapes.

---

### PR 2 — Mutable Rebinding, Call Witnesses & Preconditions (Phases 12.4–12.5)

#### Phase 12.4 — Function/Trait `affirm 'a: 'b` Preconditions, `&'a mut T` Rebinding & `[{ affirm live(r); }]`
- Allow `[{ affirm 'a: 'b; }]` / `[{ affirm T: 'a; }]` in function and trait-method preconditions (`ins`), checked by the validator at every call site and assumed inside the callee body; export/import in `lib/elaborate/exports.tersus` and `elaborate.tersus`.
- Add exclusivity-token tracking in `MirEncode` for `&'a mut T` rebinding (`r as &'b mut T`, proving liveness + zero conflicting active `&T`/`&mut T` loans).
- Allow `[{ affirm live(r); }]` before a call to defer conservative `MirMoves` borrow-conflict/liveness rejections on `r` to a validator proof obligation proving disjointness from every mutated place in the call and post-call liveness.

#### Phase 12.5 — Lending GAT Integration, Adversarial Soundness Suite & Docs
- End-to-end lending GAT + lifetime rebinding tests (branch-narrowed `Option<Self::Item<'a>>` rebind, loop-carried lending iterator rebind with index-disjointness proof, conditional `'a: 'b` GAT projection).
- Dedicated adversarial soundness corpus (`tests/corpus/lifetime_rebind.tests`):
  - Rebinding stack local `&local` to `'static` (rejected by validator).
  - Rebinding `&'a T` to `&'b T` across a mutation/push/drop of the owner (rejected by validator).
  - Rebinding `&'a mut T` to alias another live `&mut T` or `&T` (rejected by validator).
  - Rebinding under `--no-validate` / unchecked build (hard-rejected).
  - Rebound reference through `Option::None` or generic projection (still enforced by `checkRefWellFormed`).
- Document in `REFERENCES.md`, `LANGUAGE.md`, and `ASSOC_TYPES_CONSTS.md` (§13).

---

## 6. Open Syntax Polish Items (Before Coding Phase 12.1)

- Whether to also include the single-lifetime shorthand `r as 'b` alongside `r as &'b _` / `r as Type`, or keep strictly one expression form (`expr as Type` with optional `_` inner-type wildcard).
- Whether `r as <'a => 'c, 'b => 'd>` is worth adding later for deeply nested container types where repeating the full type is noisy (not needed in PR 1).
