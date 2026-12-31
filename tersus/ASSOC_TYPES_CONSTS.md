# Associated Types, Associated Constants, and Multi-Impl Traits (Design Specification)

> **Status: Phases 0–11 Complete (Core Associated Types & Constants, Stdlib Migration, Multi-Impl Coherence, Non-Borrowing GATs, Performance Audit, Full Named Lifetimes, and Lending GATs).**
> Baseline: `origin/master` `491db71` (2026-12-12). Sections 1–9 preserve the original Phase 0 specification against baseline `491db71`; Section 10 summarizes the completed Phases 1–9 implementation and performance audit.
> Master plan: `~/notes/users/wweirather/.claude/plans/tersus-associated-types-constants-master-plan.md`.
> Phases 10–11 (full named lifetime parameters and lending/borrowing GATs) are now implemented (see Sections 11–12).

---

## 1. Motivation & Design Summary

Tersus traits currently take positional type parameters only (`Future<T>`, `Sequence<E>`, `Growable<E>`, `Deref<T>`) and permit at most one implementation per `(Trait, BaseType)` (`lib/elaborate/traits.tersus:3967`). That leaves four structural gaps:

1. **Redundant output parameters** in generic signatures (`blockOn<T, F: Future<T>>`, `join2<A, B, FA: Future<A>, FB: Future<B>>`, `pick<S: Sequence<E>, E>`).
2. **Phantom and redundant struct parameters** (`Select2<A, B, FA, FB>`, `MapFut<A, B, F, G>`, and `Join2<A, B, FA, FB>` storing `Option<A>` / `Option<B>` because generic structs cannot yet carry trait bounds or project `FA::Output`).
3. **Unparameterized supertraits and `Sequence`/`Growable` coupling**: supertraits are encoded as `":Name"` strings in `traitParams` (`lib/data/codec/codec.tersus:45-52`) with no `supers` field in `AstInterface` (`lib/data/ast/ast.tersus:250-254`). `Growable<E>` relies on a name-scanning heuristic in `traitStub` (`lib/elaborate/traits.tersus:381-396`), while `Sequence<T> for List<T>` requires `T: Clone` solely for cloning `get` (`lib/std/prelude/prelude.tersus:34-43`).
4. **No compile-time constants**: no `const` keyword, no module/inherent/trait constants, no `const fn`, and no static path dispatch on type parameters (`lib/elaborate/expr.tersus:2355`).

**Core architectural choices:**

- **Option 1B (First-class `Type::TProj` and `Size::SAssoc` through `MirMono`):** Projections are represented explicitly from parser through pre-monomorphization MIR and normalized completely away by `MirCopies` and `MirMono`. Every pre-mono `E0` pass handles `proj`/`sassoc` explicitly (Section 5); `MirOwnership`, `MirOpt`, and `MirEmit` never see them.
- **Associated types are `NoRef` through Phases 1–9:** Matching `TParam` (`LANGUAGE.md:1560`), associated-type RHS must satisfy `NoRef`. Borrowed associated types and lending GATs wait for full named lifetime support (Phases 10–11). Outer-borrow signatures (`-> &Self::Elem from self`) work immediately.
- **Single trusted evaluator (`lib/validation/`):** `F0` evaluates concrete `const` expressions with a deterministic fuel-bounded evaluator (`lib/elaborate/consteval.tersus`), then lowers every `const` to a hidden terminating initializer function with `ensures return = <F0 value>` so `lib/validation/` re-proves every constant.
- **One canonical multi-impl identity:** `(traitDef, normalizedInputArgs, selfPattern)` replaces `pairKey(traitName, baseType)` across all seven compiler subsystems in Phase 7.

---

## 2. Surface Grammar & Parser Disambiguation

### 2.1 Reserved Keywords

Reserve two new keywords in `lib/parser/lexer/lexer.tersus`:

- `KwType` (`type`)
- `KwConst` (`const`)

*(Audited against `tersus/lib/`: zero code-identifier collisions on `type` or `const`.)*

Activate already-reserved `KwWhere` (`where`, `lexer.tersus:83`) on declarations.

**Disambiguation with `forall ... where`:** Existing quantifier guards (`forall j where j >= 0, j < n: P`, `lib/std/prelude/prelude.tersus:38`) appear **only** inside proof expressions immediately following `forall <ident>`. Declaration `where` clauses appear **only** at top-level/item declaration boundaries:

- `fn name<...>(...) -> Ret [writes(...)] [from ...] [where ...] [contracts] [~|shrinks ...] { ... };`
- `trait Name<...> [: Super1 + Super2] [where ...] { ... };`
- `impl<...> [Trait<...> for] Type [where ...] { ... };`
- `struct Name<...> [where ...] { ... } [invariant ...];`
- `enum Name<...> [where ...] { ... };`
- `type Assoc<...> [: Bounds] [where ...] [= Default];` (inside `trait` / `impl`)

Because proof blocks are enclosed in `[{ ... }]`, declaration `where` and `forall ... where` never share a lookahead context.

### 2.2 Trait & Impl Items

```ebnf
TraitItem     ::= TraitFn | TraitAssocType | TraitAssocConst ;

TraitAssocType ::= "type" UpperIdent [ GenericParamList ]
                   [ ":" BoundList ] [ WhereClause ] [ "=" Type ] ";" ;

TraitAssocConst ::= "const" Ident ":" Type [ ContractBlock ] [ "=" Expr ] ";" ;

ImplItem      ::= ImplFn | ImplAssocType | ImplAssocConst ;

ImplAssocType ::= "type" UpperIdent [ GenericParamList ] [ WhereClause ] "=" Type ";" ;

ImplAssocConst ::= "const" Ident ":" Type "=" Expr ";" ;

ModuleConst   ::= [ "pub" ] "const" Ident ":" Type "=" Expr ";" ;
ConstFn       ::= [ "pub" ] "const" "fn" Ident [ GenericParamList ] "(" ParamList ")"
                  "->" Type [ WhereClause ] [ ContractBlocks ] Block ";" ;
```

Notes:
- `ContractBlock` on `TraitAssocConst` is a single `[{ affirm ...; }]` validation block whose expressions may reference `Self::NAME` (and any earlier `const` items on `Self` or supertraits).
- `GenericParamList` on `TraitAssocType` / `ImplAssocType` accepts type (`UpperIdent`), size (`lowerIdent`), and region (`lowerIdent: Alloc`) parameters with optional inline bounds (Phase 8).
- `const fn` cannot carry `~` (parse or elaboration error: `"const fn must terminate; remove ~"`).

### 2.3 Projections & Associated Constraints

```ebnf
Type          ::= ...
                | Type "::" UpperIdent [ GenericArgList ]              // shorthand: F::Output, F::SlabView<a>
                | "<" Type "as" TraitRef ">" "::" UpperIdent [ GenericArgList ] ;

SizeExpr      ::= IntLit | "?" | lowerIdent
                | Type "::" Ident                                      // bare associated const: T::WIRE_LEN
                | "<" Type "as" TraitRef ">" "::" Ident ;

Expr          ::= ...
                | Type "::" Ident                                      // constant path: T::MAX, PAGE_SIZE
                | "<" Type "as" TraitRef ">" "::" Ident ;              // qualified constant path

TraitRef      ::= Path [ "<" TraitArgList ">" ] ;
TraitArg      ::= Type | SizeExpr | RegionExpr                         // positional input args
                | UpperIdent "=" Type                                  // assoc type equality: Output = Int
                | UpperIdent ":" BoundList                             // assoc type bound: Elem: Clone + Eq
                | Ident "=" Expr ;                                     // assoc const equality: WIRE_LEN = 16

WhereClause   ::= "where" WherePred ( "," WherePred )* [ "," ] ;
WherePred     ::= Type ":" BoundList                                   // F::Output: Clone
                | Type "=" Type                                        // F::Output = Int
                | Expr "=" Expr ;                                      // C::WIRE_LEN = 16 (const pred)
```

**Parser disambiguation rules:**
1. **`<Type as TraitRef>::Item` vs `<` comparison:** In type position, `<` unambiguously starts a qualified projection. In expression position, Tersus already parses `<Type as Trait>::method(...)` for qualified calls (`LANGUAGE.md:657`); extending it to `<Type as TraitRef>::Item` (with optional `(...)` for calls, or bare for `const`) reuses the same lookahead (`<` followed by a type + `as` + trait + `>::`).
2. **Positional vs named `TraitArg` inside `Trait<...>`:** Named constraints (`Ident = ...`, `UpperIdent : ...`) must follow all positional input arguments (`Index<Int, Output = Byte>`, never `Index<Output = Byte, Int>`). Lookahead of 2 tokens (`Ident` followed by `=` or `:`) distinguishes named constraints from positional type/size/region arguments unambiguously.
3. **`Self::Variant` vs `Self::Assoc`:** Inside an `impl` for an enum, an enum variant and an associated type cannot share a name (checked at impl registration, matching `LANGUAGE.md:651` for methods vs variants).
4. **Static paths on type parameters (`T::method()`, `T::CONST`):** Extend `traitCall` (`lib/elaborate/expr.tersus:2355`) and variable path resolution (`expr.tersus:445`) to recognize `path` when `path` is in `st.typeScope` (mapping to `parameterOwner(&path)`) or is a rigid `TProj` with bounds, before falling through to `general`.

### 2.4 Structured Supertraits

Retire the `":Name"` prefix convention in `traitParams` (`lib/data/codec/codec.tersus:45-52`). Add:

- `AstTraitRef { n: Int, args: Int }` (holding positional input args and associated constraints).
- `supers: Int` (`AstTraitRefs`) on `AstStatement::TraitDef` (`lib/data/ast/ast.tersus:91`) and `AstEntry::TraitEntry` (`ast.tersus:222`).

Supertrait cycles (`trait A: B; trait B: A;`) are rejected by DFS at `checkTrait`. Supertrait associated-type/const items are visible through `Self::Item` and `T::Item` when unambiguous, and an impl of a subtrait must have a matching impl of every supertrait whose associated constraints agree.

---

## 3. Constrainedness Rule & Unresolved-Param Hardening

### 3.1 Why Constrainedness Is Required

`MirCopies.callTypes`/`calling` (`lib/mir/copies/calls.tersus:348-441`) recovers every generic type and size argument of a callee by structurally matching the generic signature's parameter and return types against the caller's operand and destination types; missing bindings fail with `missingArg`. Meanwhile, `MirMono` (`lib/mir/mono/functions.tersus:371`) currently substitutes `int` silently when a type parameter is unmatched:

```tersus
// lib/mir/mono/functions.tersus:369-373 (current master)
for name in monoSection(target.header, "typeparams") {
    ty = monoLookup(bs, name);
    if size(ty) = 0 { ty.push(full::tokens::word("int")); };
    out.push(ty);
};
```

If an impl or function leaves a parameter constrained only inside a bound or projection — e.g.:
```tersus
impl<T, F: FnMut(&mut Context) -> Poll<T>> Future for PollFn<F> { type Output = T; ... }
```
then `MirCopies`/`MirMono` matching `PollFn<F>` against `PollFn<Closure$1>` cannot recover `T`, crashing in `MirCopies` or silently monomorphizing `T = Int` in `MirMono`.

### 3.2 Exact Constrainedness Rules (E0207 Equivalent)

Define `covered(ty)` as the set of type/size/region parameters appearing in `ty` **outside** any `TProj` or `SAssoc` (i.e., under `TNamed`, `TTuple`, `TArray`, `TRef`, `TMutRef`, `TAddr`, `TBlock`, `TUninit`, `TFn`, `TBoxedClosure`, or bare `TParam`/`SParam`/`RParam`).

1. **Trait `impl` headers (`impl<P...> Trait<In...> for SelfTy where ...`):**
   - Every parameter in `P...` must appear in `covered(SelfTy) ∪ covered(In...)`, **or** be uniquely determined by a chain of equality constraints `Q::Assoc = ...` where `Q` is already constrained.
   - *(Note: in `impl<T, F: FnMut(...) -> Poll<T>> Future for PollFn<T, F>`, `T` is in `covered(PollFn<T, F>)`, so `PollFn<T, F>` is valid; dropping `T` from `PollFn` requires callable traits to expose `FnMut::Output` so `T` is not a separate impl parameter.)*
2. **Inherent `impl` headers (`impl<P...> SelfTy where ...`):**
   - Every parameter in `P...` must appear in `covered(SelfTy)`.
3. **Generic functions (`fn f<P...>(a_i: A_i) -> R where ...`):**
   - Every parameter in `P...` must appear in `covered(A_1) ∪ ... ∪ covered(A_k) ∪ covered(R)`, or be determined from an equality bound `X::Assoc = P` on an already-constrained `X`.
   - Call sites supply explicit type/size args in `Instance` (`lib/elaborate/traits.tersus:2845`) for bounded templates; unbounded generics (`MirMono`) recover all params by matching `A_i` and `R`.
4. **Generic structs/enums (`struct S<P...> where ...`):**
   - Every parameter in `P...` must be explicitly passed at every type instantiation `S<Args...>`, so `covered(S<P...>) = P...`.
   - Phantom parameters like `Pending<T>` remain valid because callers/annotations instantiate `Pending<Int>` explicitly.
5. **Hard error in `MirMono`:** Replace `lib/mir/mono/functions.tersus:371`'s silent `word("int")` fallback with a hard error naming the function and unresolved parameter (after checking zero existing corpus tests rely on uninstantiated defaulted params — any test relying on `nil<T>() -> List<T>` defaulting to `Int` already resolves `T = Int` in the elaborator before MIR lowering, `LANGUAGE.md:2066`).

---

## 4. Normalization, Equality Constraints, Caches & Regions

### 4.1 Representation in `lib/elaborate/state.tersus`

Add two `Ty` kinds to `lib/elaborate/state.tersus`:
- `kind = 18` (`TProj`): `name = assoc`, `types = [traitName]`, `n = traitDefId`, `args = [selfTy, ...traitArgs, ...assocArgs]`, with `sizes` encoding `[intText(size(traitArgs))]` (or dedicated fields on `Ty` once `DefId` metadata settles).
- `kind = 24` (`SAssoc`): `name = assoc`, `types = [traitName]`, `n = traitDefId`, `args = [selfTy, ...traitArgs]`.

Add per-function/per-impl scope fields on `St`:
- `projEqs: List<ProjEq>` (`{ lhs: Int, rhs: Int }`) — active equality assumptions from inline `Trait<Assoc = Ty>` and `where T::Assoc = Ty` (and `const` equalities `C::N = 16`).
- `eqScopeId: Int` — monotonically incremented whenever `projEqs` changes (0 when empty).
- `hasProjections: Bool` — fast-path flag; stays `false` when the module/function contains no `TProj`/`SAssoc` so `normalizeTy` returns in O(1).

### 4.2 Normalization Algorithm (`normalizeTy` / `normalizeSize`)

```
normalizeTy(st, ty, stack, fuel):
  if !st.hasProjections: return ty
  t = resolve(st, ty)
  if fuel <= 0:
    return typeError("normalization depth limit (64) exceeded for " + render(t))

  if t is not TProj(selfTy, tr, trArgs, assoc, gatArgs):
    // recursively normalize child type/size args only if needed
    return mapChildren(normalizeTy(_, stack, fuel), t)

  // Step 1: normalize head & arguments
  self'   = normalizeTy(st, selfTy, stack, fuel)
  trArgs' = map(normalizeTy, trArgs)
  gatArgs'= map(normalizeTy, gatArgs)
  proj'   = TProj(self', tr, trArgs', assoc, gatArgs')

  // Step 2: PENDING check (H1)
  // If self' or any input trArgs' is an unresolved TVar/SVar/RVar, do NOT treat as rigid
  // and do NOT guess an impl; leave proj' pending until variables bind.
  if containsUnresolvedVar(self') || any(containsUnresolvedVar, trArgs'):
    return proj'

  // Step 3: cycle check
  key = canonicalProjKey(proj')
  if key in stack:
    return typeError("cycle while normalizing associated type: " + formatCycle(stack, key))

  // Step 4: local equality assumptions (`where` / inline `Assoc = Ty`)
  for eq in st.projEqs:
    if matchesProj(eq.lhs, proj', &subst):
      rhs' = applySubst(subst, eq.rhs)
      return normalizeTy(st, rhs', stack + [key], fuel - 1)

  // Step 5: unique impl lookup (head-indexed by (tr, headOf(self')))
  impl = selectImpl(st, tr, self', trArgs')
  if impl.found:
    rhs = lookupAssocOrDefault(impl, assoc)     // substitutes impl params & gatArgs'
    return normalizeTy(st, rhs, stack + [key], fuel - 1)

  // Step 6: rigid projection (e.g. F::Output where F is a TParam or rigid TProj)
  return proj'
```

**Termination guarantee:** Every recursive reduction step (Steps 4 and 5) strictly decrements `fuel` (initial `64`) and pushes `canonicalProjKey(proj')` onto `stack`. Direct or mutual cycles (`type A = Self::B; type B = Self::A;`) fail deterministically in Step 3 with the exact cycle path; non-cyclic infinite expansion (`type Next = Wrap<Self>::Next;`) terminates deterministically at `fuel = 0`.

### 4.3 Interaction with `unify` (`lib/elaborate/state.tersus:1121-1200`)

1. **Normalize before structural matching:** `unify(a, b)` normalizes `a` and `b` via `normalizeTy` when `st.hasProjections` is true.
2. **Pending projections (`H1`):** When unifying a pending projection `<?v as Tr>::Assoc` against a concrete type `T`, record a deferred obligation `(proj, T)` on `St.pendingProjEqs` and return `ok = true`. After argument inference and `templateBounds` resolve `?v` (`lib/elaborate/traits.tersus:2409`), drain `St.pendingProjEqs` to a fixed point (normalize each pending projection and unify with `T`; fail if any remain unresolved or disagree). This eliminates argument-order sensitivity. A call's bounds and its associated equalities are read to a fixed point. Before each round of bounds, `templateReadyProjEqs` unifies the equalities with one side known, so `where P: Producer, P::Out = U, F: Take<U>` takes `U` from `P` before `F: Take<U>` could settle on the first `Take<..>` impl of `F`, whichever order the predicates and the impls are in. A bound whose unknown arguments several impls could meet is held while anything else makes progress. The call is refused only when no equality decides anything more.
3. **No `inTrait` wildcard on `TProj` (`H1`):** Line `1133` (`if (kx = 12 || ky = 12) && st.inTrait`) matches bare `TParam`s only (`kx = 12`). `TProj` (`kx = 18`) must NEVER trigger the `inTrait` wildcard — two `TProj`s unify only if they normalize to equal types or have identical `(selfTy, traitDef, traitArgs, assoc, assocArgs)`.
4. **Rigid `TProj` equality:** Two rigid `TProj`s unify iff `traitDef` and `assoc` match and their `selfTy`, `traitArgs`, and `assocArgs` unify component-wise.

### 4.4 Inherited Defaults, Bounds on Projections, and Stub Instantiation

- **Inherited defaults (`H1`):** When an `impl` omits a defaulted associated type (`type Output = DefaultTy;`) or constant (`const N: Int = defaultExpr;`), `checkImpl` substitutes `Self` and impl parameters into the default and runs the **exact same** `NoRef`, bound-satisfaction, and `const`-contract checks as an explicit override.
- **Generalized `BoundInfo` (`M3`):** Generalize `BoundInfo.p` (`lib/elaborate/state.tersus:118`) from a bare parameter name `String` to a rigid type ID `subjectTy: Int` (`TParam` or `TProj`), with canonical owner key `ownerKey(ty)`:
  - `TParam("T")` → `"$param T"` (unchanged)
  - `TProj(self, Tr, args, Assoc)` → `"$proj <" + ownerKey(self) + " as " + Tr + args + ">::" + Assoc`
  `boundAsImpl` registers trait stubs under `ownerKey(subjectTy)` so `x: F::Output` with `where F::Output: Clone` resolves `x.clone()`, `Clone::clone(&x)`, and `=` (`Eq`) identically to bare `T: Clone`.
- **Stub signature instantiation under `where` equalities (`M6`):** Inside a generic body with `where F::Output = Int`, calling `f.poll(&mut cx)` targets the bound stub `<$param F as Future>::poll` whose declared return type in `st.fns` is `Poll<F::Output>`. In `boundAsImpl`, every bound stub signature is normalized through `normalizeTy` under the function's active `st.projEqs` before registering in `st.fns` and `st.boundStubSigs`, AND the call's emitted MIR destination local takes the normalized type (`Poll<Int>`). In `MirEncode`, the validator sees the stub's instantiated contract with `F::Output` equated to `Int`, so MIR types and proof terms agree everywhere.

### 4.5 Instance Caches (`H2`) & Region Elision

- **Scoped `ensureInstance` / `refCache` (`lib/elaborate/core.tersus:90-166,918-925`):**
  - When `st.eqScopeId = 0` (no active `where` equalities), `ensureInstance` and `refCache` behave identically to today (preserving O(1) lookup).
  - When `st.eqScopeId > 0` and any field/variant of a generic struct/enum contains a `TProj`, compute normalized field types into a per-scope overlay map `st.scopedCtors` (keyed by `(eqScopeId, rawInstanceName)`) and skip writing to global `st.ctors`/`st.refCache`. Popping a function scope clears `st.scopedCtors`.
- **Region elision on associated-type RHS (`H2`):**
  - `ALLOCATORS.md:58-59` specifies implicit `ctx` in functions and implicit owner region in structs, but `impl` blocks have no `ctx` region.
  - **Rule:** In `type Assoc = Ty;` (outside a GAT with explicit region params), any omitted region on a region-bearing type in `Ty` defaults to `System` (matching `struct Cache { entries: List<Int, System> }` and `LANGUAGE.md:2519`). To vary the region, declare an explicit region parameter on the `impl` (`impl<a: Alloc> ... for Slab<T, a> { type Handle = Block<T, a>; }`) or on a GAT (`type SlabView<a: Alloc> = Slab<Self::Elem, a>;`, Phase 8).
- **Derived `Clone` / `Eq` (`M3`):** Update `lib/elaborate/derive.tersus:23-93` (`collectDeriveParams` / `deriveAutoBounds`) to walk normalized struct/enum field types and collect both bare `TParam`s and rigid `TProj` heads (`FA::Output` in `Join2<FA, FB>`), emitting `BoundInfo` entries for each so `impl<FA: Future, FB: Future> Clone for Join2<FA, FB> { };` automatically derives `where FA: Clone, FB: Clone, FA::Output: Clone, FB::Output: Clone`.

---

## 5. Complete 8-Pass `E0` `TProj` / `SAssoc` Audit Matrix (Option 1B)

### 5.1 MIR3 Wire Token Format (`lib/mir/full/tokens.tersus`)

- **Type projection:** `proj <selfTy> "<traitName>" <traitDefId> <nTraitArgs> <arg_1>...<arg_n> "<assoc>" <nAssocArgs> <garg_1>...<garg_m>`
- **Size projection:** `sassoc <selfTy> "<traitName>" <traitDefId> <nTraitArgs> <arg_1>...<arg_n> "<assoc>"`
- `typeEnd` and `sizeEnd` in `lib/mir/full/tokens.tersus` parse both forms deterministically in a single pass.
- `FullProgram` adds two top-level record sections (retained across `Link` and `MirCopies`, cleared only after `MirMono`):
  - `assoctype <implKey> "<traitName>" <selfPat> <nIn> <inArgs...> "<assoc>" <nGatParams> <gatParams...> <rhsTy>`
  - `assocconst <implKey> "<traitName>" <selfPat> <nIn> <inArgs...> "<constName>" <constTy> <constVal>`

### 5.2 Per-Pass Audit Table

| # | Pass & File:Lines | Current `param`/`p` Behavior | Failure Mode if `proj`/`sassoc` Unhandled | Required Phase 2 / Phase 5 Update |
|---|---|---|---|---|
| 1 | **`MirMoves`** `lib/mir/moves/base.tersus:779-784` (`isCopyTypeGo`), `:1019-1095` (`referenceReach`) | `isCopyTypeGo` checks `param` via `parameterCopy(&root)`. `referenceReach` returns `false` for `param` (queries 0/1/2) and scans tokens for `rkind`/`rlocal` (query 3). | `type Elem: Copy` treated as non-`Copy` (spurious move errors on `S::Elem` copies). | In `isCopyTypeGo`, add `tag = "proj"` checking `copies.contains(projCopyKey(ty))` (populated from `Copy` bounds on `TProj` owners). In `referenceReach`, `proj` remains `NoRef` (false for queries 0/1/2; query 3 token scan already covers GAT regions). |
| 2 | **`Link` & `Prune`** `lib/mir/reachability/prune.tersus:361-475` (`sizeText`, `typeText`, `listImage`, `groundTokens`) | `typeText` renders `param` as `'T`; `sizeText` renders `p`; `listImage` recurses into type children; `groundTokens` returns `false` on `param`/`var`/`forall`/`p`/`v`. | `typeText` returns `""` (corrupt instance keys); `groundTokens` returns `true` for `proj`/`sassoc` (premature concrete-type assumptions); `Link` drops `assoctype`/`assocconst` records. | Render `proj`/`sassoc` deterministically in `typeText`/`sizeText`; recurse into `proj` children in `listImage` and `typePositions`; mark `proj` and `sassoc` non-ground in `groundTokens`; merge & prune `assoctype`/`assocconst` tables in `lib/mir/link/merge.tersus`. |
| 3 | **`MirCopies`** `lib/mir/copies/{types,calls,worklist,keys}.tersus` | `substituteType`/`substituteSize` substitute `param`/`p`; `resolveBound` looks up `<owner as trait>::method`; `MIR.md:203` empties trait tables after copies. | `proj`/`sassoc` never normalize when `F` is instantiated; bound calls on `F::Output` fail `copyLookup(&cx.types, &bv.param)`; `MirMono` loses assoc tables for generic structs. | Update `substituteType`/`substituteSize` to substitute inside `proj`/`sassoc` and immediately normalize when `selfTy` (and `traitArgs`) become concrete using `program.assocTypes`/`assocConsts`. Resolve bound calls whose `bv.param` is a projection owner by substituting and normalizing `bv.subjectTy`. Retain `assocTypes`/`assocConsts` in `FullProgram` past `MirCopies` (update `MIR.md:203`). Feed concrete `SAssoc` through `sizeOperand`/`extras` (`calls.tersus:378-441`). |
| 4 | **`ValidationMono`** `lib/mir/validationmono/types.tersus:39-150` (`namedTypes`, `symbolic`, `typeMatch`, `matchSizes`) | `symbolic` returns `true` on `param` and size `p`; `typeMatch` binds `param`; `matchSizes` binds `p`. | `symbolic` returns `false` for `proj`/`sassoc` (tries to monomorphize unspecialized templates); `namedTypes` misses structs inside `proj` args. | Walk `proj` children in `namedTypes`; return `true` for `proj` and `sassoc` in `symbolic`; normalize concrete `proj`/`sassoc` during `ValidationMono` substitution on unbounded generics (Phase 2/5). |
| 5 | **`MirEncode` (Validator Encoder)** `lib/mir/encode/types.tersus:390-430` (`mayBeVariant`, `mayBe`), `calls.tersus:538-575` (`mentionsParameter`), `composites.tersus:80-115` (`arraySizeInfo`) | `mayBe`/`mayBeVariant` return `true` on `param`/`var`/`forall`; `mentionsParameter` returns `true` on `param`/size `p`; `arraySizeInfo` decodes `c` (kind 1) and `p` (kind 2). | **SILENT UNSOUNDNESS:** `mayBe(proj, int)` returns `false`, letting single-pass generic validation assume `F::Output` never aliases `Int`; `mentionsParameter` misses `proj`/`sassoc`; `Array<T, T::N>` loses `size(a) = T::N` fact. | Add `proj` alongside `param` in `mayBeVariant` (`:391`), `mayBe` (`:411`), and `mentionsParameter` (`calls.tersus:544`, plus `sassoc` in `array`/`named` checks). Add `kind = 3` (`SAssoc`) to `arraySizeInfo` (`composites.tersus:100`) mapping to a dedicated symbolic constant term in `FnInfo`, with trait `const` contract clauses assumed at entry. |
| 6 | **`MirLists`** `lib/mir/lists/functions.tersus:640-665` (`mentionsParameter`) | Returns `true` on `param` and size `p`. | Generic template containing `List<F::Output>` misclassified as concrete during storage lowering. | Return `true` on `tag = "proj"` and `sassoc` size tokens in `mentionsParameter`. |
| 7 | **`MirMono`** `lib/mir/mono/{types,functions,tokens}.tersus` | `monoSymbolic` (`types.tersus:91-104`) checks `param`/`p`; `monoSubstitute` substitutes `param`/`p`; `monoCallMatchIn` (`functions.tersus:371`) defaults missing param to `int`. | Generic structs with projected fields (`Join2<FA, FB>`) fail to normalize `Option<FA::Output>` → `Option<Int>` in `monoInstantiateRecord`; unresolved params silently become `Int`. | Recognize `proj`/`sassoc` in `monoSymbolic`; normalize concrete `proj`/`sassoc` in `monoSubstitute` and `monoInstantiateRecord` using retained `program.assocTypes`/`assocConsts`; thread GAT `a: Alloc` regions post-normalization; replace `:371` `int` fallback with hard error; clear `assocTypes`/`assocConsts` after `MirMono`. |
| 8 | **`MirVerify`** `lib/mir/verify/verify.tersus:337-385,503-540` (`subType`, `constantFits`) | `subType` and `constantFits` accept `Type::TParam` as opaque; `TArray` matches `SConst`/`SAny`/`SParam`/`SVar`. | Pre-mono verify rejects valid generic MIR with `TProj`/`SAssoc`; post-mono verify fails to catch leaked projections before `MirOwnership`/`MirEmit`. | In pre-mono mode, treat `Type::TProj` like `TParam` in `subType`/`constantFits` and compare `Size::SAssoc` structurally. In post-`MirMono` mode (`verifyProgram` in `pass mono-ownership-emit`), **reject any occurrence of `Type::TProj` or `Size::SAssoc` as a hard verifier error**. |

**Exit invariant:** No pass in `lib/mir/ownership/`, `lib/mir/opt/`, or `lib/mir/emit/` adds any `TProj` or `SAssoc` branch, enforced mechanically by `MirVerify` in step 7.

---

## 6. `const`, Associated Constants & Validated `F0` `const fn` Evaluator

### 6.1 Keeping `lib/validation/` as the Sole Trusted Evaluator

`F0` runs before `lib/validation/`. To prevent `lib/elaborate/consteval.tersus` from expanding the trusted computing base (`AGENTS.md`):

1. During elaboration, `consteval` evaluates every concrete `const NAME: Ty = expr;` (module, inherent impl, or trait impl) to a candidate `ConstVal` so type checking and `Array<T, NAME>` sizing proceed immediately.
2. For every concrete `const`, `F0` **also** emits a hidden, terminating initializer function `$const_init$<CanonicalDef>() -> Ty` whose body is the elaborated `expr` and whose output contract is:
   - `affirm return = <literal MIR encoding of ConstVal>;` (structural equality over scalars, tuples, fixed arrays, structs, enums, string literals), **plus**
   - for trait impl `const`s, every trait-declared `const` contract clause with `Self::NAME` substituted by `return`.
3. `lib/validation/` validates `$const_init$<CanonicalDef>` like every other function. If `consteval` has a bug, overflows, divides by zero, violates a `const fn` precondition, or breaks a trait `const` contract, **`lib/validation/` refuses the program**.
4. After validation, `$const_init$*` functions are pruned by reachability (never emitted into final binaries).

### 6.2 `const fn` Purity & Termination Rules

A `const fn` is checked by `F0` and validated by `lib/validation/` under four rules:
- **Terminating:** Must not be marked `~` (every loop and recursion requires a valid `shrinks` proof, checked by `lib/validation/`).
- **Pure:** May call only other `const fn`s and pure arithmetic/bitwise/word/tuple/array/struct/enum operations. Forbidden: I/O (`writeByte`, `readByte`, `argCount`, `std::fs`, etc.), `extern fn`, `Thread::spawn`, `std::atomic`, `Addr`/`Block`/`Uninit` raw memory operations, `Box::new`, `List` allocation, and `with <allocator>`.
- **No mutable borrows in Phase 5 evaluator:** `const fn` parameters are by-value (`T`) or shared borrow (`&T` read-only view); `&mut` parameters and heap mutation are rejected in Phase 5.
- **Usable at runtime:** A `const fn` compiles as an ordinary function when called from non-const code.

### 6.3 `ConstVal` Domain & Deterministic Limits (`lib/elaborate/consteval.tersus`)

- **Supported value types:**
  - `Int` (checked signed 64-bit arithmetic; overflow aborts evaluation with a spanned diagnostic)
  - `Bool`, `Byte`, `I8`, `I16`, `I32`, `U16`, `U32` (with exact narrow/widen range checks)
  - **String literals** (opaque literal byte slice — no `String::push`/`concat` builders, because `String` wraps `List<Byte>` over `Addr`/`Block` with an invariant, `lib/std/string/string.tersus:15-17`, `lib/std/core/types.tersus:19-31`)
  - Tuples `(T0, T1, ...)`, fixed `Array<T, n>`, and **invariant-free** structs and enums (structs with `invariant [{ ... }]` are rejected in `const` values in Phase 5 so `consteval` never bypasses invariant proofs).
- **Supported statements/expressions:** literals, `let`, local assignment, unary/binary arithmetic & bitwise ops, comparisons, short-circuit `&&`/`||`, `if`/`else`, `match`/`is`/`as`, `while`/`for` loops, struct/enum/tuple/array construction, field/tuple/array index reads & functional updates, calls to same-module `const fn`s, and references to visible `const` / concrete `T::CONST` items.
- **Hard caps:**
  - Step budget: `100_000` evaluation steps per top-level `const` item.
  - Call-stack depth: `128`.
  - Aggregate size: `8_192` words (matching Tersus's inline array frame limit, `LANGUAGE.md:2045`).
  - Cycle detection: active `const`-evaluation stack rejects `const A: Int = B; const B: Int = A;`.

### 6.4 Generic Constants & Cross-Module Export

- **Generic impls & defaults (`C5`):** Because `E0` has no constant evaluator and `Size` has no arithmetic (`codec.tersus:21`), a `const` RHS inside a generic `impl` or a trait default in Phase 5 must be either:
  1. A **closed expression** mentioning no type/size parameters (evaluated once in `F0`), or
  2. A **bare projection** or **size parameter** (`Self::A`, `T::WIRE_LEN`, `n`).
  Arithmetic on generic associated constants (`T::WIRE_LEN + 4`) is explicitly rejected in Phase 5 with a diagnostic noting that `Size` arithmetic is not yet supported.
- **Lowering `Size::SAssoc`:** In generic bodies, `Array<T, C::WIRE_LEN>` carries `Size::SAssoc`. `MirEncode` lowers `C::WIRE_LEN` to a symbolic `Int` constant term and assumes any trait `const` contracts (e.g., `C::WIRE_LEN >= 0`) at function entry; `MirCopies`/`MirMono` resolves `SAssoc` to `Size::SConst` and passes concrete `Int` values via the existing `sizeOperand`/`extras` path (`lib/mir/copies/calls.tersus:378-441`).
- **Cross-module `AstInterface` (`M5`):** Because compilation units see only their *direct* imports' interfaces (`MIR.md:178`), Phase 5 exports **evaluated concrete `ConstVal`s** in `AstInterface` (`ConstEntry { name, ty, val }`), not `const fn` AST bodies. Cross-module `const` values work everywhere; calling an imported `const fn` inside a `const` expression is rejected cleanly until transitive interface closure is added.

---

## 7. Stdlib Migration APIs & Two-Seed Bootstrap Transitions

### 7.1 `Sequence` / `Growable` Split API & `E0` Contract (`H3`)

Today `lib/std/prelude/prelude.tersus:18-43` defines `Sequence<E>` (`size`, `get`, `getRef`, `set`) and `Growable<E>` (`push`), with `impl<T: Clone> Sequence<T> for List<T>` (because `get` clones) and `impl<T> Growable<T> for List<T>` (no `Clone`). Meanwhile:
- `lib/elaborate/elaborate.tersus:166,638` identifies `Sequence`/`Growable` by local name.
- `lib/mir/copies/calls.tersus:236-249` maps `get`/`set`/`push`/`pop`/`first`/`last` by method name to inline `Mir` builtins, and `lib/mir/copies/proofs.tersus:27-35` maps them to `AstPrim`.
- If `List<T>` implemented `Sequence` without `T: Clone`, an inline builtin `get` on an owning element would copy it bitwise (double-free / ownership violation).

**Locked Phase 6 API:**
```tersus
@lang("sequence")
trait Sequence {
    type Elem;
    fn size(self: &Self) -> Int [{ }] [{ affirm return >= 0; }];
    ghost fn atSpec(self: &Self, i: Int) -> Self::Elem [{ affirm i >= 0; affirm i < self.size(); }] [{ }];
    fn getRef(self: &Self, i: Int) -> &Self::Elem from self
        [{ affirm i >= 0; affirm i < self.size(); }]
        [{ affirm *return = self.atSpec(i); }];
    fn set(self: &mut Self, i: Int, x: Self::Elem) -> Int writes(self)
        [{ affirm i >= 0; affirm i < (*self).size(); }]
        [{ affirm (*self).size() = old((*self).size()); affirm (*self).atSpec(i) = x; }];
};

@lang("growable")
trait Growable: Sequence {
    fn push(self: &mut Self, x: Self::Elem) -> Int writes(self) [{ }] [{
        affirm (*self).size() = old((*self).size()) + 1;
        affirm (*self).atSpec(old((*self).size())) = x;
    }];
};

// Free helper for cloning an element out of any Sequence whose Elem is Clone:
fn getClone<S: Sequence>(s: &S, i: Int) -> S::Elem
    where S::Elem: Clone
    [{ affirm i >= 0; affirm i < s.size(); }]
    [{ affirm return = s.atSpec(i); }]
{
    return clone(*s.getRef(i));
};
```

Key properties:
1. `impl<T> Sequence for List<T>`, `impl<T, n> Sequence for Array<T, n>`, `impl<T> Sequence for Box<Array<T>>`, and `impl<T> Growable for List<T>` require **no `Clone` bound**.
2. `ghost fn atSpec` provides the pure logical element read for trait contracts (`MirCopies` proof lowering maps `atSpec` to `AstPrim::Get` on builtin sequences; `atSpec` is erased before runtime, so it can NEVER execute a bitwise copy!).
3. Runtime `getRef` borrows in place (`&get(self, i)`), and free `getClone` (or `get(xs, i)` on concrete `List`/`Array` which remains the builtin/method) clones safely only when `S::Elem: Clone`.
4. `traitStub`'s contract-scanning supertrait heuristic (`lib/elaborate/traits.tersus:381-396`) is deleted once `Growable: Sequence` uses structured supertraits.

### 7.2 `Future` & `Deref` APIs

- **`Future` (Phase 4):**
  ```tersus
  @lang("future")
  trait Future {
      type Output;
      fn poll(self: &mut Self, cx: &mut Context) -> Poll<Self::Output> [{ }] [{ }];
  };
  ```
  `blockOn<F: Future>(f: F) -> F::Output ~`, `pollOnce<F: Future>(f: &mut F, cx: &mut Context) -> Poll<F::Output>`, `Select2<FA: Future, FB: Future>`, `Join2<FA: Future, FB: Future>` (fields `outA: Option<FA::Output>, outB: Option<FB::Output>`), and `MapFut<F, G>` drop redundant output params. `Pending<T>` and `PollFn<T, F>` keep `T` per Section 3.2.
- **`Deref` (Phase 6):**
  Migrates to `trait Deref { type Target; fn deref(self: &Self) -> <current master return>; }` using whichever return convention (`Self::Target` vs `&Self::Target from self`) is live on `master` when Phase 6 lands, avoiding conflict with `tersus-special-casing-removal-master-plan.md`.

### 7.3 Explicit Two-Seed Bootstrap Matrix (`H4`)

Because `T0` compiles the current stdlib while building `T1`, hard-wired roles cannot switch shape in a single seed:

| Role(s) | Phase | Seed 1 (Compiler Prep — Stdlib Unchanged) | Seed 2 (Stdlib Migration — Old Shape Removed) |
|---|---|---|---|
| `Future` (`asyncfn.tersus`, `awaitCall`) | Phase 4 | `preRegisterAsyncFn` routes through `registerImpl`; both `preRegisterAsyncFn` and `awaitCall` detect whether `Future` declares `type Output` (assoc) or 1 positional param (`Future<T>`). Certify `T1 == T2`, pin Seed 1. | Migrate `std::future`, `std::async::*`, `examples/futures.tersus`, and async tests to `trait Future { type Output; }`. Remove positional `Future<T>` fallback. Certify `T1 == T2`, pin Seed 2. |
| `Sequence`, `Growable`, `Deref` | Phase 6 | Replace name checks (`elaborate.tersus:166,638`, `copies/calls.tersus:236-249`, `copies/proofs.tersus:27-35`) with role-keyed checks supporting both old positional and new assoc+`atSpec` shapes; update `derefTarget`/`proofs.tersus:747`/`wire.tersus:124` to support both `Deref<T>` and `Deref::Target`. Certify `T1 == T2`, pin Seed 1. | Migrate `std::prelude`, `std::string`, `std::core::ownership`, `examples/{vec,strings}.tersus`, and corpus tests. Delete `traitStub` heuristic and old positional fallbacks. Certify `T1 == T2`, pin Seed 2. |

---

## 8. Multi-Impl Canonical Identity & Coherence (Phase 7)

### 8.1 Canonical Impl Identity (`C4`)

Replace all `pairKey(traitName, baseType)` lookups with a single canonical impl key:

```
ImplId := (traitDefId: Int, normInputArgs: List<GenericArg<Type>>, selfPattern: Type)
```

Canonical rendered symbol format (used identically across all 7 subsystems):
- Impl method: `<SelfPat as Trait<In1, In2>>::method` (omitting `<...>` when `normInputArgs` is empty, preserving exact existing names for 0-input traits!)
- Impl check wrapper: `Trait<In1, In2> for SelfPat::method`
- Bound call: `<$param T as Trait<In1, In2>>::method` (eliminates `defBoundCallMap` `insertIfAbsent` collisions in `lib/data/defs/defs.tersus:484-495` and `boundAsImpl` overwrites in `traits.tersus:4413-4416` for `T: From<Int> + From<Bool>`)
- Trait stub: `Trait for $Self::method` (still parameterized by the trait's input params `In...`, instantiated at bound call sites)

All seven subsystems adopt `ImplId`:
1. `lib/elaborate/traits.tersus` (`registerImpl`, `checkImpl`, `checkBoundedImpl`, `boundAsImpl`, `resolveAssociated`)
2. `lib/data/defs/defs.tersus` (`DefEntry.traitDef` + canonical name)
3. `AstInterface` (`ImplEntry` carrying `selfPattern`, `inputArgs`, `bounds`, `assocTypes`, `assocConsts`)
4. `lib/mir/link/` (merging impl tables without symbol collision)
5. `lib/mir/copies/` (`resolveBound`, `boundCallOf`, `companionCheckOf`)
6. `lib/elaborate/asyncfn.tersus` (routing through `registerImpl`)
7. `lib/elaborate/wire.tersus` (ownership roles `Copy`/`Drop`/`Clone`/`Deref` are 0-input traits, remaining uniquely keyed by `(roleTraitDef, selfPattern)`).

### 8.2 Head-Indexed Impl Selection & Overlap Check (`M4`)

- Index impls in a `HashMap<(String, String), List<ImplRecord>>` keyed by `(traitName, selfHead)` where `selfHead` is the outer type constructor (`"List"`, `"Array"`, `"Int"`, `"(_,_)"`, struct/enum canonical name, or `"*"` for blanket impls).
- **Selection:** `selectImpl(st, trait, selfTy, partialInputArgs)` probes only `(trait, head(selfTy))` plus `(trait, "*")`, keeping single-impl and concrete lookups O(1) (protecting the <=5% perf budget).
- **Overlap check:** When registering `I1 = impl<P1> Tr<In1> for Self1`, freshen `P1` and check against every existing impl `I2` in the same bucket (and `"*"`): if `(Self1, In1)` unifies with `(Self2, In2)`, reject with `"conflicting implementations of trait Tr<...> for ..."`.

### 8.3 Orphan Rule Extension (`M1`)

Today `orphanImpl` (`lib/elaborate/rewrite.tersus:1278-1299`; `LANGUAGE.md:141`) requires every `impl Trait for Type` to live in either the module defining `Trait` or the module defining `base(Type)`. Combined with Tersus's acyclic module import graph, per-module overlap checks are globally sound: any two potentially overlapping impls must both live in a module that either defines `Trait` or defines `Self`, and one imports the other (or they share a module).

For multi-impl input arguments (`impl From<Local> for Int`), extend the orphan rule with Rust's **fundamental local-type rule**:
- An `impl Trait<In_1, ..., In_k> for SelfTy` is allowed in module `M` iff:
  1. `Trait` is defined in `M`, **or**
  2. `SelfTy` is local to `M` (its head type is defined in `M`), **or**
  3. `SelfTy` is a concrete non-param foreign type (no uncovered type parameters in `SelfTy`) **and** some `In_i` is local to `M`, with no uncovered type parameter appearing before the first local `In_i`.

This admits `impl From<MyType> for Int` and `impl Add<MyVec> for Int` while rejecting `impl<T> From<MyType> for T` (which could collide with a downstream module's `impl From<OtherType> for OtherStruct`), preserving global coherence across acyclic modules.

---

## 9. Phase 0 Exit Criteria Verification

| Exit Criterion | Status | Resolution |
|---|---|---|
| Grammar & disambiguation (`type`, `const`, `const fn`, `where` vs `forall ... where`, `<T as Tr<In>>::Item`) | Resolved (Section 2) | Zero keyword collisions in `lib/`; proof-block delimiter separates `forall ... where` from declaration `where`; structured `supers` replaces `":Name"`. |
| Constrainedness (E0207) & `MirMono` `Int` fallback | Resolved (Section 3) | Formal `covered(ty)` rule for `fn`/`impl`/`struct`; `mono/functions.tersus:371` becomes a hard error; `Pending<T>` and `PollFn<T, F>` documented. |
| Normalization termination, pending vs rigid, `where` stubs, caches, regions | Resolved (Section 4) | Stack cycle check + depth 64; pending `<?v as Tr>::A` obligation queue; `inTrait` excludes `TProj`; stub normalization under `projEqs`; scoped `ensureInstance`/`refCache`; `System` default region on assoc RHS. |
| Complete 8-pass `E0` `TProj`/`SAssoc` audit matrix | Resolved (Section 5) | Every `param`/`p` touchpoint in all 8 `E0` passes verified by `file:line`; no intractable `E0` conflict found — **Option 1B proceeds to Phase 1**. |
| Validated `const` / `const fn` without TCB expansion | Resolved (Section 6) | Generated `$const_init$*` with `ensures return = <F0 value>` validated by `lib/validation/`; closed/bare-projection generic consts; string literals + invariant-free aggregates; value-only cross-module export. |
| `Sequence`/`Growable` split, `Deref` coordination, two-seed transitions | Resolved (Section 7) | `ghost fn atSpec` + runtime `getRef` + free `getClone`; `Deref` aligned with `special-casing-removal`; explicit Seed 1 / Seed 2 plans for `Future`, `Sequence`/`Growable`, and `Deref`. |
| Canonical multi-impl identity & orphan rule | Resolved (Section 8) | Single `(traitDef, normInputArgs, selfPattern)` key across all 7 subsystems; head-indexed selection; concrete-foreign-`Self` + local-input orphan extension. |

**Phase 0 Verdict:** **PASS — proceed to Phase 1 under Option 1B.**

---

## 10. Implementation & Performance Audit Summary (Phase 9)

Phases 1–8 are merged on `master` (including PR #475, PR #487, PR #494, and PR #503 `b8204e25815a`) across parser, elaborator, MIR3/E0 passes, stdlib (`Future`, `Deref`, `DerefMut`, `Sequence`, `Growable`), docs, and corpus suites (`assoc_phase1`, `assoc_phase2`, `assoc_consts`, `phase6_prep`, `multi_impl`, `gat`).

**Matched-hardware performance audit (Phase 7 vs `master`)** (`devvm51335`, 192-CPU Linux x86_64, `TERSUS_VAL_WORKERS=16`, comparing `master` `0fb91ee5` vs Phase 7 rebased onto `0fb91ee5` on identical `perf-v4` base; `fresh_std` clears both `std-cache-*` and `verdicts-*`, `warm_std` clears `verdicts-*` only; Phase 8 GATs landed cleanly under the `perf-v6` CI perf guard at `b8204e25815a`):

| Example | `master` fresh std | Phase 7 fresh std | Δ fresh std | `master` warm std | Phase 7 warm std | Δ warm std | Max RSS Δ |
|---|---|---|---|---|---|---|---|
| `hello.tersus` | 35.46s (1,205 MB) | 35.02s (1,205 MB) | -1.2% | 8.54s (513 MB) | 8.61s (513 MB) | +0.8% | +0.01% |
| `vec.tersus` | 35.27s (1,206 MB) | 34.76s (1,205 MB) | -1.4% | 8.40s (542 MB) | 8.38s (542 MB) | -0.2% | +0.01% |
| `strings.tersus` | 35.99s (1,205 MB) | 35.22s (1,206 MB) | -2.1% | 8.81s (516 MB) | 8.58s (516 MB) | -2.6% | +0.01% |
| `futures.tersus` | 36.78s (1,205 MB) | 35.64s (1,204 MB) | -3.1% | 9.44s (526 MB) | 9.35s (526 MB) | -1.0% | +0.01% |
| `hashmap.tersus` | 36.05s (1,206 MB) | 35.25s (1,205 MB) | -2.2% | 8.83s (515 MB) | 8.83s (518 MB) | 0.0% | +0.60% |

All measured workloads pass well within the ≤5% wall-time and RSS regression gate (max wall delta +0.8%, mean -2.0% fresh std / -0.6% warm std; max RSS delta +0.60%).

## 11. Phase 10: Full Named Lifetime Support

Phase 10 extends Tersus's 2-state `'static` / scoped `'_` lifetime representation to full named lifetime parameters and outlives bounds across AST/codec, parser, elaborator, and MIR passes:

- **Named shared & mutable borrows:** `&'a T` and `&'a mut T` (`Type::TMutRef { inner, lt }`, MIR wire token `lmutref "'a"`), while rejecting `&'static mut T` / `&mut 'static T` and guiding `&mut 'a T` to `&'a mut T`.
- **Outlives bounds & transitivity:** `AstWherePred::LifetimeOutlives` (`'a: 'b`, wire code 265) and `AstWherePred::TypeOutlives` (`T: 'a` / `T: 'static`, wire code 266) parsed inline (`<'a: 'b, T: 'a + Clone>`) and in `where` clauses across functions, structs, enums, traits, trait methods, and impls; cycle-safe transitive checking and fail-closed type-outlives checking with deferred outlives draining.
- **Trait & impl lifetime parameters:** Lifetime parameters on traits (`trait View<'a>`), trait methods (`fn get<'b>`), trait bounds (`T: View<'a>`), default methods, stubs, and impls (`impl<'a> View<'a> for ...`), including cross-module interface export/import.
- **Auto-`from` derivation & borrow-chain tracking:** Functions returning named-lifetime references auto-derive `from` provenance from carrying parameters (including `self` on trait methods); reborrows walk the full dereference chain and bound mutable reborrows by all enclosing lifetimes.
- **Corpus coverage:** `tests/corpus/named_lifetimes.tests` exercises positive and negative cases for named `&'a` / `&'a mut`, multi-lifetime selection, outlives transitivity, `T: 'a` / `T: 'static`, variance & invariance, traits/impls/default methods, reborrow chains, generic struct/enum outlives, and `'static` interior mutability.

## 12. Phase 11: Lending GATs (Borrowing Generic Associated Types)

Phase 11 builds on Phase 10's named lifetimes and outlives bounds to support borrowing Generic Associated Types (`type Item<'a> where Self: 'a;`):

- **Parser (`lib/parser/syntax/syntax.tersus`):** Parses lifetime parameters (with inline outlives bounds `'a: 'b` and `T: 'a`) on trait GAT declarations (`parseTraitTypeItem`), lifetime parameters on impl GAT definitions (`parseImplTypeItem`), and lifetime arguments in type projections (`parseProjectionArgs`, e.g. `Self::Item<'a>`, `Self::Win<'a, Int>`, `<T as LendingIter>::Item<'static>`). Rejects `'static` and `'_` as declared GAT lifetime parameter names.
- **Elaborator (`lib/elaborate/{state,core,out,traits}.tersus`):**
  - Allows borrowed RHS (`&'a T`, `&'a mut T`, `Slice<'a, T>`, `Str<'a>`, borrowed view structs) on associated types/GATs that declare lifetime parameters (or inherit them from their enclosing trait/impl), while rejecting anonymous `'_` lifetimes, undeclared lifetimes, `&'static mut`, and borrowed RHS on plain non-lifetime associated types (`NoRef` preserved).
  - Enforces trait GAT `where` outlives bounds (`where Self: 'a`, `where 'a: 'b`, `where T: 'a`) at projection use sites (`checkGatWhereOutlives`) and verifies impl GAT `where` clauses are no stricter than the trait's.
  - Normalizes lending GAT projections even when GAT arguments contain unresolved `LVar`s (`kind = 43`), supports rigid projection outlives well-formedness (`typeOutlivesGo`), and marks lifetime-carrying projections in `holdsRef` so `fn next<'a>(self: &'a mut Self) -> Option<Self::Item<'a>>` automatically derives `from self`.
  - Emits `lifetime` tokens properly in `out.tersus:typeTokenText` for `Type::TProj`.
- **MIR Passes (`lib/mir/{copies,moves,reachability}/`):** Substitutes `lifetime` projection args in `copies/types.tersus:substituteArg`, renders `lifetime` projection args in `reachability/prune.tersus:typeText`, and tracks lifetime-carrying rigid `proj` values in `moves/base.tersus` (`referenceReach`, `referenceContentsBy`, `refQualsGo`).
- **Corpus coverage:** `tests/corpus/lending_gat.tests` exercises lending iterators (`&'a Int`, `&'a mut Int`), borrowed view GATs (`Str<'a>`, `Slice<'a, T>`, custom `PairView<'a>` / `RefAnd<'a, T>`), multi-parameter lifetime+type GATs, bounded and unbounded generic callers, GAT `where` outlives enforcement (`where Self: 'a`, `where 'a: 'b`), default lending GATs, impl parameter renaming and `where Self: 'a` repetition, implied outlives well-formedness, and negative soundness checks (anonymous `'_`, undeclared lifetime, `&'static mut`, `&'static` interior mutability, stricter impl `where`, aliasing borrow rejection, non-borrowing `NoRef` preservation).

## 13. Phase 12: Proof-Gated Lifetime Rebinding

Phase 12 (PR 1: Phases 12.1–12.3; PR 2: Phases 12.4–12.5) adds proof-gated lifetime outlives assertions, function/trait lifetime preconditions, shared/view and `&'a mut T` exclusivity-token rebinding, and `affirm live(r);` call witnesses — mirroring `x as Enum::Variant` (`RequireVariant`) so a program can assert lifetime bounds that the syntactic borrow checker cannot see on its own **only when the Tersus validator proves them on every reachable path**:

- **Surface syntax (zero new keywords):**
  - `affirm 'a: 'b;` and `affirm T: 'a;` inside function/block scopes (strictly scoped to the enclosing block/branch) and in function/trait-method `requires` preconditions (checked at every call site with caller-instantiated lifetimes/types, exported/imported across modules via `AstInterface`; impl methods cannot add stronger lifetime preconditions than their trait; functions with lifetime preconditions cannot be used as first-class function values; `ensures` postcondition outlives remain rejected).
  - `expr as Type` (`r as &'b Int`, `r as &'b _`, `r as &'b mut Int`, `r as &'b mut _`, `p as PairView<'c, 'd>`, `v as <T as Tr>::Item<'b>`) and single-lifetime shorthand `expr as 'b` (for `&'a T`, `&'a mut T`, or single-lifetime views; rejects multi-lifetime types with a diagnostic asking for the full target type).
  - `affirm live(r);` call/mutation liveness witnesses (defers conservative `MirMoves` loan conflicts on `r` for the immediately following statement/call while requiring `MirEncode` to prove `r` stays live and disjoint from every mutated place via path-sensitive `$lt_keep_if_neq` over symbolic root IDs).
- **Elaborator & Lowering (`lib/elaborate/{state,check,expr,traits,elaborate,lower,lowerbuild,lowerexpr,refs}.tersus`):**
  - Validates target type well-formedness (`checkType`: rejects `&'static mut`, `&'static` interior mutability, and GAT `where` violations), structural type identity modulo lifetimes (`sameTypeIgnoringLifetimes`), covariance for shared/view targets and strict pointee invariance for top-level `&'a mut T` (still rejecting `&mut` inside compound types).
  - Emits zero-cost `ghost validation` notes (`$outlives`, `$ty_outlives`, `$lt_param_idx`, `$rebind_lt`, `$live_ref`) only for functions using lifetime rebinding or calling a callee with lifetime preconditions (the detector walks the checked body, including lowered `MatchPlan`/`MatchPlanExpr`/`WhileLetPlan`/`LetElsePlan` setup, decision binds and tests, arms, binders, `else` blocks, and loop invariants); runtime lowering is zero-cost.
- **MIR Moves (`lib/mir/moves/{base,engine}.tersus`):** On a `$rebind_lt`-preceded assignment, validates source liveness/borrow conflicts and narrows destination loans to validator-backed parameter origins (always preserving `mutBorrowed` parameters). On `$live_ref(r)`, defers only conservative conflicts on `r` for the immediately following borrow/mutation/call so the validator can discharge disjointness.
- **MIR Encode (`lib/mir/encode/{contracts,lifetimes,loops,scalarblocks}.tersus`):** Tracks symbolic lifetime endpoints (`$lt_local_v < $fn_exit <= $lt_end('a) <= $lt_end('static)`), canonical physical ref slots, `inFromLocals`, symbolic root IDs (`rootLocals` preserved across branches via self-certifying `$lt_ite`), path-sensitive `$lt_keep_if_neq` invalidation, and `&'a mut T` exclusivity-token flags (`exclValidLocals`), with zero changes to `lib/validation/` (TCB). One checked decoder (`parseLifetimeProofOp`, shared by `lifetimes` and `contracts`) fails closed when a recognized lifetime op has an argument that does not decode in position, and `$lt_param_idx` fails unless every slot and lifetime endpoint resolves before it marks the parameter valid.
- **Corpus coverage (`tests/corpus/lifetime_rebind.tests`):** Covers block-scoped `affirm 'a: 'b`/`T: 'a`, function/trait/cross-module `requires` preconditions, shared/view/multi-lifetime/lending-GAT rebinding, `&'a mut T` exclusivity-token rebinding, `affirm live(r);` diamond disjointness, rebinds and `affirm 'a: 'b` inside rich `match` statements/expressions, `while let`, and `let ... else`, and adversarial soundness rejections (stack escapes, `from`-laundering, wrong-branch/unguarded/reborrow/param/makedata/readfield `live(r)`, `&'static mut`, `&'static` interior mutability, aliasing `&mut`, impl precondition strengthening / param-swap, forward/template/bound-trait/nested-fn precondition enforcement, and first-class function values).
