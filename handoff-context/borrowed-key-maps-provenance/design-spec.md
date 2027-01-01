# Tersus checked borrow contracts

**Invariant format:** tenx/v1

**Spec ID:** tersus-checked-borrow-contracts

Approved scope: Dec 28, 2026 checked-borrow redesign.

## Why

On `fc9e77415a91`, a checked native `HashMap<Str<'a>, Stats>` loop passes when it reads `Stats` through `valueRefAt` and replaces it through `setValueAt`. The same loop fails move checking when it updates fields through `valueMutAt`; the `String`-key control passes. Both `entry().andModify(...).orInsert*()` and an explicit occupied/vacant match fail for scoped keys. The owned-key `andModify` implicit-copy error is a separate issue. Neither this design nor the existing setter is a measured full-1BRC performance result.

## Design

Represent three facts separately: the place(s) a returned reference may access, the owner loan(s) it keeps active, and the lifetime dependencies it carries. A returned `&mut Stats` writes the stats slot; it still keeps the map exclusively borrowed, and it does not release the map’s borrow of station bytes. If `V` is a reference-bearing value, the dependencies and permissions of those references remain tracked separately from access to the `V` slot. Returning a reference never creates authority or extends a lifetime.

Check the contract at definition time and consume a checked contract at the call. For a direct return, begin by inferring a receiver-storage projection and validating it on all reachable return paths. An interface should be able to state that provenance abstractly without exposing private field names. Keep any exact implementation path internal; use the abstract receiver loan and conservative proof invalidation where the caller cannot know that path. Reuse `from`, named lifetimes, and checked through-source metadata where their semantics suffice. Existing `from self` alone does not promise that no stored reference is followed. Missing, ambiguous, or unsupported provenance keeps the old conservative behavior. Unknown metadata cannot grant precision.

A standalone projector recognizer would be smaller, but it would not fix the call boundary for loan-carrying results. A wholesale Rust-style checker rewrite would unnecessarily change unrelated rules. Use direct projectors as the first case of the separated model, then extend it to loan-carrying results. There is no map-name special case.

## Non-goals

No simultaneous disjoint map-entry loans, arbitrary stores of references through caller-owned arguments, raw-pointer provenance redesign, validator invariant relaxation, `andModify` implicit-copy fix, or changes to benchmark splitting/reused buffers. Start without new syntax; if existing declarations cannot carry a needed contract, bring the smallest extension back for design review. No `Clone` or `NoRef` bound added to make this accept the test. No trusted assumptions or lifetime erasure.

## Requirements

### REQ-001: Separate facts without changing acceptance first

**Applies when:** Migrating existing `MirMoves` state, transfer functions, and call handling.

**Obligation:** The initial migration MUST distinguish access targets, exclusivity loans, and lifetime dependencies without changing which programs it accepts.

**Acceptance criteria:** Existing accepted cases and rejection cases retain their verdicts across local accesses, reborrows, moves/drops, calls, branches, and loop backedges.

**Verification needs:** Base/head reference-suite comparison, full corpus, and review of all affected state operations and access consumers.

### REQ-002: Check direct returns across a module boundary

**Applies when:** A supported direct-reference return has verified storage provenance and a caller sees only the exported contract.

**Obligation:** The caller MUST be able to use the returned `&mut` without a spurious write conflict with unrelated loans carried by the receiver.

**Acceptance criteria:** The scoped-key map loop updates all four stats fields through `valueMutAt`; the two station totals are `(4,10,20,3)` and `(8,8,8,1)`. The owned-key control and a cross-module borrowed-sibling projector also run. The call does not depend on private field layout or body availability.

**Verification needs:** Native runs, split-module control, and inspection of contract verification, linking, and call transfer.

### REQ-003: Preserve safety and fail closed

**Applies when:** A result is live, carries nested references, or has unknown or mixed provenance.

**Obligation:** The checker MUST preserve exclusivity and lifetime/escape checks, fall back conservatively when provenance is unsupported, and retain independent validator invariant checks.

**Acceptance criteria:** Live loans still block map growth, removal, movement and overlapping loans; backing storage cannot be consumed too early; nested values cannot escape their referents; stored-reference and mixed-origin returns cannot claim receiver-storage-only authority; mutation of an invariant-constrained key remains rejected.

**Verification needs:** Negative corpus and cross-module tests, including forged or absent contract metadata at applicable compiler boundaries; native checked controls and adversarial review.

### REQ-004: Extend checked contracts to supported loan carriers

**Applies when:** A call returns a supported `Option<&mut V>` or `MapEntry` result, including generic, trait, or indirect calls once that boundary is modeled.

**Obligation:** Result arms MUST carry only their own declared loans and dependencies; checked substitutions and dispatch MUST NOT widen authority. Unsupported cases remain conservative.

**Acceptance criteria:** Optional hit/miss and scoped-key occupied/vacant controls validate with safe value updates; an active result prevents conflicting receiver access; wrong-variant and escaping cases are rejected. Generic, trait and indirect controls agree with their checked interface or fall back conservatively. Fixing the unrelated `andModify` implicit copy is not a completion gate.

**Verification needs:** Native controls and check-fail tests for each supported carrier and boundary, separate from any pending `andModify` change.
