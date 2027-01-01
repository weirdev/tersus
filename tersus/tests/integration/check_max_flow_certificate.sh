#!/usr/bin/env bash
# E0b zero-duplication certificate, symbolic-contract, negative-control, and exact step-count suite
# for examples/max_flow.tersus.
set -euo pipefail

# Strict negative-diagnostic matcher:
# Requires ALL FOUR together:
#   1. Fixture file exists and is non-empty (prevents missing-fixture false passes).
#   2. Nonzero exit code from `tersus check`.
#   3. A `Validation failed:` line in output (rejects parse/type/CLI errors).
#   4. That `Validation failed:` line contains BOTH the exact `(in <expected_fn>)`
#      tag AND `Could not prove: <normalized_obligation>` (after whitespace normalization).
normalize_ws() {
    printf '%s' "$1" | tr '\r\n\t' '   ' | sed -E 's/[[:space:]]+/ /g; s/^ //; s/ $//'
}

check_expected_refusal() {
    local compiler_bin="$1"
    local label="$2"
    local expected_fn="$3"
    local expected_obligation="$4"
    local file="$5"
    local output=""
    local rc=0

    if [[ ! -f "$file" || ! -s "$file" ]]; then
        printf 'FAIL [%s]: fixture missing or empty: %s\n' "$label" "$file" >&2
        return 1
    fi

    output=$("$compiler_bin" check "$file" 2>&1) || rc=$?
    if [[ "$rc" -eq 0 ]]; then
        printf 'FAIL [%s]: expected validation refusal in (%s), but check succeeded\n' "$label" "$expected_fn" >&2
        return 1
    fi

    local val_line=""
    val_line=$(printf '%s\n' "$output" | grep -F 'Validation failed:' | head -n 1 || true)
    if [[ -z "$val_line" ]]; then
        printf 'FAIL [%s]: nonzero exit (%d) without "Validation failed:" (parse/type/CLI error):\n%s\n' "$label" "$rc" "$output" >&2
        return 1
    fi

    local fn_tag="(in ${expected_fn})"
    if [[ "$val_line" != *"$fn_tag"* ]]; then
        printf 'FAIL [%s]: expected refusal in %s, got:\n%s\n' "$label" "$fn_tag" "$val_line" >&2
        return 1
    fi

    local norm_line norm_ob expected_phrase
    norm_line=$(normalize_ws "$val_line")
    norm_ob=$(normalize_ws "$expected_obligation")
    expected_phrase="Could not prove: ${norm_ob}"
    if [[ "$norm_line" != *"$expected_phrase"* ]]; then
        printf 'FAIL [%s]: expected normalized obligation [%s] in %s, got:\n%s\n' "$label" "$expected_phrase" "$fn_tag" "$norm_line" >&2
        return 1
    fi

    printf 'PASS [%s]\n' "$label"
}

check_nonempty_selection() {
    local executed="$1"
    local expected="$2"
    if [[ "$executed" -le 0 ]]; then
        printf 'FAIL [selection-guard]: zero cases executed (expected %d)\n' "$expected" >&2
        return 1
    fi
    if [[ "$executed" -ne "$expected" ]]; then
        printf 'FAIL [selection-guard]: executed %d cases, expected %d\n' "$executed" "$expected" >&2
        return 1
    fi
    printf 'PASS [selection-guard: %d/%d cases executed]\n' "$executed" "$expected"
}

if [[ "${TERSUS_E0B_HELPERS_ONLY:-0}" == "1" ]]; then
    return 0 2>/dev/null || exit 0
fi

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
compiler=$(realpath -- "${1:-$repo/tersus}")
cd "$repo"

WORK_TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-max-flow-cert.XXXXXX")
OWNED_CACHE_DIR=""
cleanup() {
    rm -rf -- "$WORK_TMP"
    if [[ -n "$OWNED_CACHE_DIR" ]]; then
        rm -rf -- "$OWNED_CACHE_DIR"
    fi
}
trap cleanup EXIT

# Reuse caller-supplied TERSUS_CACHE_DIR (e.g. CI) when set, or use an isolated cache locally.
if [[ -n "${TERSUS_CACHE_DIR:-}" ]]; then
    mkdir -p -- "$TERSUS_CACHE_DIR"
    TERSUS_CACHE_DIR=$(cd -- "$TERSUS_CACHE_DIR" && pwd)
    export TERSUS_CACHE_DIR
else
    OWNED_CACHE_DIR=$(mktemp -d "${TMPDIR:-/tmp}/tersus-max-flow-cert-cache.XXXXXX")
    export TERSUS_CACHE_DIR="$OWNED_CACHE_DIR"
fi

SRC_FILE="${TERSUS_MAX_FLOW_SRC:-$repo/examples/max_flow.tersus}"
if [[ ! -f "$SRC_FILE" || ! -s "$SRC_FILE" ]]; then
    printf 'missing or empty source file: %s\n' "$SRC_FILE" >&2
    exit 1
fi

MARKER='// --- max_flow top-level runner ---'
marker_count=$(grep -Fxc -- "$MARKER" "$SRC_FILE")
if [[ "$marker_count" -ne 1 ]]; then
    printf 'expected exactly one runner marker in %s, found %s\n' "$SRC_FILE" "$marker_count" >&2
    exit 1
fi

LIB_FILE="$WORK_TMP/max_flow_lib.tersus"
awk -v marker="$MARKER" '$0 == marker { exit } { print }' "$SRC_FILE" > "$LIB_FILE"

CASES_EXECUTED=0
EXPECTED_CASES=10

check_no_assumptions() {
    local label="$1"
    local file="$2"
    local output
    output=$("$compiler" assumptions "$file") || {
        printf 'FAIL [%s]: assumptions command exited non-zero\n' "$label" >&2
        return 1
    }
    if [[ "$output" != "No assumptions" ]]; then
        printf 'FAIL [%s]: expected "No assumptions", got:\n%s\n' "$label" "$output" >&2
        return 1
    fi
    CASES_EXECUTED=$((CASES_EXECUTED + 1))
    printf 'PASS [%s]\n' "$label"
}

run_exact_stdout() {
    local label="$1"
    local expected_file="$2"
    local out_file="$3"
    shift 3
    if ! "$@" > "$out_file"; then
        printf 'FAIL [%s]: command exited non-zero\n' "$label" >&2
        cat "$out_file" >&2 || true
        return 1
    fi
    if ! diff -u "$expected_file" "$out_file"; then
        printf 'FAIL [%s]: stdout mismatch against frozen expectation\n' "$label" >&2
        return 1
    fi
    CASES_EXECUTED=$((CASES_EXECUTED + 1))
    printf 'PASS [%s]\n' "$label"
}

run_refusal_case() {
    local label="$1"
    local fn="$2"
    local ob="$3"
    local file="$4"
    check_expected_refusal "$compiler" "$label" "$fn" "$ob" "$file"
    CASES_EXECUTED=$((CASES_EXECUTED + 1))
}

# ---------------------------------------------------------------------------
# 1. Positive suite: independent symbolic contract consumers covering EVERY
#    exported guarantee of maxFlow, solved, boundForCut, and checkCertificate,
#    plus exact runtime step-count observations (fast == freestanding-checked).
# ---------------------------------------------------------------------------
POS_FILE="$WORK_TMP/positive.tersus"
cat "$LIB_FILE" - > "$POS_FILE" <<'EOF_POS'
// --- Independent contract consumers for checkCertificate, solved, maxFlow, boundForCut ---

fn checkerFacts(g: &Network, c: &Certificate, v: I64) -> I64
    [{ affirm v >= 0; affirm v < g.nodes; affirm v != g.source; affirm v != g.sink; }]
    [{ }]
{
    if checkCertificate(g, c) {
        affirm boundedFlow(g, c.flow);
        affirm endpointPrefix(g, size(g.arcs));
        affirm get(c.sourceSide, g.source) = true;
        affirm get(c.sourceSide, g.sink) = false;
        affirm cutTotals(g, c).ok = true;
        affirm cutTotals(g, c).totals.capacity = c.value;
        affirm cutTotals(g, c).totals.net = c.value;
        affirm c.value = get(cutCapacityPrefixes(g, c.sourceSide), size(g.arcs));
        affirm vertexBalance(g, c.flow, g.source) = c.value;
        affirm vertexBalance(g, c.flow, g.sink) = 0 - c.value;
        if get(c.sourceSide, v) {
            affirm vertexBalance(g, c.flow, v) = 0;
        } else {
            affirm vertexBalance(g, c.flow, v) = 0;
        };
        return c.value;
    };
    return -1;
};

fn solverFacts(g: &Network, v: I64) -> I64
    [{ affirm v >= 0; affirm v < g.nodes; affirm v != g.source; affirm v != g.sink; }]
    [{ }]
{
    match maxFlow(g) {
        Option::None => { return -1; },
        Option::Some { value: res } => {
            c = res.cert;
            affirm res.augmentations >= 0;
            affirm res.augmentations <= g.nodes * size(g.arcs);
            affirm res.steps >= 0;
            affirm c.value >= 0;
            affirm checkCertificate(g, c) = true;
            affirm boundedFlow(g, c.flow);
            affirm endpointPrefix(g, size(g.arcs));
            affirm size(c.sourceSide) = g.nodes;
            affirm get(c.sourceSide, g.source) = true;
            affirm get(c.sourceSide, g.sink) = false;
            affirm cutTotals(g, c).ok = true;
            affirm cutTotals(g, c).totals.capacity = c.value;
            affirm cutTotals(g, c).totals.net = c.value;
            affirm c.value = get(cutCapacityPrefixes(g, c.sourceSide), size(g.arcs));
            affirm vertexBalance(g, c.flow, g.source) = c.value;
            affirm vertexBalance(g, c.flow, g.sink) = 0 - c.value;
            if get(c.sourceSide, v) {
                affirm vertexBalance(g, c.flow, v) = 0;
            } else {
                affirm vertexBalance(g, c.flow, v) = 0;
            };
            return c.value;
        },
    };
};

// Completeness forms (all 3 exported positive completeness clauses of maxFlow:10038-10040)
fn consumeCompletenessValidEndpoints(g: &Network) -> I64
    [{ affirm validEndpoints(g) = true; }]
    [{ affirm return >= 0; }]
{
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.augmentations;
    };
    affirm out is Option::None;
    affirm validEndpoints(g) = false;
    affirm validEndpoints(g) = true;
    return 0;
};

fn consumeCompletenessBadEndpointCount(g: &Network) -> I64
    [{ affirm badEndpointCount(g) = 0; }]
    [{ affirm return >= 0; }]
{
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.augmentations;
    };
    affirm out is Option::None;
    ghost v = badEndpointCount(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};

fn consumeCompletenessBadEndpointScalar(g: &Network) -> I64
    [{ affirm badEndpointScalar(g) = 0; }]
    [{ affirm return >= 0; }]
{
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.augmentations;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};

// None contrapositives (all 3 exported None-implication clauses of maxFlow:10041-10043)
fn consumeNoneValidEndpointsFalse(g: &Network) -> I64
    [{ }]
    [{ }]
{
    out = maxFlow(g);
    if out is Option::None {
        affirm validEndpoints(g) = false;
        return -1;
    };
    return 0;
};

fn consumeNoneBadEndpointCountPos(g: &Network) -> I64
    [{ }]
    [{ }]
{
    out = maxFlow(g);
    if out is Option::None {
        affirm badEndpointCount(g) >= 1;
        return -1;
    };
    return 0;
};

fn consumeNoneBadEndpointScalarPos(g: &Network) -> I64
    [{ }]
    [{ }]
{
    out = maxFlow(g);
    if out is Option::None {
        affirm badEndpointScalar(g) >= 1;
        return -1;
    };
    return 0;
};

fn solverCompletenessFromPred(g: &Network) -> I64
    [{ affirm endpointPrefix(g, size(g.arcs)); }]
    [{ affirm return >= 0; affirm return <= g.nodes * size(g.arcs); }]
{
    ghost epZero = endpointPrefixToCount(g);
    out = maxFlow(g);
    if out is Option::Some {
        res = (out as Option::Some).value;
        affirm res.augmentations >= 0;
        affirm res.augmentations <= g.nodes * size(g.arcs);
        return res.augmentations;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};

fn solverCompletenessFromCheck(g: &Network) -> I64
    [{ }]
    [{ affirm return >= -1; affirm return <= g.nodes * size(g.arcs); }]
{
    if validEndpoints(g) {
        return solverCompletenessFromPred(g);
    };
    return -1;
};

// Augmentation and step-count bounds (maxFlow:10044-10048)
fn consumeAugBounds(g: &Network) -> I64
    [{ }]
    [{ affirm return >= -1; affirm return <= g.nodes * size(g.arcs); }]
{
    match maxFlow(g) {
        Option::None => { return -1; },
        Option::Some { value: res } => {
            affirm res.augmentations >= 0;
            affirm res.augmentations <= g.nodes * size(g.arcs);
            return res.augmentations;
        },
    };
};

fn consumeStepsNonNeg(g: &Network) -> I64
    [{ }]
    [{ affirm return >= -1; }]
{
    match maxFlow(g) {
        Option::None => { return -1; },
        Option::Some { value: res } => {
            affirm res.steps >= 0;
            return res.steps;
        },
    };
};

fn solverStepBoundGeneral(g: &Network) -> I64
    [{ affirm endpointPrefix(g, size(g.arcs)); }]
    [{ affirm return >= 0;
       affirm return <= 6 * ((g.nodes * size(g.arcs)) * (g.nodes + size(g.arcs))) + 12 * (g.nodes + size(g.arcs)); }]
{
    ghost epZero = endpointPrefixToCount(g);
    out = maxFlow(g);
    if out is Option::Some {
        res = (out as Option::Some).value;
        affirm res.steps >= 0;
        affirm res.steps <= 6 * ((g.nodes * size(g.arcs)) * (g.nodes + size(g.arcs))) + 12 * (g.nodes + size(g.arcs));
        return res.steps;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};

fn solverStepBoundDense(g: &Network) -> I64
    [{ affirm endpointPrefix(g, size(g.arcs));
       affirm size(g.arcs) >= g.nodes; }]
    [{ affirm return >= 0;
       affirm return <= 12 * ((g.nodes * size(g.arcs)) * size(g.arcs)) + 24 * size(g.arcs); }]
{
    ghost epZero = endpointPrefixToCount(g);
    out = maxFlow(g);
    if out is Option::Some {
        res = (out as Option::Some).value;
        affirm res.steps >= 0;
        affirm res.steps <= 12 * ((g.nodes * size(g.arcs)) * size(g.arcs)) + 24 * size(g.arcs);
        return res.steps;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};

// Arbitrary feasible flow & arbitrary valid cut optimality via boundForCut:10575-10583
fn checkerBounds(g: &Network, c: &Certificate, otherFlow: &List<I64>, otherSide: &List<Bool>) -> I64
    [{ affirm boundedFlow(g, otherFlow); affirm conserved(g, otherFlow, otherSide); affirm validCut(g, otherSide); }]
    [{ }]
{
    if checkCertificate(g, c) {
        affirm boundedFlow(g, c.flow);
        affirm endpointPrefix(g, size(g.arcs));
        affirm cutTotals(g, c).ok = true;
        affirm cutTotals(g, c).totals.capacity = c.value;
        affirm c.value = get(cutCapacityPrefixes(g, c.sourceSide), size(g.arcs));
        affirm vertexBalance(g, c.flow, g.source) = c.value;
        ghost maximum = boundForCut(g, otherFlow, c.sourceSide, otherSide);
        ghost minimum = boundForCut(g, c.flow, otherSide, c.sourceSide);
        affirm vertexBalance(g, otherFlow, g.source) <= c.value;
        affirm c.value <= get(cutCapacityPrefixes(g, otherSide), size(g.arcs));
        ghost identity = netIsSource(g, c.flow, otherSide, c.sourceSide);
        affirm vertexBalance(g, c.flow, g.source) = get(cutNetPrefixes(g, otherSide, c.flow), size(g.arcs));
    };
    return 0;
};

fn solverBounds(g: &Network, otherFlow: &List<I64>, otherSide: &List<Bool>) -> I64
    [{ affirm boundedFlow(g, otherFlow); affirm conserved(g, otherFlow, otherSide); affirm validCut(g, otherSide); }]
    [{ }]
{
    match maxFlow(g) {
        Option::None => { return -1; },
        Option::Some { value: res } => {
            c = res.cert;
            affirm boundedFlow(g, c.flow);
            affirm endpointPrefix(g, size(g.arcs));
            affirm cutTotals(g, c).ok = true;
            affirm cutTotals(g, c).totals.capacity = c.value;
            affirm c.value = get(cutCapacityPrefixes(g, c.sourceSide), size(g.arcs));
            affirm vertexBalance(g, c.flow, g.source) = c.value;
            ghost maximum = boundForCut(g, otherFlow, c.sourceSide, otherSide);
            ghost minimum = boundForCut(g, c.flow, otherSide, c.sourceSide);
            affirm vertexBalance(g, otherFlow, g.source) <= c.value;
            affirm c.value <= get(cutCapacityPrefixes(g, otherSide), size(g.arcs));
            return c.value;
        },
    };
};

// --- Runtime fixtures & exact step-count observations ---

fn checkExactGraph(label: &String, g: &Network, wantVal: I64, wantAug: I64, wantSteps: I64) -> I64 {
    match maxFlow(g) {
        Option::None => {
            wrote = "EXACT FAIL {}: got None\n".format(label).print();
            return 1;
        },
        Option::Some { value: r } => {
            ok = checkCertificate(g, &r.cert);
            okInt = if ok { 1 } else { 0 };
            wrote = "exact {}: V={} E={} value={} aug={} steps={} cert_ok={}\n".format(
                label, g.nodes, size(&g.arcs), r.cert.value, r.augmentations, r.steps, okInt
            ).print();
            if !ok { return 2; };
            if r.cert.value != wantVal { return 3; };
            if r.augmentations != wantAug { return 4; };
            if r.steps != wantSteps { return 5; };
            return 0;
        },
    };
};

fn verifyExactStepCounts() -> I64 {
    let noArcs: List<Arc> = [];
    empty = Network { nodes: 2, source: 0, sink: 1, arcs: noArcs };

    disconnected = Network { nodes: 3, source: 0, sink: 2, arcs: [
        Arc { tail: 0, head: 1, capacity: 1000000 },
        Arc { tail: 1, head: 2, capacity: 0 },
    ] };

    reverseEdge = Network { nodes: 6, source: 0, sink: 5, arcs: [
        Arc { tail: 0, head: 1, capacity: 1 },
        Arc { tail: 0, head: 2, capacity: 1 },
        Arc { tail: 1, head: 3, capacity: 1 },
        Arc { tail: 1, head: 4, capacity: 1 },
        Arc { tail: 2, head: 3, capacity: 1 },
        Arc { tail: 3, head: 5, capacity: 1 },
        Arc { tail: 4, head: 5, capacity: 1 },
    ] };

    dense = Network { nodes: 4, source: 0, sink: 3, arcs: [
        Arc { tail: 0, head: 1, capacity: 3 },
        Arc { tail: 0, head: 2, capacity: 3 },
        Arc { tail: 1, head: 2, capacity: 2 },
        Arc { tail: 2, head: 1, capacity: 2 },
        Arc { tail: 1, head: 3, capacity: 3 },
        Arc { tail: 2, head: 3, capacity: 3 },
        Arc { tail: 0, head: 3, capacity: 1 },
        Arc { tail: 3, head: 0, capacity: 1 },
    ] };

    // Concrete counterexample for Category 2 (genuinely false steps <= 0 claim):
    // valid 2-vertex, 0-arc graph takes strictly positive runtime work (steps = 16 > 0).
    l1 = String::fromStr("empty");
    l2 = String::fromStr("disconnected");
    l3 = String::fromStr("reverse-edge");
    l4 = String::fromStr("dense");
    if checkExactGraph(&l1, &empty, 0, 0, 16) != 0 { return 31; };
    if checkExactGraph(&l2, &disconnected, 0, 0, 45) != 0 { return 32; };
    if checkExactGraph(&l3, &reverseEdge, 2, 2, 191) != 0 { return 33; };
    if checkExactGraph(&l4, &dense, 7, 3, 203) != 0 { return 34; };
    return 0;
};

fn compareIndependentFixtures() -> I64 {
    g = Network { nodes: 2, source: 0, sink: 1, arcs: [
        Arc { tail: 0, head: 1, capacity: 5 },
        Arc { tail: 1, head: 0, capacity: 5 },
    ] };
    candidate = Certificate { flow: [5, 0], sourceSide: [true, false], value: 5 };
    competitor = [4, 3];
    if !validArcFlows(&g, &competitor) { return 8; };
    if !checkCertificate(&g, &candidate) || vertexBalance(&g, &competitor, 0) != 1 { return 1; };

    series = Network { nodes: 3, source: 0, sink: 2, arcs: [
        Arc { tail: 0, head: 1, capacity: 3 },
        Arc { tail: 1, head: 0, capacity: 3 },
        Arc { tail: 1, head: 2, capacity: 1 },
    ] };
    winner = Certificate { flow: [1, 0, 1], sourceSide: [true, true, false], value: 1 };
    challenger = [3, 2, 1];
    if !validEndpoints(&series) || !validArcFlows(&series, &challenger) { return 4; };
    if !checkCertificate(&series, &winner) || vertexBalance(&series, &challenger, 0) != 1 { return 2; };
    if vertexBalance(&series, &challenger, 1) != 0 || vertexBalance(&series, &challenger, 2) != -1 { return 3; };
    otherSide = [true, false, false];
    otherTotals = sumCut(&series, &otherSide, &challenger);
    if otherTotals.net != 1 || otherTotals.capacity != 3 { return 5; };
    if !hasValue(&series, 1) { return 6; };
    if checkerFacts(&series, &winner, 1) != 1 || solverFacts(&series, 1) != 1 { return 7; };
    if solverCompletenessFromCheck(&series) < 0 || solverCompletenessFromPred(&series) > 9 { return 9; };
    if solverStepBoundGeneral(&series) <= 0 || solverStepBoundDense(&series) <= 0 { return 10; };
    if consumeCompletenessValidEndpoints(&series) < 0 { return 41; };
    if consumeNoneValidEndpointsFalse(&series) != 0 { return 42; };
    if consumeNoneBadEndpointCountPos(&series) != 0 { return 43; };
    if consumeNoneBadEndpointScalarPos(&series) != 0 { return 44; };
    if consumeAugBounds(&series) < 0 || consumeStepsNonNeg(&series) <= 0 { return 45; };
    return 0;
};

fn rejectMalformedFixtures() -> I64 {
    g = Network { nodes: 3, source: 0, sink: 2, arcs: [
        Arc { tail: 0, head: 1, capacity: 3 },
        Arc { tail: 1, head: 2, capacity: 1 },
    ] };
    tight = Certificate { flow: [1, 1], sourceSide: [true, true, false], value: 1 };
    if !checkCertificate(&g, &tight) { return 10; };
    loose = Certificate { flow: [1, 1], sourceSide: [true, false, false], value: 1 };
    if checkCertificate(&g, &loose) { return 11; };
    short = Certificate { flow: [1, 1], sourceSide: [true, false], value: 1 };
    if checkCertificate(&g, &short) { return 12; };
    negative = Certificate { flow: [-1, 0], sourceSide: [true, true, false], value: 0 };
    if checkCertificate(&g, &negative) { return 13; };
    extreme = Certificate { flow: [9223372036854775807, 0], sourceSide: [true, true, false], value: 0 };
    if checkCertificate(&g, &extreme) { return 14; };
    invalid = Network { nodes: 2, source: 0, sink: 1, arcs: [Arc { tail: 0, head: 2, capacity: 0 }] };
    zero = Certificate { flow: [0], sourceSide: [true, false], value: 0 };
    if checkCertificate(&invalid, &zero) { return 15; };
    if maxFlow(&invalid) is Option::Some { return 16; };
    if consumeNoneValidEndpointsFalse(&invalid) != -1 { return 17; };
    if consumeNoneBadEndpointCountPos(&invalid) != -1 { return 18; };
    if consumeNoneBadEndpointScalarPos(&invalid) != -1 { return 19; };
    return 0;
};

fn checkCapacityLimit() -> Bool {
    let arcs: List<Arc> = [];
    for i in 0..256 [{ affirm size(arcs) = i; }] {
        arcs.push(Arc { tail: 0, head: 1, capacity: 1000000 });
    };
    g = Network { nodes: 2, source: 0, sink: 1, arcs: arcs };
    return hasValue(&g, 256000000);
};

fn checkSmallCuts() -> Bool {
    for mask in 0..64 {
        su = mask % 2;
        st = (mask / 2) % 2;
        us = (mask / 4) % 2;
        ut = (mask / 8) % 2;
        ts = (mask / 16) % 2;
        tu = (mask / 32) % 2;
        g = Network { nodes: 3, source: 0, sink: 2, arcs: [
            Arc { tail: 0, head: 1, capacity: su },
            Arc { tail: 0, head: 2, capacity: st },
            Arc { tail: 1, head: 0, capacity: us },
            Arc { tail: 1, head: 2, capacity: ut },
            Arc { tail: 2, head: 0, capacity: ts },
            Arc { tail: 2, head: 1, capacity: tu },
        ] };
        withoutMiddle = su + st;
        withMiddle = st + ut;
        least = if withoutMiddle <= withMiddle { withoutMiddle } else { withMiddle };
        if !hasValue(&g, least) { return false; };
    };
    return true;
};

exact = verifyExactStepCounts();
if exact != 0 { return exact; };
comp = compareIndependentFixtures();
if comp != 0 { return comp; };
bad = rejectMalformedFixtures();
if bad != 0 { return bad; };
if !checkCapacityLimit() { return 20; };
if !checkSmallCuts() { return 21; };
return 0;
EOF_POS

EXPECT_POS="$WORK_TMP/expected_pos.txt"
cat > "$EXPECT_POS" <<'EOF_EXP'
exact empty: V=2 E=0 value=0 aug=0 steps=16 cert_ok=1
exact disconnected: V=3 E=2 value=0 aug=0 steps=45 cert_ok=1
exact reverse-edge: V=6 E=7 value=2 aug=2 steps=191 cert_ok=1
exact dense: V=4 E=8 value=7 aug=3 steps=203 cert_ok=1
0
EOF_EXP

EXPECT_EXAMPLE="$WORK_TMP/expected_example.txt"
cat > "$EXPECT_EXAMPLE" <<'EOF_EX'
max flow = 2, min cut = 2
reverse edge, tampered certificates, and edge cases: OK
0
EOF_EX

check_no_assumptions "examples/max_flow.tersus assumptions" "$SRC_FILE"
check_no_assumptions "positive harness assumptions" "$POS_FILE"
# Run fast positive suite first to populate shared LIB_FILE verdicts in TERSUS_CACHE_DIR.
run_exact_stdout "positive symbolic, certificate & exact step-count fixtures (fast)" "$EXPECT_POS" "$WORK_TMP/pos_fast.out" "$compiler" run "$POS_FILE"
# Run examples/max_flow.tersus itself using the already-warmed LIB_FILE verdicts (replaces the duplicate 11k-line corpus entry).
run_exact_stdout "examples/max_flow.tersus top-level runner (fast)" "$EXPECT_EXAMPLE" "$WORK_TMP/example_fast.out" "$compiler" run "$SRC_FILE"

# ---------------------------------------------------------------------------
# 2. Category 1 — Contract-strength negative controls (what callers can derive)
# ---------------------------------------------------------------------------

# 2a. Tighter O(V*E) - 1 augmentation bound
NEG1_FILE="$WORK_TMP/neg_tighter_aug.tersus"
cat "$LIB_FILE" - > "$NEG1_FILE" <<'EOF_NEG1'
fn badTighterBound(g: &Network) -> I64
    [{ affirm endpointPrefix(g, size(g.arcs)); }]
    [{ affirm return <= g.nodes * size(g.arcs) - 1; }]
{
    ghost epZero = endpointPrefixToCount(g);
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.augmentations;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};
return 0;
EOF_NEG1

# 2b. Completeness without endpoint precondition
NEG2_FILE="$WORK_TMP/neg_unchecked_completeness.tersus"
cat "$LIB_FILE" - > "$NEG2_FILE" <<'EOF_NEG2'
fn badUncheckedCompleteness(g: &Network) -> I64
    [{ }]
    [{ affirm return >= 0; }]
{
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.augmentations;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    return 0;
};
return 0;
EOF_NEG2

# 2c. Tighter general O(V*E*(V+E)) + 12*(V+E) - 1 step bound
# NOTE: Explicitly a CONTRACT-STRENGTH test, NOT a mathematically false claim:
# proveSolveDoneStep:9849-9869 proves an additive term <= 8V + 11E + 1 against
# the public 12(V+E), leaving >= 4V + E - 1 slack; callers lack that stronger fact.
NEG3_FILE="$WORK_TMP/neg_tighter_step_general.tersus"
cat "$LIB_FILE" - > "$NEG3_FILE" <<'EOF_NEG3'
fn badTighterStepBound(g: &Network) -> I64
    [{ affirm endpointPrefix(g, size(g.arcs)); }]
    [{ affirm return <= 6 * ((g.nodes * size(g.arcs)) * (g.nodes + size(g.arcs))) + 12 * (g.nodes + size(g.arcs)) - 1; }]
{
    ghost epZero = endpointPrefixToCount(g);
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.steps;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};
return 0;
EOF_NEG3

# 2d. Dense O(V*E^2) step bound without E >= V hypothesis
NEG4_FILE="$WORK_TMP/neg_dense_without_hyp.tersus"
cat "$LIB_FILE" - > "$NEG4_FILE" <<'EOF_NEG4'
fn badDenseStepBoundWithoutHypothesis(g: &Network) -> I64
    [{ affirm endpointPrefix(g, size(g.arcs)); }]
    [{ affirm return <= 12 * ((g.nodes * size(g.arcs)) * size(g.arcs)) + 24 * size(g.arcs); }]
{
    ghost epZero = endpointPrefixToCount(g);
    out = maxFlow(g);
    if out is Option::Some {
        return (out as Option::Some).value.steps;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(g);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};
return 0;
EOF_NEG4

# ---------------------------------------------------------------------------
# 3. Category 2 — Genuinely false theorem control (mathematically false)
#    Valid 2-vertex, 0-arc empty graph has
#    verified native counterexample steps = 16 > 0 (asserted above).
#    Claiming res.steps <= 0 on that valid graph is mathematically false.
# ---------------------------------------------------------------------------
NEG5_FILE="$WORK_TMP/neg_false_zero_steps_empty.tersus"
cat "$LIB_FILE" - > "$NEG5_FILE" <<'EOF_NEG5'
fn badZeroStepsOnEmpty() -> I64
    [{ }]
    [{ }]
{
    let noArcs: List<Arc> = [];
    empty = Network { nodes: 2, source: 0, sink: 1, arcs: noArcs };
    affirm endpointPrefix(empty, size(empty.arcs));
    ghost epZero = endpointPrefixToCount(&empty);
    out = maxFlow(&empty);
    if out is Option::Some {
        res = (out as Option::Some).value;
        // Genuinely false claim: concrete native run takes 16 steps > 0!
        affirm res.steps <= 0;
        return res.steps;
    };
    affirm out is Option::None;
    ghost v = badEndpointScalar(&empty);
    affirm v = 0;
    affirm v >= 1;
    affirm v - v >= 1;
    return 0;
};
return 0;
EOF_NEG5

# Run the remaining 6 independent checks in 2-way parallel pairs (1 worker each to stay
# within a 2-core CI lane budget) now that LIB_FILE verdicts are warmed in TERSUS_CACHE_DIR.
(
    TERSUS_VAL_WORKERS=1 run_exact_stdout \
        "positive symbolic, certificate & exact step-count fixtures (freestanding-checked)" \
        "$EXPECT_POS" "$WORK_TMP/pos_checked.out" "$compiler" --freestanding-checked run "$POS_FILE"
) > "$WORK_TMP/log_pos_checked" 2>&1 &
p1=$!
(
    TERSUS_VAL_WORKERS=1 check_expected_refusal "$compiler" \
        "category-1 contract-strength: tighter augmentation bound rejected" \
        "badTighterBound" \
        "return <= g.nodes * size(g.arcs) - 1" \
        "$NEG1_FILE"
) > "$WORK_TMP/log_neg1" 2>&1 &
p2=$!
rc1=0; rc2=0
wait "$p1" || rc1=$?
wait "$p2" || rc2=$?
cat "$WORK_TMP/log_pos_checked"
if [[ "$rc1" -ne 0 ]]; then cat "$WORK_TMP/log_neg1"; exit "$rc1"; fi
CASES_EXECUTED=$((CASES_EXECUTED + 1))
if ! diff -u "$WORK_TMP/pos_fast.out" "$WORK_TMP/pos_checked.out"; then
    printf 'FAIL [fast vs freestanding-checked parity]: outputs diverged\n' >&2
    exit 1
fi
printf 'PASS [fast == freestanding-checked exact parity]\n'
cat "$WORK_TMP/log_neg1"
if [[ "$rc2" -ne 0 ]]; then exit "$rc2"; fi
CASES_EXECUTED=$((CASES_EXECUTED + 1))

(
    TERSUS_VAL_WORKERS=1 check_expected_refusal "$compiler" \
        "category-1 contract-strength: completeness without endpoint precondition rejected" \
        "badUncheckedCompleteness" \
        "v = 0" \
        "$NEG2_FILE"
) > "$WORK_TMP/log_neg2" 2>&1 &
p1=$!
(
    TERSUS_VAL_WORKERS=1 check_expected_refusal "$compiler" \
        "category-1 contract-strength (not mathematically false): tighter general step bound rejected" \
        "badTighterStepBound" \
        "return <= 6 * (g.nodes * size(g.arcs) * (g.nodes + size(g.arcs))) + 12 * (g.nodes + size(g.arcs)) - 1" \
        "$NEG3_FILE"
) > "$WORK_TMP/log_neg3" 2>&1 &
p2=$!
rc1=0; rc2=0
wait "$p1" || rc1=$?
wait "$p2" || rc2=$?
cat "$WORK_TMP/log_neg2"
cat "$WORK_TMP/log_neg3"
if [[ "$rc1" -ne 0 ]]; then exit "$rc1"; fi
if [[ "$rc2" -ne 0 ]]; then exit "$rc2"; fi
CASES_EXECUTED=$((CASES_EXECUTED + 2))

(
    TERSUS_VAL_WORKERS=1 check_expected_refusal "$compiler" \
        "category-1 contract-strength: dense O(V*E^2) step bound without E >= V hypothesis rejected" \
        "badDenseStepBoundWithoutHypothesis" \
        "return <= 12 * (g.nodes * size(g.arcs) * size(g.arcs)) + 24 * size(g.arcs)" \
        "$NEG4_FILE"
) > "$WORK_TMP/log_neg4" 2>&1 &
p1=$!
(
    TERSUS_VAL_WORKERS=1 check_expected_refusal "$compiler" \
        "category-2 genuinely false theorem: steps <= 0 on 2-vertex 0-arc empty graph rejected (native counterexample steps=16)" \
        "badZeroStepsOnEmpty" \
        "res.steps <= 0" \
        "$NEG5_FILE"
) > "$WORK_TMP/log_neg5" 2>&1 &
p2=$!
rc1=0; rc2=0
wait "$p1" || rc1=$?
wait "$p2" || rc2=$?
cat "$WORK_TMP/log_neg4"
cat "$WORK_TMP/log_neg5"
if [[ "$rc1" -ne 0 ]]; then exit "$rc1"; fi
if [[ "$rc2" -ne 0 ]]; then exit "$rc2"; fi
CASES_EXECUTED=$((CASES_EXECUTED + 2))

check_nonempty_selection "$CASES_EXECUTED" "$EXPECTED_CASES"
printf 'max_flow E0b certificate integration suite: ALL PASSED\n'
