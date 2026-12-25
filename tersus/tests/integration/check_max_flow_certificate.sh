#!/usr/bin/env bash
# Zero-duplication certificate, symbolic-contract, and negative-control suite for examples/max_flow.tersus.
set -euo pipefail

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

SRC_FILE="$repo/examples/max_flow.tersus"
MARKER='// --- max_flow top-level runner ---'
marker_count=$(grep -Fxc -- "$MARKER" "$SRC_FILE")
if [[ "$marker_count" -ne 1 ]]; then
    printf 'expected exactly one runner marker in %s, found %s\n' "$SRC_FILE" "$marker_count" >&2
    exit 1
fi

LIB_FILE="$WORK_TMP/max_flow_lib.tersus"
awk -v marker="$MARKER" '$0 == marker { exit } { print }' "$SRC_FILE" > "$LIB_FILE"

run_exact_zero() {
    local label="$1"
    shift
    local output
    output=$("$@") || {
        printf 'FAIL [%s]: command exited non-zero\n' "$label" >&2
        return 1
    }
    if [[ "$output" != "0" ]]; then
        printf 'FAIL [%s]: expected exact stdout "0", got:\n%s\n' "$label" "$output" >&2
        return 1
    fi
    printf 'PASS [%s]\n' "$label"
}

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
    printf 'PASS [%s]\n' "$label"
}

check_fail_contains() {
    local label="$1"
    local expected="$2"
    local file="$3"
    local output=""
    local rc=0
    output=$("$compiler" check "$file" 2>&1) || rc=$?
    if [[ "$rc" -eq 0 ]]; then
        printf 'FAIL [%s]: expected validation failure, but check succeeded\n' "$label" >&2
        return 1
    fi
    if [[ "$output" != *"$expected"* ]]; then
        printf 'FAIL [%s]: expected error containing [%s], got:\n%s\n' "$label" "$expected" "$output" >&2
        return 1
    fi
    printf 'PASS [%s]\n' "$label"
}

# 1. Positive suite: symbolic contract consumers + independent runtime certificate fixtures.
POS_FILE="$WORK_TMP/positive.tersus"
cat "$LIB_FILE" - > "$POS_FILE" <<'EOF_POS'
fn checkerFacts(g: &Network, c: &Certificate, v: Int) -> Int
    [{ affirm v >= 0; affirm v < g.nodes; affirm v != g.source; affirm v != g.sink; }]
    [{ }]
{
    if checkCertificate(g, c) {
        affirm boundedFlow(g, c.flow);
        affirm endpointPrefix(g, size(g.arcs));
        affirm get(c.sourceSide, g.source) = true;
        affirm get(c.sourceSide, g.sink) = false;
        affirm cutTotals(g, c).ok = true;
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

fn solverFacts(g: &Network, v: Int) -> Int
    [{ affirm v >= 0; affirm v < g.nodes; affirm v != g.source; affirm v != g.sink; }]
    [{ }]
{
    match maxFlow(g) {
        Option::None => { return -1; },
        Option::Some { value: res } => {
            c = res.cert;
            affirm res.augmentations >= 0;
            affirm res.augmentations <= g.nodes * size(g.arcs);
            affirm checkCertificate(g, c) = true;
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
        },
    };
};

fn solverCompletenessFromPred(g: &Network) -> Int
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

fn solverCompletenessFromCheck(g: &Network) -> Int
    [{ }]
    [{ affirm return >= -1; affirm return <= g.nodes * size(g.arcs); }]
{
    if validEndpoints(g) {
        return solverCompletenessFromPred(g);
    };
    return -1;
};


fn solverStepBoundGeneral(g: &Network) -> Int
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

fn solverStepBoundDense(g: &Network) -> Int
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

fn checkerBounds(g: &Network, c: &Certificate, otherFlow: &List<Int>, otherSide: &List<Bool>) -> Int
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

fn solverBounds(g: &Network, otherFlow: &List<Int>, otherSide: &List<Bool>) -> Int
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

fn compareIndependentFixtures() -> Int {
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
    return 0;
};

fn rejectMalformedFixtures() -> Int {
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

comp = compareIndependentFixtures();
if comp != 0 { return comp; };
bad = rejectMalformedFixtures();
if bad != 0 { return bad; };
if !checkCapacityLimit() { return 20; };
if !checkSmallCuts() { return 21; };
return 0;
EOF_POS

check_no_assumptions "positive harness assumptions" "$POS_FILE"
run_exact_zero "positive symbolic & certificate fixtures (fast)" "$compiler" run "$POS_FILE"
run_exact_zero "positive symbolic & certificate fixtures (freestanding-checked)" "$compiler" --freestanding-checked run "$POS_FILE"

# 2. Negative control: tighter O(V*E) - 1 augmentation bound must be rejected.
NEG1_FILE="$WORK_TMP/neg_tighter_aug.tersus"
cat "$LIB_FILE" - > "$NEG1_FILE" <<'EOF_NEG1'

fn badTighterBound(g: &Network) -> Int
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
check_fail_contains     "negative control: tighter augmentation bound rejected"     "Could not prove: return <= g.nodes * size(g.arcs) - 1"     "$NEG1_FILE"

# 3. Negative control: completeness without endpoint precondition must be rejected.
NEG2_FILE="$WORK_TMP/neg_unchecked_completeness.tersus"
cat "$LIB_FILE" - > "$NEG2_FILE" <<'EOF_NEG2'

fn badUncheckedCompleteness(g: &Network) -> Int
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
check_fail_contains     "negative control: completeness without endpoint precondition rejected"     "Could not prove: v = 0"     "$NEG2_FILE"


# 4. Negative control: tighter general O(V*E*(V+E)) - 1 step bound must be rejected.
NEG3_FILE="$WORK_TMP/neg_tighter_step_general.tersus"
cat "$LIB_FILE" - > "$NEG3_FILE" <<'EOF_NEG3'

fn badTighterStepBound(g: &Network) -> Int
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
check_fail_contains \
    "negative control: tighter general step bound rejected" \
    "Could not prove: return <= 6 * (g.nodes * size(g.arcs) * (g.nodes + size(g.arcs))) + 12 * (g.nodes + size(g.arcs)) - 1" \
    "$NEG3_FILE"

# 5. Negative control: dense O(V*E^2) step bound without E >= V hypothesis must be rejected.
NEG4_FILE="$WORK_TMP/neg_dense_without_hyp.tersus"
cat "$LIB_FILE" - > "$NEG4_FILE" <<'EOF_NEG4'

fn badDenseStepBoundWithoutHypothesis(g: &Network) -> Int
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
check_fail_contains \
    "negative control: dense O(V*E^2) step bound without E >= V hypothesis rejected" \
    "Could not prove: return <= 12 * (g.nodes * size(g.arcs) * size(g.arcs)) + 24 * size(g.arcs)" \
    "$NEG4_FILE"

printf 'max_flow certificate integration suite: ALL PASSED\n'
