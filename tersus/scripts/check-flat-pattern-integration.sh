#!/usr/bin/env bash
# Same entrypoint for the flat-patterns CI buckets (--part=a / --part=b / --part=b1 / --part=b2 / --part=c) and local runs (--part=all).
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
part="all"
d3_only=0
compiler_arg=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --d3-observation-only)
            d3_only=1
            shift
            ;;
        --part=*)
            part="${1#--part=}"
            shift
            ;;
        --part)
            if [[ $# -lt 2 ]]; then
                printf 'missing value for --part (expected all, a, b, b1, b2, or c)\n' >&2
                exit 2
            fi
            part="$2"
            shift 2
            ;;
        --)
            shift
            if [[ $# -gt 0 ]]; then
                if [[ -n "$compiler_arg" || $# -gt 1 ]]; then
                    printf 'unexpected extra positional arguments: %s\n' "$*" >&2
                    exit 2
                fi
                compiler_arg="$1"
                shift
            fi
            ;;
        -*)
            printf 'unknown option: %s\n' "$1" >&2
            exit 2
            ;;
        *)
            if [[ -n "$compiler_arg" ]]; then
                printf 'unexpected extra positional argument: %s\n' "$1" >&2
                exit 2
            fi
            compiler_arg="$1"
            shift
            ;;
    esac
done
case "$part" in
    all|a|b|b1|b2|c) ;;
    *)
        printf 'invalid --part value: %s (expected all, a, b, b1, b2, or c)\n' "$part" >&2
        exit 2
        ;;
esac

compiler=$(realpath -- "${compiler_arg:-$repo/tersus}")
cd "$repo"

WORK_TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-flat-patterns.XXXXXX")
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
    OWNED_CACHE_DIR=$(mktemp -d "${TMPDIR:-/tmp}/tersus-flat-patterns-cache.XXXXXX")
    export TERSUS_CACHE_DIR="$OWNED_CACHE_DIR"
fi

# Always ensure the current compiler's certified validator and std-cache are warm.
"$compiler" check examples/hello.tersus

run_d3_observation() (
    set -euo pipefail
    export TERSUS_VAL_WORKERS=2
    local flavor fixture="$repo/tests/integration/validator_observation_launch.tersus"
    local binary="$WORK_TMP/d3-launcher"
    local -a mode_flags
    for flavor in checked fast; do
        mode_flags=()
        if [[ "$flavor" == checked ]]; then mode_flags=(--freestanding-checked); fi
        "$compiler" -O1 --package-root "compiler=$repo/compiler" "${mode_flags[@]}" build "$fixture" -o "$binary"
        run_zero "$binary"
        run_zero bash -c 'ulimit -n 7; exec "$1" pressure' _ "$binary"
    done
    python3 "$repo/tests/integration/d3_observation.py" "$compiler" "$repo" "$WORK_TMP"
)

# Probe which validator+encoder namespace this compiler selects, without relying on mtimes.
shopt -s nullglob
PROBE_CACHE="$WORK_TMP/val-probe"
mkdir -p "$PROBE_CACHE"
for entry in "$TERSUS_CACHE_DIR"/*.o "$TERSUS_CACHE_DIR"/std-cache-* "$TERSUS_CACHE_DIR"/validator-checked-*; do
    ln -s "$entry" "$PROBE_CACHE/$(basename -- "$entry")"
done
TERSUS_CACHE_DIR="$PROBE_CACHE" "$compiler" check examples/hello.tersus >/dev/null
verdict_dirs=("$PROBE_CACHE"/verdicts-v2-*)
if [[ ${#verdict_dirs[@]} -ne 1 ]]; then
    printf 'expected exactly one verdicts-v2 namespace from validator probe, found %s\n' "${#verdict_dirs[@]}" >&2
    exit 1
fi
active_ns=${verdict_dirs[0]##*/verdicts-v2-}
encoder_sha=$(sha256sum -- "$compiler" | awk '{print $1}')
matches=()
for cert in "$TERSUS_CACHE_DIR"/validator-checked-*.cert; do
    read -r cert_version val_sha extra < "$cert" || continue
    [[ $cert_version == checks-v5 && $val_sha =~ ^[0-9a-f]{64}$ && -z $extra ]] || continue
    candidate_ns=$(printf 'verdict-v2\n%s\n%s' "$val_sha" "$encoder_sha" | sha256sum | awk '{print $1}')
    [[ $candidate_ns == "$active_ns" ]] || continue
    bin=${cert%.cert}
    if [[ -x "$bin" && $(sha256sum -- "$bin" | awk '{print $1}') == "$val_sha" ]]; then
        matches+=("$bin")
    fi
done
if [[ ${#matches[@]} -lt 1 ]]; then
    printf 'expected at least one checks-v5 validator matching namespace %s, found %s\n' "$active_ns" "${#matches[@]}" >&2
    exit 1
fi
VAL_BIN=${matches[0]}
if [[ "$part" == "all" || "$part" == "a" ]]; then
    TERSUS_CACHE_DIR="$PROBE_CACHE" "$compiler" proof explain examples/hello.tersus --json >/dev/null
    proof_bins=("$PROBE_CACHE"/validator-proof-checked-*.cert)
    if [[ ${#proof_bins[@]} -ne 1 ]]; then
        printf 'expected exactly one certified proof diagnostic executable, found %s\n' "${#proof_bins[@]}" >&2
        exit 1
    fi
    python3 tests/integration/validator_proof_diagnostics.py "${proof_bins[0]%.cert}" "$VAL_BIN"
fi

run_zero() {
    local output
    output=$("$@") || return
    printf '%s\n' "$output"
    # `run` prints the program's Int result; its own exit status is not that result.
    if [[ ${output##*$'\n'} != 0 ]]; then
        printf 'integration fixture did not return 0: %s\n' "${*: -1}" >&2
        return 1
    fi
}

if [[ "$d3_only" -eq 1 ]]; then
    run_d3_observation
    exit
fi

run_proj() {
    local workers="$1"
    (
        set -euo pipefail
        export TERSUS_VALIDATOR_BIN="$VAL_BIN"
        export TERSUS_VAL_WORKERS="$workers"
        run_zero "$compiler" -O1 --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" \
            --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/flat_pattern_projection.tersus
    ) > "$WORK_TMP/proj.log" 2>&1
}

run_rest() {
    local workers="$1"
    (
        set -euo pipefail
        export TERSUS_VAL_WORKERS="$workers"
        # Build flat_pattern_codec once and execute the native binary for all 5 modes (default, print, push, read x2).
        CODEC_BIN="$WORK_TMP/flat_pattern_codec"
        "$compiler" -O1 --package-root data="$PWD/lib/data" --freestanding-checked build tests/integration/flat_pattern_codec.tersus -o "$CODEC_BIN"
        run_zero "$CODEC_BIN"
        for printer in print push; do
            "$CODEC_BIN" "$printer" > "$WORK_TMP/$printer.stdout"
            [[ $(tail -n1 "$WORK_TMP/$printer.stdout") == 0 ]]
            sed '$d' "$WORK_TMP/$printer.stdout" > "$WORK_TMP/$printer.ast"
        done
        cmp "$WORK_TMP/print.ast" "$WORK_TMP/push.ast"
        for printer in print push; do
            run_zero "$CODEC_BIN" read < "$WORK_TMP/$printer.ast"
        done
        for suffix in let letplan whilelet whileletplan scalar or guard typedint str at; do
            for printer in print push; do
                "$CODEC_BIN" "${printer}-${suffix}" > "$WORK_TMP/${printer}-${suffix}.stdout"
                [[ $(tail -n1 "$WORK_TMP/${printer}-${suffix}.stdout") == 0 ]]
                sed '$d' "$WORK_TMP/${printer}-${suffix}.stdout" > "$WORK_TMP/${printer}-${suffix}.ast"
            done
            cmp "$WORK_TMP/print-${suffix}.ast" "$WORK_TMP/push-${suffix}.ast"
            for printer in print push; do
                run_zero "$CODEC_BIN" "read-${suffix}" < "$WORK_TMP/${printer}-${suffix}.ast"
            done
        done
        run_zero "$compiler" -O1 --package-root data="$PWD/lib/data" --freestanding-checked run tests/integration/flat_coverage_identity.tersus
        # Two matches survive a reference-widening trial: check each once and reuse it on round two.
        if ! TERSUS_PROFILE=1 "$compiler" check tests/integration/flat_coverage_rounds.tersus 2>"$WORK_TMP/coverage.profile" ||
            ! grep -Fx '[PROF:F0] pattern coverage rounds=2 checks=2 hits=2' "$WORK_TMP/coverage.profile"; then
            cat "$WORK_TMP/coverage.profile" >&2
            exit 1
        fi
        if ! TERSUS_PROFILE=1 "$compiler" check tests/integration/while_let_coverage_rounds.tersus 2>"$WORK_TMP/while_let_coverage.profile" ||
            ! grep -Fx '[PROF:F0] pattern coverage rounds=2 checks=2 hits=2' "$WORK_TMP/while_let_coverage.profile"; then
            cat "$WORK_TMP/while_let_coverage.profile" >&2
            exit 1
        fi
        # Verify structural decision DAG emits one body per arm (no arm duplication) and bounded MIR blocks.
        run_zero "$compiler" -O1 --freestanding-checked run tests/integration/structural_dag_single_body.tersus
        "$compiler" mir tests/integration/structural_dag_single_body.tersus > "$WORK_TMP/structural_dag.mir"
        sentinel_calls=$(grep -c 'call const fn "armSentinel"' "$WORK_TMP/structural_dag.mir" || true)
        classify_blocks=$(awk '/^function "classify" /{in_fn=1} /^end$/{if(in_fn){in_fn=0}} in_fn && /^block /{c++} END{print c+0}' "$WORK_TMP/structural_dag.mir")
        if [[ "$sentinel_calls" != 5 ]]; then
            printf 'expected exactly 5 armSentinel calls (1 per arm), found %s\n' "$sentinel_calls" >&2
            exit 1
        fi
        if [[ "$classify_blocks" -le 0 || "$classify_blocks" -gt 48 ]]; then
            printf 'expected bounded MIR block count in classify (1..48), found %s\n' "$classify_blocks" >&2
            exit 1
        fi
        # Verify nested or-patterns emit ONE shared arm body (zero body duplication) across 4 paths and bounded MIR blocks.
        run_zero "$compiler" -O1 --freestanding-checked run tests/integration/or_dag_single_body.tersus
        "$compiler" mir tests/integration/or_dag_single_body.tersus > "$WORK_TMP/or_dag.mir"
        or_sentinel_calls=$(awk '/^function "fourWay" /{in_fn=1} /^end$/{if(in_fn){in_fn=0}} in_fn && /call const fn "armSentinel"/{c++} END{print c+0}' "$WORK_TMP/or_dag.mir")
        or_fourway_blocks=$(awk '/^function "fourWay" /{in_fn=1} /^end$/{if(in_fn){in_fn=0}} in_fn && /^block /{c++} END{print c+0}' "$WORK_TMP/or_dag.mir")
        if [[ "$or_sentinel_calls" != 1 ]]; then
            printf 'expected exactly 1 armSentinel call in fourWay (single shared body), found %s\n' "$or_sentinel_calls" >&2
            exit 1
        fi
        if [[ "$or_fourway_blocks" -le 0 || "$or_fourway_blocks" -gt 16 ]]; then
            printf 'expected bounded MIR block count in fourWay (1..16), found %s\n' "$or_fourway_blocks" >&2
            exit 1
        fi
        # Verify formal CFG branch-join soundness integration suite + negative controls.
        run_zero "$compiler" -O1 --freestanding-checked run tests/integration/validation_joins_soundness.tersus
        for neg_prog in \
            'fn f(c: Bool) -> Int [{ }] [{ affirm return = 1; }] { x = 0; if c { x = 1; } else { x = 2; }; return x; }; return 0;' \
            'fn f(c: Bool, a: Int) -> Int [{ }] [{ affirm return >= 10; }] { if c { if a < 10 { return 10; }; } else { }; return a; }; return 0;' \
            'enum E { A { v: Int }, B }; fn f(c: Bool) -> Int { e = E::B; if c { e = E::A { v: 1 }; } else { e = E::B; }; affirm e is E::A; return 0; }; return 0;' \
            'fn f(c: Bool, xs: &List<Int>) -> Int [{ affirm size(xs) = 1; }] [{ affirm return >= 5; }] { if c { if get(xs, 0) < 5 { return 5; }; } else { }; return get(xs, 0); }; return 0;'
        do
            set +e
            neg_out=$(printf '%s\n' "$neg_prog" | "$compiler" check - 2>&1)
            neg_rc=$?
            set -e
            if [[ "$neg_rc" -ne 1 ]] || ! printf '%s\n' "$neg_out" | grep -Fq 'Validation failed: Could not prove:'; then
                printf 'expected validator refusal (rc=1, Validation failed: Could not prove:) for %s; got rc=%s:\n%s\n' "$neg_prog" "$neg_rc" "$neg_out" >&2
                exit 1
            fi
        done
        # Wire-level Bug #1, Bug #2, and Bug #3 discriminating controls directly against $VAL_BIN:
        #   Bug #1: colliding ForallTemplate id with different bodies across branches must be rejected after join; identical bodies must pass.
        #   Bug #2: host-term ConstantTerm (< hostLimit) on left only (conflicting constant, conflicting equality, or unconstrained right) must be rejected after join; matching constants must pass.
        #   Bug #3: stale termLimit=0 with live terms and field/constructor function IDs must mint a strictly fresh phi term without colliding.
        python3 - "$VAL_BIN" <<'PY'
import subprocess, sys
val_bin = sys.argv[1]
def run_val(nums):
    return subprocess.check_output([val_bin], input=(" ".join(map(str, nums)) + "\n").encode()).decode().strip().splitlines()[0]
def assert_valid(res, label):
    parts = res.split()
    assert len(parts) >= 4 and parts[0] == "0", f"{label}: expected Valid (code 0), got: {res}"
def assert_unproved(res, label, block="40", step="0"):
    parts = res.split()
    assert len(parts) >= 4 and parts[0] == "1" and parts[2] == block and parts[3] == step, (
        f"{label}: expected Unproved at block {block} step {step}, got: {res}"
    )

# Bug #1: 0-binder ForallTemplate (2 Value nodes, 0 guards, body Equal(0, 1))
def tpl0(tid, lhs, rhs):
    return [16, tid, 2, 1, 0, 0, 1, lhs, 0, 1, 0, 0, 1, rhs, 0, 0, 0, 0, 1]
ctx_tpl = [2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def join_tpl(t_left, t_right):
    b10 = [10, 0, 2, 20, 30, 0, 0]
    b20 = [20, 1, *t_left, 1, 40]
    b30 = [30, 1, *t_right, 1, 40]
    b40 = [40, 1, 11, 0, 1, 1, 1, 2, 0, 2, 50, 60, 0, 0]
    b50 = [50, 0, 1, 70]
    b60 = [60, 0, 1, 70]
    b70 = [70, 1, 11, 0, 1, 1, 1, 2, 0, 0]
    return [1, 10, *ctx_tpl, 0, 100, 0, 7, *b10, *b20, *b30, *b40, *b50, *b60, *b70]
assert_valid(run_val(join_tpl(tpl0(7, 1, 2), tpl0(7, 1, 2))), "Bug#1 pos")
assert_unproved(run_val(join_tpl(tpl0(7, 1, 2), tpl0(7, 3, 4))), "Bug#1 neg L/R")
assert_unproved(run_val(join_tpl(tpl0(7, 3, 4), tpl0(7, 1, 2))), "Bug#1 neg R/L")

# Bug #2: host term 3 (< hostLimit=100) folded to 42 on left vs matching / conflicting constant / conflicting equality / unconstrained right
consts = [5, 10, 0, 0, 40, 11, 0, 0, 2, 12, 0, 0, 90, 13, 0, 0, 9, 14, 0, 0, 42]
ctx_const = [0, 0, *consts, 0, 0, 0, 0, 0, 0, 0]
def lit_add(res, a, b):
    return [3, res, 0, 0, 2, 1, a, 1, b]
def assume_eq(a, b):
    return [12, 0, 1, a, 1, b]
def join_const(l_steps, r_steps):
    b10 = [10, 0, 2, 20, 30, 0, 0]
    b20 = [20, len(l_steps), *(v for s in l_steps for v in s), 1, 40]
    b30 = [30, len(r_steps), *(v for s in r_steps for v in s), 1, 40]
    b40 = [40, 1, 11, 0, 1, 3, 1, 14, 0, 2, 50, 60, 0, 0]
    b50 = [50, 0, 1, 70]
    b60 = [60, 0, 1, 70]
    b70 = [70, 1, 11, 0, 1, 3, 1, 14, 0, 0]
    return [1, 10, *ctx_const, 0, 100, 0, 7, *b10, *b20, *b30, *b40, *b50, *b60, *b70]
assert_valid(run_val(join_const([lit_add(3, 10, 11)], [lit_add(3, 10, 11)])), "Bug#2 pos")
assert_unproved(run_val(join_const([lit_add(3, 10, 11)], [lit_add(3, 12, 13)])), "Bug#2 conflicting constant")
assert_unproved(run_val(join_const([lit_add(3, 10, 11)], [assume_eq(3, 12)])), "Bug#2 conflicting equality")
assert_unproved(run_val(join_const([lit_add(3, 10, 11)], [])), "Bug#2 unconstrained right")

# Bug #3: stale termLimit=0 with live terms (1=42, 2=99) and field/constructor IDs (50, 60)
# Left assigns local 0 := term 1, right assigns local 0 := term 2; joined phi for local 0 must not collide with 1, 2, or 50.
ctx_stale = [
    0, 0,
    2, 1, 0, 0, 42, 2, 0, 0, 99,  # constants: 1=42, 2=99
    0, 0, 0,
    1, 50,                        # fieldFunctions: [50]
    1, 60,                        # constructorFunctions: [60]
    1, 60, 50, 0,                 # constructorFields: [(60, 50, 0)]
    0
]
def join_stale(check_steps):
    b10 = [10, 0, 2, 20, 30, 0, 0]
    b20 = [20, 1, 0, 0, 1, 1, 1, 40]   # Assign(local 0, Term 1)
    b30 = [30, 1, 0, 0, 1, 2, 1, 40]   # Assign(local 0, Term 2)
    b40 = [40, len(check_steps), *(v for s in check_steps for v in s), 2, 50, 60, 0, 0]
    b50 = [50, 0, 1, 70]
    b60 = [60, 0, 1, 70]
    b70 = [70, 0, 0]
    return [1, 10, *ctx_stale, 0, 0, 0, 7, *b10, *b20, *b30, *b40, *b50, *b60, *b70]
# Positive: 42 <= local 0 <= 99 (AtMost=3: term 1 <= local 0, local 0 <= term 2)
assert_valid(run_val(join_stale([[11, 3, 1, 1, 0, 0, 0], [11, 3, 0, 0, 1, 2, 0]])), "Bug#3 pos hull")
# Negatives: joined phi for local 0 must NOT equal term 1, term 2, or fieldFunction 50
assert_unproved(run_val(join_stale([[11, 0, 0, 0, 1, 1, 0]])), "Bug#3 no collision with term 1")
assert_unproved(run_val(join_stale([[11, 0, 0, 0, 1, 2, 0]])), "Bug#3 no collision with term 2")
assert_unproved(run_val(join_stale([[11, 0, 0, 0, 1, 50, 0]])), "Bug#3 no collision with fieldFn 50")
PY
    ) > "$WORK_TMP/rest.log" 2>&1
}

run_loop_meta() {
    local workers="$1"
    (
        set -euo pipefail
        export TERSUS_VALIDATOR_BIN="$VAL_BIN"
        export TERSUS_VAL_WORKERS="$workers"
        run_zero "$compiler" -O1 --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" \
            --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/loop_cutpoint_validation.tersus
        run_zero "$compiler" -O1 --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" \
            --freestanding-checked run tests/integration/loop_exit_metadata.tersus
        python3 tests/integration/loop_exit_metadata.py "$compiler"
    ) > "$WORK_TMP/loop_meta.log" 2>&1
}

run_loop_d3() {
    local workers="$1"
    (
        set -euo pipefail
        export TERSUS_VALIDATOR_BIN="$VAL_BIN"
        export TERSUS_VAL_WORKERS="$workers"
        D3_ROOT=$(mktemp -d "$WORK_TMP/d3.XXXXXX")
        mkdir "$D3_ROOT/warm"
        # The fixture creates verdict caches beneath D3_ROOT; reuse only build inputs.
        for entry in "$TERSUS_CACHE_DIR"/*.o "$TERSUS_CACHE_DIR"/std-cache-* "$TERSUS_CACHE_DIR"/validator-checked-*; do
            cp -aL --reflink=auto -- "$entry" "$D3_ROOT/warm/"
        done
        # Do not inherit a transport override. The fixture forces only its second run to dump.
        unset TERSUS_DUMP_PASS_DIR TERSUS_INPROC_WORKERS
        TERSUS_BIN="$compiler" TERSUS_LITERAL_TEST_ROOT="$D3_ROOT" TERSUS_CACHE_DIR="$D3_ROOT/warm" \
            run_zero "$compiler" -O1 --package-root data="$PWD/lib/data" \
            --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/fast_loop_literal_staging.tersus
        run_d3_observation
    ) > "$WORK_TMP/loop_d3.log" 2>&1
}

run_pat() {
    local workers="$1"
    (
        set -euo pipefail
        export TERSUS_VAL_WORKERS="$workers"
        # The ordinary corpus shards do not enable heap checking.
        "$compiler" --freestanding-checked test --filter flat_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter structural_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter let_else_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter while_let_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter or_pattern_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter seq_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter guard_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter str_pattern_owning_view tests/corpus/patterns.tests
        "$compiler" --freestanding-checked test --filter at_owning_view tests/corpus/patterns.tests
    ) > "$WORK_TMP/pat.log" 2>&1
}

# Run the heavy compiler+MIR fixtures and codec/coverage/corpus checks in parallel,
# keeping per-subshell validator concurrency bounded so 4-core CI runners do not thrash.
fail=0
case "$part" in
    all)
        run_proj 2 & p_proj=$!
        run_rest 1 & p_rest=$!
        run_loop_meta 1 & p_loop_meta=$!
        run_loop_d3 1 & p_loop_d3=$!
        run_pat 1 & p_pat=$!
        wait "$p_proj" || fail=1
        wait "$p_rest" || fail=1
        wait "$p_loop_meta" || fail=1
        wait "$p_loop_d3" || fail=1
        wait "$p_pat" || fail=1
        cat "$WORK_TMP/rest.log"
        cat "$WORK_TMP/pat.log"
        cat "$WORK_TMP/proj.log"
        cat "$WORK_TMP/loop_meta.log"
        cat "$WORK_TMP/loop_d3.log"
        ;;
    a)
        run_proj 3 & p_proj=$!
        run_pat 1 & p_pat=$!
        wait "$p_proj" || fail=1
        wait "$p_pat" || fail=1
        cat "$WORK_TMP/pat.log"
        cat "$WORK_TMP/proj.log"
        ;;
    b)
        run_rest 2 & p_rest=$!
        run_loop_meta 2 & p_loop_meta=$!
        wait "$p_rest" || fail=1
        wait "$p_loop_meta" || fail=1
        cat "$WORK_TMP/rest.log"
        cat "$WORK_TMP/loop_meta.log"
        ;;
    b1)
        run_rest "${TERSUS_VAL_WORKERS:-4}" & p_rest=$!
        wait "$p_rest" || fail=1
        cat "$WORK_TMP/rest.log"
        ;;
    b2)
        run_loop_meta 4 & p_loop_meta=$!
        wait "$p_loop_meta" || fail=1
        cat "$WORK_TMP/loop_meta.log"
        ;;
    c)
        run_loop_d3 2 & p_loop_d3=$!
        wait "$p_loop_d3" || fail=1
        cat "$WORK_TMP/loop_d3.log"
        ;;
esac
exit "$fail"
