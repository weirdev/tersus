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
        # V3 validator soundness: quantifier instantiation, sequence rewrites, and arithmetic/bitwise/div-mod rules.
        run_zero "$compiler" -O1 --freestanding-checked run tests/integration/validation_quantifiers_rewrites.tersus
        # Negative controls for V3 soundness bug fixes: every unsound program must fail validation.
        cat <<'EOF' > "$WORK_TMP/v3_neg_const_base.tersus"
fn badConstBase(a: List<Int>) -> Int [{ affirm size(a) = 8; affirm get(a, 0) = 0; affirm forall j in 0..3: get(a, 5 + j) = 42; }] [{ affirm return = 42; }] {
    b = clone(a); b.set(2, 42); x = get(&b, 0); affirm x = 42; return x;
};
return 0;
EOF
        cat <<'EOF' > "$WORK_TMP/v3_neg_newarray_oob.tersus"
fn badNewArrayOob(u: Int, v: Int) -> Int [{ affirm u = 42; affirm v = 99; }] [{ affirm return = 99; }] {
    a = array(0, u); b = array(0, v); affirm forall j in 0..0: get(a, j) = get(b, j); affirm a = b; affirm get(a, 0) = u; affirm get(b, 0) = v; affirm get(a, 0) = get(b, 0); affirm u = v; return u;
};
return 0;
EOF
        cat <<'EOF' > "$WORK_TMP/v3_neg_set_oob.tersus"
fn badSetOob(s: List<Int>, t: List<Int>, u: Int, v: Int) -> Int [{ affirm size(s) = 1; affirm size(t) = 1; affirm get(s, 0) = 10; affirm get(t, 0) = 20; affirm u = 100; affirm v = 200; affirm get(s, -1) = u; affirm get(t, -1) = v; }] [{ affirm return = 200; }] {
    s2 = clone(s); s2.set(0, 20); affirm forall j in 0..1: get(s2, j) = get(t, j); affirm s2 = t; affirm get(s2, -1) = get(s, -1); affirm get(s2, -1) = get(t, -1); affirm u = v; return u;
};
return 0;
EOF
        cat <<'EOF' > "$WORK_TMP/v3_neg_forall_oob.tersus"
fn badForallGuard(xs: &List<Int>) -> Int [{ affirm size(xs) = 6; affirm forall j in 2..5: get(xs, j) = 7; }] [{ affirm return = 7; }] {
    return get(xs, 1);
};
return 0;
EOF
        cat <<'EOF' > "$WORK_TMP/v3_neg_mod_zero_interval.tersus"
fn badModZeroInterval(a: Int, d: Int, r: Int) -> Int [{ affirm d >= -5; affirm d <= 5; affirm a % d = r; }] [{ affirm return >= -5; }] {
    return r;
};
return 0;
EOF
        cat <<'EOF' > "$WORK_TMP/v3_neg_mod_const_zero.tersus"
fn badModConstZero(a: Int, r: Int) -> Int [{ affirm a % 0 = r; }] [{ affirm return = 0; }] {
    return r;
};
return 0;
EOF
        cat <<'EOF' > "$WORK_TMP/v3_neg_shift_push_neg.tersus"
fn badShiftPushNeg(a: List<Int>, b: List<Int>, k: Int, d: Int) -> Int [{
    affirm size(a) = 3;
    affirm size(b) = 3;
    affirm k >= -2;
    affirm k < 0;
    affirm forall j in -2..3: get(a, j) = get(b, j) + d;
}] [{ affirm return = 0; }] {
    p = clone(a);
    affirm p = a;
    p.push(99);
    affirm get(p, k) = get(b, k) + d;
    return 0;
};
return 0;
EOF
        for neg in v3_neg_const_base v3_neg_newarray_oob v3_neg_set_oob v3_neg_forall_oob v3_neg_mod_zero_interval v3_neg_mod_const_zero v3_neg_shift_push_neg; do
            if "$compiler" check "$WORK_TMP/${neg}.tersus" >"$WORK_TMP/${neg}.out" 2>"$WORK_TMP/${neg}.err"; then
                printf 'expected V3 negative control to fail validation: %s\n' "$neg" >&2
                exit 1
            fi
            if ! grep -q 'Validation failed:' "$WORK_TMP/${neg}.err"; then
                printf 'expected Validation failed: diagnostic for %s, got:\n' "$neg" >&2
                cat "$WORK_TMP/${neg}.err" >&2
                exit 1
            fi
        done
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
