#!/usr/bin/env bash
# Same entrypoint for the compiler & MIR CI bucket and local runs.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=$(realpath -- "${1:-$repo/tersus}")
cd "$repo"

# Warm an isolated cache through the compiler's normal proof gate. Only a
# validator with a successful self-check certificate is eligible below.
export TERSUS_CACHE_DIR
TERSUS_CACHE_DIR=$(mktemp -d "${TMPDIR:-/tmp}/tersus-flat-patterns.XXXXXX")
trap 'rm -rf -- "$TERSUS_CACHE_DIR"' EXIT
"$compiler" check examples/hello.tersus
shopt -s nullglob
validators=()
for bin in "$TERSUS_CACHE_DIR"/validator-checked-*; do
    if [[ -x "$bin" && -f "$bin.cert" ]]; then validators+=("$bin"); fi
done
if [[ ${#validators[@]} != 1 ]]; then
    printf 'expected one certified validator, found %s\n' "${#validators[@]}" >&2
    exit 1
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

codec=("$compiler" --package-root data="$PWD/lib/data" --freestanding-checked run tests/integration/flat_pattern_codec.tersus)
run_zero "${codec[@]}"
for printer in print push; do
    "${codec[@]}" "$printer" > "$TERSUS_CACHE_DIR/$printer.stdout"
    [[ $(tail -n1 "$TERSUS_CACHE_DIR/$printer.stdout") == 0 ]]
    sed '$d' "$TERSUS_CACHE_DIR/$printer.stdout" > "$TERSUS_CACHE_DIR/$printer.ast"
done
cmp "$TERSUS_CACHE_DIR/print.ast" "$TERSUS_CACHE_DIR/push.ast"
for printer in print push; do
    run_zero "${codec[@]}" read < "$TERSUS_CACHE_DIR/$printer.ast"
done
run_zero "$compiler" --package-root data="$PWD/lib/data" --freestanding-checked run tests/integration/flat_coverage_identity.tersus
# Two matches survive a reference-widening trial: check each once and reuse it on round two.
if ! TERSUS_PROFILE=1 "$compiler" check tests/integration/flat_coverage_rounds.tersus 2>"$TERSUS_CACHE_DIR/coverage.profile" ||
    ! grep -Fx '[PROF:F0] pattern coverage rounds=2 checks=2 hits=2' "$TERSUS_CACHE_DIR/coverage.profile"; then
    cat "$TERSUS_CACHE_DIR/coverage.profile" >&2
    exit 1
fi
export TERSUS_VALIDATOR_BIN=${validators[0]}
run_zero "$compiler" --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" \
    --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/flat_pattern_projection.tersus

# The ordinary corpus shards do not enable heap checking.
"$compiler" --freestanding-checked test --filter flat_owning_view tests/corpus/patterns.tests
