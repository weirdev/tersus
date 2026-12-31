#!/usr/bin/env bash
set -euo pipefail
compiler=$1
repo=${2:-"$(cd -- "$(dirname -- "$0")/../.." && pwd)"}
scratch_root=${3:-"${RUNNER_TEMP:-/tmp}"}
scratch=$(mktemp -d "${scratch_root%/}/d2-observation-launch.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
caller_cache="${TERSUS_CACHE_DIR:-}"
mkdir -p "$scratch/cache"
if [[ -n "$caller_cache" && -d "$caller_cache" ]]; then
    caller_cache=$(cd -- "$caller_cache" && pwd)
    shopt -s nullglob
    for entry in "$caller_cache"/*.o "$caller_cache"/std-cache-* "$caller_cache"/validator-checked-*; do
        ln -s "$entry" "$scratch/cache/$(basename -- "$entry")"
    done
    shopt -u nullglob
fi
export TERSUS_CACHE_DIR="$scratch/cache"
unset TERSUS_DUMP_PASS_DIR TERSUS_INPROC_WORKERS TERSUS_TEST_LOOP_OBSERVATION
fixture="$repo/tests/integration/validator_observation_launch.tersus"

run_zero() {
    local output
    output=$("$@") || return
    printf '%s\n' "$output"
    # The native launcher prints the Tersus I64 result rather than exiting with it.
    if [[ ${output##*$'\n'} != 0 ]]; then
        printf 'integration fixture did not return 0: %s\n' "${*: -1}" >&2
        return 1
    fi
}

for mode in checked fast; do
    options=()
    if [[ "$mode" == checked ]]; then options+=(--freestanding-checked); fi
    launcher="$scratch/launcher-$mode"
    "$compiler" --repo-root "$repo" --package-root "compiler=$repo/compiler" \
        "${options[@]}" build "$fixture" -o "$launcher"
    run_zero "$launcher"
    run_zero bash -ec 'ulimit -n 7; printf "%s RLIMIT_NOFILE=%s\n" "$2" "$(ulimit -n)" >&2; exec "$1" limited' \
        bash "$launcher" "$mode"
    printf '%s launcher controls passed\n' "$mode"
done
