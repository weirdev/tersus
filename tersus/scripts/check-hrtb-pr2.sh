#!/usr/bin/env bash
# PR 2 HRTB universal proof engine and bound inference checks (reuses CI warm TERSUS_CACHE_DIR when set).
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=$(realpath -- "${1:-${TERSUS_BIN:-$repo/tersus}}")
source=$(realpath -- "${2:-$repo}")

WORK_TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-hrtb-pr2.XXXXXX")
OWNED_CACHE_DIR=""
cleanup() {
    rm -rf -- "$WORK_TMP"
    if [[ -n "$OWNED_CACHE_DIR" ]]; then
        rm -rf -- "$OWNED_CACHE_DIR"
    fi
}
trap cleanup EXIT

if [[ -n "${TERSUS_CACHE_DIR:-}" ]]; then
    mkdir -p -- "$TERSUS_CACHE_DIR"
    TERSUS_CACHE_DIR=$(cd -- "$TERSUS_CACHE_DIR" && pwd)
    export TERSUS_CACHE_DIR
else
    OWNED_CACHE_DIR=$(mktemp -d "${TMPDIR:-/tmp}/tersus-hrtb-pr2-cache.XXXXXX")
    export TERSUS_CACHE_DIR="$OWNED_CACHE_DIR"
fi

# Proof engine fixture (sibling-private overlay)
cp -R -- "$source/lib/elaborate" "$WORK_TMP/elaborate"
cp -- "$source/tests/integration/hrtb_proof_engine_pr2.tersus" "$WORK_TMP/elaborate/hrtbpr2fixture.tersus"
awk '
    BEGIN { print "import elaborate::hrtbpr2fixture { runHrtbProofEnginePr2Fixture };" }
    /^if argCount\(\) < 0 \{ dKeepF0 = tersusF0OneShotEntry\(\); \};$/ { entry = 1 }
    !entry { print }
    END { if (!entry) exit 1; print "return runHrtbProofEnginePr2Fixture();" }
' "$source/lib/elaborate/elaborate.tersus" > "$WORK_TMP/elaborate/elaborate.tersus"

proof_out=$("$compiler" --repo-root "$source" --cache-dir "$TERSUS_CACHE_DIR" \
    --package-root "data=$source/lib/data" --package-root "parser=$source/lib/parser" \
    --freestanding-checked run "$WORK_TMP/elaborate/elaborate.tersus")
printf '%s\n' "$proof_out"
printf '%s\n' "$proof_out" | grep -qx 'HRTB_PROOF_ENGINE_PR2_OK'
