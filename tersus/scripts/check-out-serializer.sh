#!/usr/bin/env bash
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=$(realpath -- "${1:-${TERSUS_BIN:-$repo/tersus}}")
work=$(mktemp -d "${TMPDIR:-/tmp}/tersus-out-serializer.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

# The elaborator package holds its entry program, so the fixture runs as a sibling module with that entry replaced.
cp -R -- "$repo/lib/elaborate" "$work/elaborate"
cp -- "$repo/tests/integration/out_serializer.tersus" "$work/elaborate/outserializerfixture.tersus"
awk '
    BEGIN { print "import elaborate::outserializerfixture { runOutSerializerFixture };" }
    /^if argCount\(\) < 0 \{ dKeepF0 = tersusF0OneShotEntry\(\); \};$/ { entry = 1 }
    !entry { print }
    END { if (!entry) exit 1; print "return runOutSerializerFixture();" }
' "$repo/lib/elaborate/elaborate.tersus" > "$work/elaborate/elaborate.tersus"

out=$("$compiler" --repo-root "$repo" --cache-dir "$work/cache" \
    --package-root "data=$repo/lib/data" --package-root "parser=$repo/lib/parser" \
    --freestanding-checked run "$work/elaborate/elaborate.tersus")
printf '%s\n' "$out"
# `run` prints the returned value last; a failing fixture returns 1 after its FAIL line.
[[ "$out" == $'OK\n0' ]]
