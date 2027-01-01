#!/usr/bin/env bash
# This fixture imports the frontend as a library and compiles all of it.
set -euo pipefail
cd "$(dirname "$0")/.."
compiler=$(realpath "${1:-./tersus}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tersus-bound-region-anchors.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp -R lib/elaborate "$tmp/elaborate"
sed '/^if argCount() < 0 /d; /^if runElaborator() != 0 /d' lib/elaborate/elaborate.tersus > "$tmp/elaborate/elaborate.tersus"
cp "${2:-tests/integration/bound_region_lowering.tersus}" "$tmp/elaborate/main.tersus"
"$compiler" --package-root "data=$PWD/lib/data" --package-root "mir=$PWD/lib/mir" \
    --package-root "parser=$PWD/lib/parser" --package-root "elaborate=$tmp/elaborate" \
    --freestanding-checked run "$tmp/elaborate/main.tersus"
