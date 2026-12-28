#!/usr/bin/env bash
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=$(realpath -- "${1:-${TERSUS_BIN:-$repo/tersus}}")
source=$(realpath -- "${2:-$repo}")
work=$(mktemp -d "${TMPDIR:-/tmp}/tersus-f0-lower.XXXXXX")
trap 'if (( $? == 0 )); then rm -rf -- "$work"; else printf "fixture work directory: %s\n" "$work" >&2; fi' EXIT

# Keep the elaborator as the entry module so its sibling-private names resolve normally.
cp -R -- "$source/lib/elaborate" "$work/elaborate"
cp -- "$repo/tests/integration/f0_lower_arena.tersus" "$work/elaborate/lowerarenafixture.tersus"
awk '
    BEGIN { print "import elaborate::lowerarenafixture { runLowerArenaFixture };" }
    /^if argCount\(\) < 0 \{ dKeepF0 = tersusF0OneShotEntry\(\); \};$/ { entry = 1 }
    !entry { print }
    END { if (!entry) exit 1; print "return runLowerArenaFixture();" }
' "$source/lib/elaborate/elaborate.tersus" > "$work/elaborate/elaborate.tersus"

status=0
"$compiler" --repo-root "$source" --cache-dir "$work/cache" \
    --package-root "data=$source/lib/data" --package-root "parser=$source/lib/parser" \
    --freestanding-checked run "$work/elaborate/elaborate.tersus" \
    > "$work/stdout" 2> "$work/stderr" || status=$?
if (( status != 0 )); then
    printf 'compiler exited %d\n' "$status" >&2
    cat -- "$work/stderr" >&2
    exit "$status"
fi
if [[ -s "$work/stderr" ]]; then
    printf 'unexpected fixture stderr:\n' >&2
    cat -- "$work/stderr" >&2
    exit 1
fi

# A reset or a successful exit alone does not prove either lowering succeeded.
frame=$repo/tests/integration/f0_lower_arena.expected.mir
{ cat -- "$frame" "$frame"; printf '0\n'; } > "$work/expected"
cmp -- "$work/expected" "$work/stdout"
cat -- "$work/stdout"
