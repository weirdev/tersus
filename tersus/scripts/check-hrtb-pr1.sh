#!/usr/bin/env bash
# PR 1 HRTB AST/codec/elaborator integration checks (reuses CI warm TERSUS_CACHE_DIR when set).
# Pass --with-elaborate to also run the full lib/elaborate overlay harness locally (compiles ~6,900 frontend functions).
set -euo pipefail
with_elaborate=0
positional=()
for arg in "$@"; do
    if [[ $arg == "--with-elaborate" ]]; then
        with_elaborate=1
    else
        positional+=("$arg")
    fi
done
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=$(realpath -- "${positional[0]:-${TERSUS_BIN:-$repo/tersus}}")
source=$(realpath -- "${positional[1]:-$repo}")

WORK_TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-hrtb-pr1.XXXXXX")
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
    OWNED_CACHE_DIR=$(mktemp -d "${TMPDIR:-/tmp}/tersus-hrtb-pr1-cache.XXXXXX")
    export TERSUS_CACHE_DIR="$OWNED_CACHE_DIR"
fi

# 1. AST / reader / arena / equality codec fixture
codec_out=$("$compiler" -O1 --repo-root "$source" --cache-dir "$TERSUS_CACHE_DIR" \
    --package-root "data=$source/lib/data" --package-root "mir=$source/lib/mir" \
    --freestanding-checked run "$source/tests/integration/hrtb_ast_codec.tersus")
printf '%s\n' "$codec_out"
printf '%s\n' "$codec_out" | grep -qx 'HRTB_AST_CODEC_OK'

# 2. Ordinary-source regression: `where Self: Super` associated-type constraint
cat > "$WORK_TMP/where_self_assoc.tersus" <<'EOF'
trait Producer {
    type Out;
    fn make(self: &Self) -> Self::Out;
};
trait Child where Self: Producer { };

fn useIt<P: Child<Out = I64>>(p: &P) -> I64 {
    return 1;
};
return 0;
EOF
"$compiler" --repo-root "$source" --cache-dir "$TERSUS_CACHE_DIR" check "$WORK_TMP/where_self_assoc.tersus" | grep -qx 'OK'

# 3. Optional full-elaborator harness (compiles full lib/elaborate; run manually with --with-elaborate).
if [[ $with_elaborate -eq 1 ]]; then
    cp -R -- "$source/lib/elaborate" "$WORK_TMP/elaborate"
    cp -- "$source/tests/integration/hrtb_elaborate_pr1.tersus" "$WORK_TMP/elaborate/hrtbpr1fixture.tersus"
    awk '
        BEGIN { print "import elaborate::hrtbpr1fixture { runHrtbElaboratePr1Fixture };" }
        /^if argCount\(\) < 0 \{ dKeepF0 = tersusF0OneShotEntry\(\); \};$/ { entry = 1 }
        !entry { print }
        END { if (!entry) exit 1; print "return runHrtbElaboratePr1Fixture();" }
    ' "$source/lib/elaborate/elaborate.tersus" > "$WORK_TMP/elaborate/elaborate.tersus"

    elab_out=$("$compiler" --repo-root "$source" --cache-dir "$TERSUS_CACHE_DIR" \
        --package-root "data=$source/lib/data" --package-root "parser=$source/lib/parser" \
        --freestanding-checked run "$WORK_TMP/elaborate/elaborate.tersus")
    printf '%s\n' "$elab_out"
    printf '%s\n' "$elab_out" | grep -qx 'HRTB_ELABORATE_PR1_OK'
fi
