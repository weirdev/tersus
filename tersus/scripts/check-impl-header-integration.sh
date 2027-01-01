#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
with_fixture=
case ${1:-} in
    --with-context) with_fixture=impl_header_context; shift ;;
    --with-drop-domain) with_fixture=drop_domain; shift ;;
    --with-drop-candidate) with_fixture=drop_candidate; shift ;;
esac
compiler=$(realpath "${1:-./tersus}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tersus-headers.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

check_zero() {
    local out
    out=$("$@")
    if [[ $out != 0 ]]; then printf '%s\n' "$out" >&2; return 1; fi
}

base=("$compiler" --package-root data="$PWD/lib/data" --freestanding-checked)

# Optional full-elaborator harness (compiles lib/elaborate; run manually on hosts with >16 GiB RAM).
if [[ -n $with_fixture ]]; then
    cp -R lib/elaborate "$tmp/elaborate"
    sed '/^if argCount() < 0 /d; /^if runElaborator() != 0 /d' lib/elaborate/elaborate.tersus > "$tmp/elaborate/elaborate.tersus"
    cp tests/integration/impl_header_fixture.tersus "$tmp/elaborate/implheaderfixture.tersus"
    if [[ $with_fixture == drop_candidate ]]; then
        cp tests/integration/drop_candidate_fixture.tersus "$tmp/elaborate/dropcandidate.tersus"
    fi
    cp "tests/integration/$with_fixture.tersus" "$tmp/elaborate/main.tersus"
    check_zero "${base[@]}" --package-root parser="$PWD/lib/parser" --package-root elaborate="$tmp/elaborate" run "$tmp/elaborate/main.tersus"
fi

"${base[@]}" build tests/integration/impl_header_codec.tersus -o "$tmp/codec"
check_zero "$tmp/codec"
for mode in print push; do
    "$tmp/codec" "$mode" > "$tmp/$mode.out"
    [[ $(tail -n1 "$tmp/$mode.out") = 0 ]]
    sed '$d' "$tmp/$mode.out" > "$tmp/$mode.ast"
done
cmp "$tmp/print.ast" "$tmp/push.ast"
check_zero "$tmp/codec" read < "$tmp/print.ast"

mkdir -p "$tmp/app/lib"
: > "$tmp/app/package.tersus"
for arg in 'fn(Int) -> Int' '(fn(Int) -> Int, Int)'; do
    printf 'pub struct Packet<T, n> { pub cells: Array<T, n> };\nimpl Packet<%s, 3> { fn pick() -> Int { return 7; }; };\n' "$arg" > "$tmp/app/lib/packet.tersus"
    printf 'import app::lib::packet { Packet };\nreturn Packet::pick();\n' > "$tmp/app/main.tersus"
    "$compiler" --package-root "app=$tmp/app" mir "$tmp/app/main.tersus" > "$tmp/imported.mir"
    grep -F 'call const fn "<app$lib$packet$Packet>::pick" 0 ' "$tmp/imported.mir"
    sed 's/pub //g' "$tmp/app/lib/packet.tersus" > "$tmp/local.tersus"
    printf 'return Packet::pick();\n' >> "$tmp/local.tersus"
    "$compiler" mir "$tmp/local.tersus" > "$tmp/local.mir"
    grep -F 'call const fn "<Packet>::pick" 0 ' "$tmp/local.mir"
done
