#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
compiler=$(realpath "${1:-./tersus}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tersus-headers.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

check_zero() {
    local out
    out=$("$@")
    if [[ $out != 0 ]]; then printf '%s\n' "$out" >&2; return 1; fi
}

# Run the consumer as the frontend package's entry, keeping every declaration.
cp -R lib/elaborate "$tmp/elaborate"
sed '/^if argCount() < 0 /d; /^if runElaborator() != 0 /d' lib/elaborate/elaborate.tersus > "$tmp/elaborate/elaborate.tersus"
cp tests/integration/impl_header_context.tersus "$tmp/elaborate/main.tersus"
base=("$compiler" --package-root data="$PWD/lib/data" --freestanding-checked)
check_zero "${base[@]}" --package-root parser="$PWD/lib/parser" --package-root elaborate="$tmp/elaborate" run "$tmp/elaborate/main.tersus"

codec=("${base[@]}" run tests/integration/impl_header_codec.tersus)
check_zero "${codec[@]}"
for mode in print push; do
    "${codec[@]}" "$mode" > "$tmp/$mode.out"
    [[ $(tail -n1 "$tmp/$mode.out") = 0 ]]
    sed '$d' "$tmp/$mode.out" > "$tmp/$mode.ast"
done
cmp "$tmp/print.ast" "$tmp/push.ast"
check_zero "${codec[@]}" read < "$tmp/print.ast"

mkdir -p "$tmp/app/lib"
: > "$tmp/app/package.tersus"
for arg in 'fn(Int) -> Int' '(fn(Int) -> Int, Int)'; do
    printf 'pub struct Packet<T, n> { pub cells: Array<T, n> };\nimpl Packet<%s, 3> { fn pick() -> Int { return 7; }; };\n' "$arg" > "$tmp/app/lib/packet.tersus"
    printf 'import app::lib::packet { Packet };\nreturn Packet::pick();\n' > "$tmp/app/main.tersus"
    "$compiler" --package-root "app=$tmp/app" mir "$tmp/app/main.tersus" > "$tmp/imported.mir"
    grep -F 'call const fn "<app$lib$packet$Packet$$sz$3>::pick" 0 ' "$tmp/imported.mir"
    sed 's/pub //g' "$tmp/app/lib/packet.tersus" > "$tmp/local.tersus"
    printf 'return Packet::pick();\n' >> "$tmp/local.tersus"
    "$compiler" mir "$tmp/local.tersus" > "$tmp/local.mir"
    grep -F 'call const fn "<Packet$$sz$3>::pick" 0 ' "$tmp/local.mir"
done

cat > "$tmp/d2_nonparam.tersus" <<'EOF'
struct Packet<n> { cells: Array<Int, n> };
trait Tag { fn pick(x: &Self) -> Int; };
impl Tag for Packet<3> { fn pick(x: &Self) -> Int { return 30; }; };
impl Tag for Packet<4> { fn pick(x: &Self) -> Int { return 4; }; };
fn run<T: Tag>(p: &T) -> Int { return p.pick(); };
a = Packet<3> { cells: #[1, 2, 3] };
b = Packet<4> { cells: #[1, 2, 3, 4] };
return a.pick() + b.pick() + run(&a) + run(&b);
EOF
"$compiler" mir "$tmp/d2_nonparam.tersus" > "$tmp/d2_nonparam.mir"
grep -F 'call const fn "<Packet$$sz$3 as Tag>::pick" ' "$tmp/d2_nonparam.mir"
grep -F 'call const fn "<Packet$$sz$4 as Tag>::pick" ' "$tmp/d2_nonparam.mir"
grep -F 'call const fn "Tag for Packet$$sz$3::pick" ' "$tmp/d2_nonparam.mir"
grep -F 'call const fn "Tag for Packet$$sz$4::pick" ' "$tmp/d2_nonparam.mir"

cat > "$tmp/d2_param.tersus" <<'EOF'
struct Wrap<T, n> { item: T, cells: Array<Int, n> };
trait Tag<A> { fn pick(w: &Self, a: A) -> Int; };
impl<T> Tag<T> for Wrap<T, 3> { fn pick(w: &Self, a: T) -> Int { return 30; }; };
impl<T> Tag<T> for Wrap<T, 4> { fn pick(w: &Self, a: T) -> Int { return 4; }; };
fn run<W: Tag<Int>>(w: &W, v: Int) -> Int { return w.pick(v); };
a = Wrap<Int, 3> { item: 1, cells: #[1, 2, 3] };
b = Wrap<Int, 4> { item: 2, cells: #[1, 2, 3, 4] };
return a.pick(0) + b.pick(0) + run(&a, 0) + run(&b, 0);
EOF
"$compiler" mir "$tmp/d2_param.tersus" > "$tmp/d2_param.mir"
grep -F 'call const fn "<Wrap$$sz$3 as Tag<'\''T>>::pick<Int>" ' "$tmp/d2_param.mir"
grep -F 'call const fn "<Wrap$$sz$4 as Tag<'\''T>>::pick<Int>" ' "$tmp/d2_param.mir"
grep -F 'call const fn "Tag<'\''T> for Wrap$$sz$3::pick[Int]" ' "$tmp/d2_param.mir"
grep -F 'call const fn "Tag<'\''T> for Wrap$$sz$4::pick[Int]" ' "$tmp/d2_param.mir"
