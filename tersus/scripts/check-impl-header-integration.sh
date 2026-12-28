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

# D3 MIR inspection: (a) emitted pointer target forwarder has NO runtime size params,
# and (b) specialized generic instances stay reachable in MIR without any direct source call.
cat > "$tmp/d3_sized_mir.tersus" <<'EOF'
fn firstElem<n>(a: &Array<Int, n>) -> Int [{ affirm n > 0; }] { return get(a, 0); };
let f: fn(xs: &Array<Int, 3>) -> Int [{ affirm size(xs) = 3; }] = firstElem;
a = #[42, 1, 2];
return f(&a);
EOF
"$compiler" mir "$tmp/d3_sized_mir.tersus" > "$tmp/d3_sized.mir"
grep -E '^function "\$genfn\$[^"]*" params 1 1 returns some int sizeparams 0 typeparams 0 ' "$tmp/d3_sized.mir"
grep -F 'call const fn "firstElem<3>" 1 ' "$tmp/d3_sized.mir"
grep -F 'function "firstElem<3>" params 1 1 returns some int sizeparams 0 typeparams 0 ' "$tmp/d3_sized.mir"

mkdir -p "$tmp/d3pkg/lib"
: > "$tmp/d3pkg/package.tersus"
cat > "$tmp/d3pkg/lib/ops.tersus" <<'EOF'
pub trait Score { fn score(self: &Self) -> Int; };
pub fn evalScore<T: Score>(x: T) -> Int { return x.score() + 2; };
EOF
cat > "$tmp/d3pkg/main.tersus" <<'EOF'
import d3pkg::lib::ops { Score, evalScore };
struct Item { v: Int };
impl Score for Item { fn score(self: &Self) -> Int { return self.v * 4; }; };
struct Holder { f: fn(Item) -> Int };
h = Holder { f: evalScore };
g = h.f;
return g(Item { v: 10 });
EOF
"$compiler" --package-root "d3pkg=$tmp/d3pkg" mir "$tmp/d3pkg/main.tersus" > "$tmp/d3_imported.mir"
grep -E '^function "\$genfn\$[^"]*" params 1 1 returns some int sizeparams 0 typeparams 0 ' "$tmp/d3_imported.mir"
grep -F 'call const fn "d3pkg$lib$ops$evalScore[Item]" 1 ' "$tmp/d3_imported.mir"
grep -F 'function "d3pkg$lib$ops$evalScore[Item]" ' "$tmp/d3_imported.mir"

# D4 MIR boundary trace: (a) opaque type metadata on DefEntry, (b) producer packs witness into
# carrier at every return arm, (c) consumer keeps carrier identity without witness substitution,
# and (d) carrier is excluded from `copies` even when witness is Copy.
cat > "$tmp/d4_rpit_mir.tersus" <<'EOF'
trait Stepper {
    type Item;
    const STEP: Int;
    fn peek(self: &Self) -> Self::Item;
};
struct Counter { v: Int };
impl Clone for Counter { };
impl Copy for Counter { };
impl Stepper for Counter {
    type Item = Int;
    const STEP: Int = 3;
    fn peek(self: &Self) -> Int { return self.v; };
};
fn makeCounter(flag: Bool) -> impl Stepper<Item = Int, STEP = 3> {
    if flag { return Counter { v: 10 }; } else { return Counter { v: 20 }; };
};
fn useOpaque<T: Stepper<Item = Int>>(s: &T) -> Int { return s.peek() + T::STEP; };
c = makeCounter(true);
return c.peek() + useOpaque(&c);
EOF
"$compiler" mir "$tmp/d4_rpit_mir.tersus" > "$tmp/d4_rpit.mir"
grep -E '^def [0-9]+ struct "makeCounter\$Opaque" .* opaque$' "$tmp/d4_rpit.mir"
grep -F 'struct "makeCounter$Opaque" 1 "$inner" named "Counter" 0' "$tmp/d4_rpit.mir"
grep -E '^function "makeCounter" params 1 1 returns some named "makeCounter\$Opaque" 0 sizeparams 0 typeparams 0 ' "$tmp/d4_rpit.mir"
test "$(grep -c -F 'assign 0 makedata "makeCounter$Opaque" 1 "$inner" ' "$tmp/d4_rpit.mir")" -eq 2
grep -F 'local 1 user some "c" named "makeCounter$Opaque" 0' "$tmp/d4_rpit.mir"
grep -F 'call const fn "<makeCounter$Opaque as Stepper>::peek" ' "$tmp/d4_rpit.mir"
grep -F 'call const fn "useOpaque[makeCounter$Opaque]" ' "$tmp/d4_rpit.mir"
if grep -E '^copies .*"makeCounter\$Opaque"' "$tmp/d4_rpit.mir"; then
    echo "unexpected: makeCounter\$Opaque leaked into copies!" >&2
    exit 1
fi

# D5 cross-module MIR boundary trace: (a) opaque DefEntry metadata preserved across export/import/link,
# (b) private witness layout (and Drop in d5drop below) retained when only the opaque carrier references them,
# (c) consumer and 3rd-module generic consumer keep carrier identity and call forwarding/check wrappers,
# and (d) carrier stays excluded from `copies` across modules even when the private witness is Copy.
mkdir -p "$tmp/d5pkg/tr" "$tmp/d5pkg/internal" "$tmp/d5pkg/api" "$tmp/d5pkg/mid"
: > "$tmp/d5pkg/package.tersus"
cat > "$tmp/d5pkg/tr/tr.tersus" <<'EOF'
pub trait Stepper {
    type Item;
    const STEP: Int;
    fn peek(self: &Self) -> Self::Item;
};
EOF
cat > "$tmp/d5pkg/internal/internal.tersus" <<'EOF'
import d5pkg::tr { Stepper };
pub struct Secret { v: Int };
impl Clone for Secret { };
impl Copy for Secret { };
impl Stepper for Secret {
    type Item = Int;
    const STEP: Int = 3;
    fn peek(self: &Self) -> Int { return self.v; };
};
pub fn mkSecret(v: Int) -> Secret { return Secret { v: v }; };
EOF
cat > "$tmp/d5pkg/api/api.tersus" <<'EOF'
import d5pkg::tr { Stepper };
import d5pkg::internal { mkSecret };
pub fn makeCounter(flag: Bool) -> impl Stepper<Item = Int, STEP = 3> {
    if flag { return mkSecret(10); } else { return mkSecret(20); };
};
EOF
cat > "$tmp/d5pkg/mid/mid.tersus" <<'EOF'
import d5pkg::tr { Stepper };
pub fn useOpaque<T: Stepper<Item = Int>>(s: &T) -> Int { return s.peek() + T::STEP; };
EOF
cat > "$tmp/d5pkg/main.tersus" <<'EOF'
import d5pkg::api { makeCounter };
import d5pkg::mid { useOpaque };
c = makeCounter(true);
return c.peek() + useOpaque(&c);
EOF
"$compiler" --package-root "d5pkg=$tmp/d5pkg" mir "$tmp/d5pkg/main.tersus" > "$tmp/d5_rpit_cross.mir"
grep -E '^def [0-9]+ struct "d5pkg\$api\$api\$makeCounter\$Opaque" .* opaque$' "$tmp/d5_rpit_cross.mir"
grep -F 'struct "d5pkg$api$api$makeCounter$Opaque" 1 "$inner" named "d5pkg$internal$internal$Secret" 0' "$tmp/d5_rpit_cross.mir"
grep -F 'struct "d5pkg$internal$internal$Secret" 1 "v" int' "$tmp/d5_rpit_cross.mir"
grep -E '^function "d5pkg\$api\$api\$makeCounter" params 1 1 returns some named "d5pkg\$api\$api\$makeCounter\$Opaque" 0 sizeparams 0 typeparams 0 ' "$tmp/d5_rpit_cross.mir"
test "$(grep -c -F 'assign 0 makedata "d5pkg$api$api$makeCounter$Opaque" 1 "$inner" ' "$tmp/d5_rpit_cross.mir")" -eq 2
grep -F 'local 1 user some "c" named "d5pkg$api$api$makeCounter$Opaque" 0' "$tmp/d5_rpit_cross.mir"
grep -F 'call const fn "<d5pkg$api$api$makeCounter$Opaque as d5pkg$tr$tr$Stepper>::peek" ' "$tmp/d5_rpit_cross.mir"
grep -F 'call const fn "d5pkg$mid$mid$useOpaque[d5pkg$api$api$makeCounter$Opaque]" ' "$tmp/d5_rpit_cross.mir"
grep -F 'call const fn "d5pkg$tr$tr$Stepper for d5pkg$api$api$makeCounter$Opaque::peek" ' "$tmp/d5_rpit_cross.mir"
if grep -E '^copies .*"d5pkg\$api\$api\$makeCounter\$Opaque"' "$tmp/d5_rpit_cross.mir"; then
    echo "unexpected: d5pkg\$api\$api\$makeCounter\$Opaque leaked into copies!" >&2
    exit 1
fi

mkdir -p "$tmp/d5drop/tr" "$tmp/d5drop/internal" "$tmp/d5drop/api"
: > "$tmp/d5drop/package.tersus"
cat > "$tmp/d5drop/tr/tr.tersus" <<'EOF'
pub trait Tag { fn id(self: &Self) -> Int; };
EOF
cat > "$tmp/d5drop/internal/internal.tersus" <<'EOF'
import d5drop::tr { Tag };
pub struct Resource { k: Int };
impl Drop for Resource { fn drop(self: Self) -> Int { return 0; }; };
impl Tag for Resource { fn id(self: &Self) -> Int { return self.k; }; };
pub fn mkRes(k: Int) -> Resource { return Resource { k: k }; };
EOF
cat > "$tmp/d5drop/api/api.tersus" <<'EOF'
import d5drop::tr { Tag };
import d5drop::internal { mkRes };
pub fn makeRes() -> impl Tag { return mkRes(7); };
EOF
cat > "$tmp/d5drop/main.tersus" <<'EOF'
import d5drop::api { makeRes };
r = makeRes();
return 42;
EOF
"$compiler" --package-root "d5drop=$tmp/d5drop" mir "$tmp/d5drop/main.tersus" > "$tmp/d5_rpit_drop.mir"
grep -E '^def [0-9]+ struct "d5drop\$api\$api\$makeRes\$Opaque" .* opaque$' "$tmp/d5_rpit_drop.mir"
grep -F 'struct "d5drop$internal$internal$Resource" 1 "k" int' "$tmp/d5_rpit_drop.mir"
grep -F 'owned "d5drop$internal$internal$Resource" "" "std$core$ownership$Drop" "<d5drop$internal$internal$Resource as std$core$ownership$Drop>::drop"' "$tmp/d5_rpit_drop.mir"
grep -F 'function "<d5drop$internal$internal$Resource as std$core$ownership$Drop>::drop" ' "$tmp/d5_rpit_drop.mir"

# D6 cross-module generic & inherent method MIR boundary trace:
# (a) monomorphized generic opaque carriers carry `def ... opaque` (`origin` pointing to generic carrier def),
# (b) private witness layout and Drop (for both witness and captured type argument T) are retained,
# (c) generic consumer calls forwarding/check wrappers without substituting the private witness,
# and (d) generic opaque carriers stay excluded from `copies` even when instantiated with Copy types (Int/Bool).
mkdir -p "$tmp/d6pkg/tr" "$tmp/d6pkg/api" "$tmp/d6pkg/mid"
: > "$tmp/d6pkg/package.tersus"
cat > "$tmp/d6pkg/tr/tr.tersus" <<'EOF'
pub trait Show { fn show(self: &Self) -> Int; };
pub trait Stepper {
    type Out;
    fn read(self: &Self) -> Int;
};
EOF
cat > "$tmp/d6pkg/api/api.tersus" <<'EOF'
import d6pkg::tr { Show, Stepper };
struct CopyWrap<T> { val: T };
impl<T: Show> Stepper for CopyWrap<T> {
    type Out = T;
    fn read(self: &Self) -> Int { return self.val.show(); };
};
struct DropWrap<T> { val: T, k: Int };
impl<T> Drop for DropWrap<T> { fn drop(self: Self) -> Int { return 0; }; };
impl<T: Show> Stepper for DropWrap<T> {
    type Out = T;
    fn read(self: &Self) -> Int { return self.val.show() + self.k; };
};
pub fn makeWrap<T: Show + NoRef>(x: T) -> impl Stepper<Out = T> {
    return CopyWrap { val: x };
};
pub struct Holder<T> { pub v: T };
impl<T: Show + NoRef> Holder<T> {
    pub fn intoStep(self: Self) -> impl Stepper<Out = T> {
        return DropWrap { val: self.v, k: 1 };
    };
};
EOF
cat > "$tmp/d6pkg/mid/mid.tersus" <<'EOF'
import d6pkg::tr { Stepper };
pub fn useStep<X: Stepper>(x: &X) -> Int { return x.read(); };
EOF
cat > "$tmp/d6pkg/main.tersus" <<'EOF'
import d6pkg::tr { Show, Stepper };
import d6pkg::api { makeWrap, Holder };
import d6pkg::mid { useStep };
struct Loud { tag: Int };
impl Drop for Loud { fn drop(self: Self) -> Int { return 0; }; };
impl Show for Loud { fn show(self: &Self) -> Int { return self.tag; }; };
impl Show for Int { fn show(self: &Self) -> Int { return *self; }; };
a = makeWrap(10);
b = makeWrap(Loud { tag: 20 });
h = Holder { v: 30 };
c = h.intoStep();
return useStep(&a) + useStep(&b) + useStep(&c);
EOF
TERSUS_INPROC_WORKERS=0 "$compiler" --package-root "d6pkg=$tmp/d6pkg" mir "$tmp/d6pkg/main.tersus" > "$tmp/d6_rpit_cross.mir"
grep -E '^def [0-9]+ struct "d6pkg\$api\$api\$makeWrap\$Opaque" .* opaque$' "$tmp/d6_rpit_cross.mir"
grep -E '^def [0-9]+ struct "d6pkg\$api\$api\$makeWrap\$Opaque<Int>" .* origin [0-9]+ opaque$' "$tmp/d6_rpit_cross.mir"
grep -E '^def [0-9]+ struct "d6pkg\$api\$api\$makeWrap\$Opaque<Loud>" .* origin [0-9]+ opaque$' "$tmp/d6_rpit_cross.mir"
grep -E '^def [0-9]+ struct "\$d6pkg\$api\$api\$Holder\$\$\$intoStep\$Opaque" .* opaque$' "$tmp/d6_rpit_cross.mir"
grep -E '^def [0-9]+ struct "\$d6pkg\$api\$api\$Holder\$\$\$intoStep\$Opaque<Int>" .* origin [0-9]+ opaque$' "$tmp/d6_rpit_cross.mir"
grep -F 'struct "d6pkg$api$api$makeWrap$Opaque<Int>" 1 "$inner" named "d6pkg$api$api$CopyWrap" 1 type int' "$tmp/d6_rpit_cross.mir"
grep -F 'struct "d6pkg$api$api$makeWrap$Opaque<Loud>" 1 "$inner" named "d6pkg$api$api$CopyWrap" 1 type named "Loud" 0' "$tmp/d6_rpit_cross.mir"
grep -F 'struct "$d6pkg$api$api$Holder$$$intoStep$Opaque<Int>" 1 "$inner" named "d6pkg$api$api$DropWrap" 1 type int' "$tmp/d6_rpit_cross.mir"
grep -F 'owned "Loud" "" "std$core$ownership$Drop" "<Loud as std$core$ownership$Drop>::drop"' "$tmp/d6_rpit_cross.mir"
grep -F 'owned "d6pkg$api$api$DropWrap<Int>" "" "std$core$ownership$Drop" "<d6pkg$api$api$DropWrap as std$core$ownership$Drop>::drop<Int>"' "$tmp/d6_rpit_cross.mir"
grep -F 'function "<d6pkg$api$api$DropWrap as std$core$ownership$Drop>::drop<Int>" ' "$tmp/d6_rpit_cross.mir"
grep -F 'call const fn "d6pkg$mid$mid$useStep[d6pkg$api$api$makeWrap$Opaque<Int>]" ' "$tmp/d6_rpit_cross.mir"
grep -F 'call const fn "d6pkg$mid$mid$useStep[$d6pkg$api$api$Holder$$$intoStep$Opaque<Int>]" ' "$tmp/d6_rpit_cross.mir"
if grep -E '^copies .*(makeWrap\$Opaque|intoStep\$Opaque)' "$tmp/d6_rpit_cross.mir"; then
    echo "unexpected: D6 generic opaque carrier leaked into copies!" >&2
    exit 1
fi
