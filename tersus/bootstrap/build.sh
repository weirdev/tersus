#!/usr/bin/env sh
# Cold-build the freestanding native `tersus` compiler binary from the 2 pinned LLVM IR seeds (`tersus.ll` + `runtime.ll`) + clang.
# Zero Haskell, zero Python, zero libc/CRT.
set -eu

HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
CLANG=${TERSUS_CLANG:-clang}
OUT=${1:-"$HERE/../tersus"}
TERSUS_SEED=${TERSUS_SEED_FILE:-"$HERE/tersus.ll"}
RUNTIME_SEED=${TERSUS_RUNTIME_SEED_FILE:-"$HERE/runtime.ll"}

verify_pin() {
    pin_file="$1"
    seed_file="$2"
    label="$3"
    if [ ! -f "$seed_file" ]; then
        echo "error: missing $label seed: $seed_file" >&2
        exit 1
    fi
    expected=$(awk '{print $1; exit}' "$pin_file")
    actual=$(sha256sum "$seed_file" | awk '{print $1}')
    if [ "$expected" != "$actual" ]; then
        echo "error: SHA-256 mismatch for $label seed: expected $expected, got $actual" >&2
        exit 1
    fi
}

verify_pin "$HERE/tersus.sha256" "$TERSUS_SEED" "tersus"
verify_pin "$HERE/runtime.sha256" "$RUNTIME_SEED" "runtime"

JOBS=${TERSUS_CLANG_JOBS:-}
if [ -z "$JOBS" ]; then
    JOBS=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
fi
if [ "$JOBS" -gt 16 ] 2>/dev/null; then
    JOBS=16
elif [ "$JOBS" -lt 1 ] 2>/dev/null; then
    JOBS=1
fi

TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-boot.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

mkdir -p "$(dirname -- "$OUT")"

PROFILE_BUILD=0
PROFILE_CFLAGS=""
if [ "${TERSUS_PROFILE_BUILD:-0}" = "1" ] || [ "${TERSUS_PROFILE_BUILD:-0}" = "true" ]; then
    PROFILE_BUILD=1
    PROFILE_CFLAGS="-g1"
fi

if [ "$PROFILE_BUILD" -eq 1 ]; then
    awk '/^define / && /\{[ \t]*$/ && index($0, "\"frame-pointer\"") == 0 { sub(/\{[ \t]*$/, "\"frame-pointer\"=\"all\" {") } { print }' "$RUNTIME_SEED" > "$TMP/runtime_prof.ll"
    RUNTIME_INPUT="$TMP/runtime_prof.ll"
else
    RUNTIME_INPUT="$RUNTIME_SEED"
fi

if [ "$JOBS" -le 1 ]; then
    if [ "$PROFILE_BUILD" -eq 1 ]; then
        awk '/^define / && /\{[ \t]*$/ && index($0, "\"frame-pointer\"") == 0 { sub(/\{[ \t]*$/, "\"frame-pointer\"=\"all\" {") } { print }' "$TERSUS_SEED" > "$TMP/tersus_prof.ll"
        TERSUS_INPUT="$TMP/tersus_prof.ll"
    else
        TERSUS_INPUT="$TERSUS_SEED"
    fi
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$RUNTIME_INPUT" -o "$TMP/runtime.o"
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$HERE/entry_fast.ll" -o "$TMP/entry.o"
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$TERSUS_INPUT" -o "$TMP/tersus.o"
    "$CLANG" -nostdlib -static -o "$OUT.tmp.$$" "$TMP/tersus.o" "$TMP/runtime.o" "$TMP/entry.o"
else
    # Compile runtime and entry in the background while splitting tersus.ll into $JOBS balanced chunks.
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$RUNTIME_INPUT" -o "$TMP/runtime.o" &
    p_rt=$!
    "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$HERE/entry_fast.ll" -o "$TMP/entry.o" &
    p_en=$!

    mkdir -p "$TMP/chunks"
    awk -v outdir="$TMP/chunks" -v N="$JOBS" -v prof="$PROFILE_BUILD" '
        BEGIN { hdr = ""; nfuncs = 0; pending = ""; in_fn = 0 }
        /^declare / || /^@tersus_rt_state =/ || (/^@/ && index($0, "= private unnamed_addr constant ") > 0) { hdr = hdr $0 "\n"; next }
        /^@/ { pending = pending $0 "\n"; next }
        /^define / {
            in_fn = 1
            nfuncs++
            line = $0
            sub(/^define internal /, "define hidden ", line)
            sig = line
            sub(/ \{[ \t]*$/, "", sig)
            sub(/^define /, "declare ", sig)
            decls[nfuncs] = sig
            if (prof == 1 && index(line, "\"frame-pointer\"") == 0) {
                sub(/\{[ \t]*$/, "\"frame-pointer\"=\"all\" {", line)
            }
            bodies[nfuncs] = pending line "\n"
            lines_of[nfuncs] = 1
            pending = ""
            next
        }
        in_fn {
            bodies[nfuncs] = bodies[nfuncs] $0 "\n"
            lines_of[nfuncs]++
            if ($0 == "}") in_fn = 0
            next
        }
        END {
            if (pending != "") {
                nfuncs++
                decls[nfuncs] = ""
                bodies[nfuncs] = pending
                lines_of[nfuncs] = 1
            }
            for (c = 0; c < N; c++) chunk_lines[c] = 0
            for (i = 1; i <= nfuncs; i++) {
                best = 0
                for (c = 1; c < N; c++) if (chunk_lines[c] < chunk_lines[best]) best = c
                fn_chunk[i] = best
                chunk_lines[best] += lines_of[i]
            }
            for (c = 0; c < N; c++) {
                f = sprintf("%s/chunk_%02d.ll", outdir, c)
                printf "%s\n", hdr > f
                for (i = 1; i <= nfuncs; i++) {
                    if (fn_chunk[i] != c && decls[i] != "") printf "%s\n", decls[i] > f
                }
                printf "\n" > f
                for (i = 1; i <= nfuncs; i++) {
                    if (fn_chunk[i] == c) printf "%s\n", bodies[i] > f
                }
                close(f)
            }
        }
    ' "$TERSUS_SEED"

    use_thinlto=0
    if "$CLANG" -fuse-ld=lld -Wl,--version >/dev/null 2>&1; then
        use_thinlto=1
    fi

    pids="$p_rt $p_en"
    for f in "$TMP/chunks"/chunk_*.ll; do
        if [ "$use_thinlto" -eq 1 ]; then
            "$CLANG" -O0 -Xclang -disable-O0-optnone $PROFILE_CFLAGS -flto=thin -ffreestanding -fno-builtin -Wno-override-module -c "$f" -o "${f%.ll}.o" &
        else
            "$CLANG" -O2 $PROFILE_CFLAGS -ffreestanding -fno-builtin -Wno-override-module -c "$f" -o "${f%.ll}.o" &
        fi
        pids="$pids $!"
    done
    fail=0
    for p in $pids; do
        wait "$p" || fail=1
    done
    if [ "$fail" -ne 0 ]; then
        echo "error: parallel clang compilation failed" >&2
        exit 1
    fi

    if [ "$use_thinlto" -eq 1 ]; then
        "$CLANG" -fuse-ld=lld -flto=thin "-Wl,--thinlto-jobs=$JOBS" -nostdlib -static \
            -o "$OUT.tmp.$$" "$TMP/chunks"/chunk_*.o "$TMP/runtime.o" "$TMP/entry.o"
    else
        "$CLANG" -nostdlib -static \
            -o "$OUT.tmp.$$" "$TMP/chunks"/chunk_*.o "$TMP/runtime.o" "$TMP/entry.o"
    fi
fi

mv "$OUT.tmp.$$" "$OUT"
echo "Built freestanding native compiler: $OUT"
