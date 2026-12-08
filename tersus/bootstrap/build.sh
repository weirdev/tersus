#!/usr/bin/env sh
# Cold-build the freestanding native `tersus` compiler binary from pinned LLVM IR seeds + clang.
# Zero Haskell, zero Python, zero libc/CRT.
set -eu

HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
CLANG=${TERSUS_CLANG:-clang}
OUT=${1:-"$HERE/../tersus"}
COMPILER_SEED=${TERSUS_COMPILER_SEED_FILE:-"$HERE/compiler.ll"}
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

verify_pin "$HERE/compiler.sha256" "$COMPILER_SEED" "compiler"
verify_pin "$HERE/runtime.sha256" "$RUNTIME_SEED" "runtime"

TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-boot.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

"$CLANG" -O2 -ffreestanding -fno-builtin -Wno-override-module -c "$RUNTIME_SEED" -o "$TMP/runtime.o"
"$CLANG" -O2 -ffreestanding -fno-builtin -Wno-override-module -c "$HERE/entry_fast.ll" -o "$TMP/entry.o"
"$CLANG" -O2 -ffreestanding -fno-builtin -Wno-override-module -c "$COMPILER_SEED" -o "$TMP/compiler.o"
"$CLANG" -nostdlib -static -o "$OUT.tmp.$$" "$TMP/compiler.o" "$TMP/runtime.o" "$TMP/entry.o"
mv "$OUT.tmp.$$" "$OUT"
echo "Built freestanding native compiler: $OUT"
