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

TMP=$(mktemp -d "${TMPDIR:-/tmp}/tersus-boot.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

"$CLANG" -O2 -ffreestanding -fno-builtin -Wno-override-module -c "$RUNTIME_SEED" -o "$TMP/runtime.o"
"$CLANG" -O2 -ffreestanding -fno-builtin -Wno-override-module -c "$HERE/entry_fast.ll" -o "$TMP/entry.o"
"$CLANG" -O2 -ffreestanding -fno-builtin -Wno-override-module -c "$TERSUS_SEED" -o "$TMP/tersus.o"
"$CLANG" -nostdlib -static -o "$OUT.tmp.$$" "$TMP/tersus.o" "$TMP/runtime.o" "$TMP/entry.o"
mv "$OUT.tmp.$$" "$OUT"
echo "Built freestanding native compiler: $OUT"
