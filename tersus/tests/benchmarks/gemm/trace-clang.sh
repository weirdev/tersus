#!/bin/sh
# Capture the actual native ThinLTO link, not a separate clang -S approximation.
set -eu
for arg do
    if [ "$arg" = '-Wl,--lto-O3' ]; then
        exec "$GEMM_CLANG" "$@" -Wl,-mllvm,-print-after=loop-vectorize 2> "$GEMM_TRACE"
    fi
done
exec "$GEMM_CLANG" "$@"
