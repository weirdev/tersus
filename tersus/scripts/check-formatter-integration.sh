#!/usr/bin/env bash
# Offline runner for the 8 unit-level formatter integration fixtures.
# CI runs tests/integration/formatter_cli.py as the end-to-end smoke check;
# run this script locally when modifying lib/parser/ or the formatter.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
COMPILER="$(realpath -- "${1:-$ROOT/tersus}")"
cd "$ROOT"

for name in trivia imports contracts headers lists conditionals marker source; do
    echo "=== formatter_${name} ==="
    "$COMPILER" -O1 \
        --package-root data="$ROOT/lib/data" \
        --package-root parser="$ROOT/lib/parser" \
        --freestanding-checked \
        run "tests/integration/formatter_${name}.tersus"
done
echo "ALL_FORMATTER_INTEGRATION_OK"
