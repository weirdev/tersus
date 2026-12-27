#!/usr/bin/env bash
# Run from tersus/ with a checked freestanding compiler and its normal environment.
set -euo pipefail
compiler=${1:-./tersus}
example=examples/async_file_copy.tersus
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

"$compiler" --freestanding-checked build "$example" -o "$scratch/copier"
fixture=$(timeout 30 "$scratch/copier")
printf '%s\n' "$fixture"
[[ "$fixture" == $'ASYNC_FILE_COPY_OK\n0' ]]
python3 - "$scratch" <<'PY'
from pathlib import Path
import os
import subprocess
import sys

root = Path(sys.argv[1])
copy = root / "copier"
source, target = root / "source", root / "target"
for size in (0, 1, 65536, 65537, 2 * 65536, 5 * 65536 + 257):
    # Include all Byte values and vary each chunk's starting byte.
    data = bytes((i * 17 + i // 65536) % 256 for i in range(size))
    source.write_bytes(data)
    copied = subprocess.run([copy, source, target], check=True, capture_output=True, timeout=30)
    assert copied.stdout == b"0\n" and not copied.stderr, copied
    assert target.read_bytes() == data, size
    target.unlink()

os.link(source, target)
refused = subprocess.run([copy, source, target], check=True, capture_output=True, timeout=30)
# Tersus prints the entry point's Int return value; it is not the OS exit status.
assert refused.stdout == b"async copy failed\n1\n" and not refused.stderr, refused
assert source.read_bytes() == data == target.read_bytes()
print("ASYNC_FILE_COPY_CLI_OK (6 sizes, hard-link overwrite refused)")
PY
