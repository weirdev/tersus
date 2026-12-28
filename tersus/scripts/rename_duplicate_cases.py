#!/usr/bin/env python3
"""One-time migration: give every member of a duplicate CASE group a literal name."""

import argparse
from collections import Counter
from io import BytesIO
from pathlib import Path


def headers(data):
    """Yield (name offset, name, kind); never scan the contents of a blob."""
    src = BytesIO(data)
    while line := src.readline():
        if line == b"\n" or line.startswith(b"#"):
            continue
        if not line.startswith(b"CASE ") or not line.endswith(b"\n"):
            raise ValueError(f"expected CASE at byte {src.tell() - len(line)}")
        start = src.tell() - len(line) + 5
        name = line[5:-1]
        kind = None
        while (field := src.readline()) not in (b"END\n", b"END"):
            if field.startswith(b"KIND "):
                kind = field[5:].rstrip(b"\n")
            elif field == b"OPT no-prelude\n" or field.startswith(b"EXIT "):
                continue
            elif field.startswith((b"OPT arg ", b"EXPECT ", b"STDIN ", b"SOURCE ", b"FILE ", b"DATA ")):
                n = int(field.rsplit(b" ", 1)[1])
                if n < 0 or len(src.read(n)) != n:
                    raise ValueError(f"bad blob in {name!r}")
                # Match readBlob: some old suites include the LF in the count.
                if data[src.tell():src.tell() + 1] == b"\n":
                    src.read(1)
            else:
                raise ValueError(f"unexpected field {field!r} in {name!r}")
        if not kind:
            raise ValueError(f"missing KIND in {name!r}")
        yield start, name, kind


def migrate(data):
    cases = list(headers(data))
    counts = Counter(name for _, name, _ in cases)
    serial = Counter()
    edits = []
    for pos, name, kind in cases:
        if counts[name] > 1:
            serial[name, kind] += 1
            suffix = b" [%s %02d]" % (kind, serial[name, kind])
            edits.append((pos + len(name), suffix))
    out = bytearray(data)
    for offset, suffix in reversed(edits):
        out[offset:offset] = suffix
    if len({name for _, name, _ in headers(out)}) != len(cases):
        raise ValueError("generated name collision; rename manually")
    return bytes(out), len(edits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="apply instead of checking")
    args = parser.parse_args()
    corpus = Path(__file__).resolve().parents[1] / "tests/corpus"
    total = 0
    for path in sorted(corpus.glob("*.tests")):
        updated, count = migrate(path.read_bytes())
        if count:
            print(f"{path.name}: {count}")
            if args.write:
                path.write_bytes(updated)
            total += count
    print(f"{total} duplicate case names {'renamed' if args.write else 'to rename'}")
    return 1 if total and not args.write else 0


if __name__ == "__main__":
    raise SystemExit(main())
