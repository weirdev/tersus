#!/usr/bin/env python3
"""Convert runner --format jsonl output on stdin to a weights file on stdout."""

import json
import sys


def main():
    totals = {}
    for number, line in enumerate(sys.stdin.buffer, 1):
        try:
            result = json.loads(line)
            name = result["name"]
            ms = result["elapsedMs"]
            status = result["status"]
            if not isinstance(name, str) or not name or "\n" in name or "\r" in name:
                raise ValueError("expected a nonempty, single-line name")
            name.encode("utf-8")
            if type(ms) is not int or not 0 <= ms <= 2**63 - 1:
                raise ValueError("expected nonnegative Int elapsedMs")
            if status not in ("pass", "fail", "skip", "timeout", "crash", "error"):
                raise ValueError("unknown result status")
        except (KeyError, TypeError, ValueError) as error:
            sys.exit(f"stdin:{number}: invalid test result: {error}")
        if status != "skip":
            total, count = totals.get(name, (0, 0))
            totals[name] = (total + ms, count + 1)

    # Aggregate repeats before emitting anything: a malformed run cannot yield a valid prefix.
    for name, (total, count) in sorted(totals.items()):
        ms = (total + count - 1) // count
        sys.stdout.buffer.write(f"{ms}\t{name}\n".encode("utf-8"))


if __name__ == "__main__":
    main()
