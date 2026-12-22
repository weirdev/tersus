#!/usr/bin/env python3
"""Exercise the built mir_passes_and_cli fixture under child-only Linux limits.

From tersus/, use the integration package roots with `build` instead of `run`
and `-o /tmp/mir-test`, then run this script with /tmp/mir-test as its argument.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


# The last frame runs inline. Even the error cases must join every started worker.
ATTEMPTS = {"ordered": 3, "competing": 3, "refusal": 1, "token": 1, "header": 1}
STACK = (256 << 20) + 4096


def check(binary, policy, case, capacity):
    # Checked frees retain protected pages, so limit one parse per child. Leave
    # the same 128 MiB for the fixture beyond the allowed 256 MiB worker stacks.
    limit_mib = 128 + 256 * capacity
    with tempfile.TemporaryDirectory() as tmp:
        trace = Path(tmp) / "syscalls"
        result = subprocess.run(
            ["strace", "-qq", "-e", "trace=mmap,munmap,clone", "-o", str(trace),
             "prlimit", f"--as={limit_mib << 20}", "--", str(binary),
             "--handoff-only", policy, case],
            capture_output=True, timeout=60,
        )
        calls = trace.read_text().splitlines()
    if (result.returncode or result.stderr or
            result.stdout != f"PASS {policy} {case}\n".encode()):
        raise AssertionError((policy, case, limit_mib, result))
    started = sum(bool(re.fullmatch(r"clone\(.*\)\s+= [1-9]\d*", line)) for line in calls)
    denied = sum(line.startswith(f"mmap(NULL, {STACK},") and "ENOMEM" in line for line in calls)
    freed = sum(bool(re.fullmatch(rf"munmap\(0x[0-9a-f]+, {STACK}\)\s+= 0", line)) for line in calls)
    expected = min(capacity, ATTEMPTS[case])
    print(policy, case, limit_mib, "MiB:", started, "launched,", denied, "denied,", freed, "released")
    if (started, denied, freed) != (expected, ATTEMPTS[case] - expected, expected):
        raise AssertionError("unexpected launch or stack cleanup counts")


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve(strict=True)
    for policy in ("drop", "keep"):
        for case in ATTEMPTS:
            for capacity in range(4):
                check(exe, policy, case, capacity)
    print("PASS 40 handoff controls")
