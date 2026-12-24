#!/usr/bin/env python3
"""Exercise the raw validator protocol with a built validator executable."""
import json
import subprocess
import sys


def run_with(binary, *values):
    return subprocess.check_output(
        [binary], input=(" ".join(map(str, values)) + "\n").encode()
    ).decode()


PROOF_BIN, BATCH_BIN = sys.argv[1:]


def run(*values):
    got = run_with(PROOF_BIN, *values)
    if values[0] >= 0:
        assert got == run_with(BATCH_BIN, *values)
    return got


def function(*blocks, equalities=()):
    # Entry 10, initial context, local bindings, term/local limits, blocks.
    return [10, len(equalities), *(v for pair in equalities for v in pair),
            *([0] * 9), 0, 100_000, 0, len(blocks),
            *(v for block in blocks for v in block)]


def block(block_id, steps, end=(0,)):
    return [block_id, len(steps), *(v for step in steps for v in step), *end]


def check(left, right, relation=0, quiet=0):
    return (11, relation, 1, left, 1, right, quiet)


def diagnose(payload, block_id=-1, step=-1, deep=0):
    return json.loads(run(-1, 1, block_id, step, deep, *payload))


BASE_SUFFIX = "0\n"  # Historical implicit output of the validator program entry.
assert run(0) == "0 0 -1 -1 -1\n" + BASE_SUFFIX
assert run(0, 0) == "2 0 -1 -1 0\n" + BASE_SUFFIX
failed = function(block(10, [check(9, 9), check(1, 2)]), equalities=[(1, 3)])
assert run(1, *failed) == "1 0 10 1 0\n" + BASE_SUFFIX
assert run_with(BATCH_BIN, -1, 1, -1, -1, 0, *failed) == "2 0 -1 -1 0\n" + BASE_SUFFIX
result = diagnose(failed, deep=1)
assert result["version"] == 1
assert result["status"] == "selected"
assert result["normal"] == {"code": 1, "hints": 0, "block": 10, "step": 1}
visit = result["visit"]
assert (visit["kind"], visit["block"], visit["step"]) == ("step", 10, 1)
assert visit["default"] == visit["deep"] == "unproved"
assert visit["goal"] == {"kind": "equal", "left": 1, "right": 2}
assert [1, 3] in visit["stored_facts"]["equalities"]
assert [1, 2] not in visit["stored_facts"]["equalities"]
assert visit["trace"]["slice_operations"] > 0
assert diagnose(failed, 10, 0)["visit"]["default"] == "proved"
assert diagnose(failed, 10, -1)["visit"] is None

proved = function(block(10, [check(1, 1)]))
assert run(1, *proved) == "0 0 -1 -1 -1\n" + BASE_SUFFIX
assert diagnose(proved)["status"] == "no_failure"
assert diagnose(proved, 10, -1)["visit"]["kind"] == "boundary"
assert diagnose(proved, 10, 1)["visit"] is None
assert diagnose([*proved, 55])["status"] == "malformed"
assert diagnose([*proved, *proved])["status"] == "malformed"
assert diagnose([], 0, -1)["status"] == "malformed"
assert diagnose(proved, -1, 0)["status"] == "malformed"
assert diagnose(proved, deep=2)["status"] == "malformed"
assert json.loads(run(-1, 2))["status"] == "malformed"

# The printed step is 0 in both cases. Neither represents a top-level Check
# in block 10: one is an arm-local check, the other wraps a scoped list.
branch = function(block(10, [check(8, 8)], (2, 11, 12, 1, *check(1, 2), 0)),
                  block(11, []), block(12, []))
scoped = function(block(10, [(17, 1, *check(1, 2))]))
# A legacy loop entry invariant is also encoded as a separate step list.
loop_end = (4, 12, 11, 2, 10, 11, 1, *check(1, 2), 0, 0, 0,
            0, 1, 1, 1, 2, 1, 3, 0, 1, 3, 1, 4, 0, 0)
loop = function(block(10, [check(8, 8)], loop_end),
                block(11, [], (1, 10)), block(12, []))
for payload in (branch, scoped, loop):
    assert run(1, *payload) == "1 0 10 0 0\n" + BASE_SUFFIX
    result = diagnose(payload, deep=1)
    assert result["status"] == "partial"
    visit = result["visit"]
    assert visit is None or visit["goal"] is None
assert diagnose(branch, 10, 0)["visit"]["default"] == "proved"
assert diagnose(branch, 10, -1)["visit"]["kind"] == "boundary"

# Both endpoints are too heavy for the default slice, but the enlarged slice
# can open one hub and find the equality. The next step must remain unreached.
hubs = [(1, 2), *((1, n) for n in range(100, 350)),
        *((2, n) for n in range(1000, 1250))]
deep_only = function(block(10, [check(1, 2), check(3, 4)]), equalities=hubs)
assert run(1, *deep_only) == "1 1 10 0 0\n" + BASE_SUFFIX
result = diagnose(deep_only, deep=1)
assert result["normal"] == {"code": 1, "hints": 1, "block": 10, "step": 0}
assert result["visit"]["default"] == "unproved"
assert result["visit"]["deep"] == "proved"
assert result["visit"]["trace"]["slice_capped"]
assert diagnose(deep_only)["visit"]["deep"] == "not_requested"
assert diagnose(deep_only, 10, 1, deep=1)["visit"] is None
assert diagnose(deep_only)["visit"]["stored_facts"]["state_counts"]["equalities"] == 501
print("validator proof diagnostics: passed")
