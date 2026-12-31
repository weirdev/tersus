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


def function(*blocks, equalities=(), applications=(), orders=(), different=(), variants=(), differences=()):
    # Entry 10, initial context, local bindings, term/local limits, blocks.
    return [
        10,
        len(equalities), *(v for pair in equalities for v in pair),
        len(applications), *(v for app in applications for v in app),
        0,  # constants
        len(orders), *(v for o in orders for v in o),
        len(different), *(v for d in different for v in d),
        len(variants), *(v for vf in variants for v in vf),
        0,  # fieldFunctions
        0,  # constructorFunctions
        0,  # constructorFields
        len(differences), *(v for df in differences for v in df),
        0, 100_000, 0, len(blocks),
        *(v for block in blocks for v in block),
    ]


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
assert "slice" in result["visit"]["crowding"]["caps_hit"]
assert result["visit"]["crowding"]["slice"]["capped"]
assert result["visit"]["crowding"]["slice"]["top_hubs"]
scoped_diag = diagnose(scoped)
assert scoped_diag["visit"]["goal"] is None
assert scoped_diag["visit"]["crowding"]["inner_goal"] == {"kind": "equal", "left": 1, "right": 2}
assert diagnose(deep_only)["visit"]["deep"] == "not_requested"
assert diagnose(deep_only, 10, 1, deep=1)["visit"] is None
assert diagnose(deep_only)["visit"]["stored_facts"]["state_counts"]["equalities"] == 501

# B1: A check proved at rung 64 (below lastRung=1024) whose small rung capped
# a heavy sibling term must emit crowding=None (no false caps_hit: ["slice"]).
small_rung_eqs = [(1, 2), *((1, n) for n in range(10, 30))]
small_rung = function(block(10, [check(1, 2)]), equalities=small_rung_eqs)
assert run(1, *small_rung) == "0 0 -1 -1 -1\n" + BASE_SUFFIX
sr_diag = diagnose(small_rung, 10, 0)
assert sr_diag["visit"]["default"] == "proved"
assert sr_diag["visit"]["trace"]["proved_rung"] == 64
assert sr_diag["visit"]["trace"]["slice_capped"] is True
assert sr_diag["visit"]["crowding"] is None

# B3: Exact termCost() = 2 admission costs: 5 for eq/order/different/difference,
# 3 + 2 * arity for applications, and 3 for variants.
b3_payload = function(
    block(10, [check(1, 2)]),
    equalities=[(1, 3)],
    applications=[(9, 1, 10, 2, 1, 11)],  # symbol 10, arity 2 -> cost 3 + 2*2 = 7
    orders=[(1, 4, 0)],
    different=[(1, 5)],
    variants=[(1, 7, 8, 1)],
    differences=[(1, 6, 0, 1)],
)
b3_diag = diagnose(b3_payload)
b3_sl = b3_diag["visit"]["crowding"]["slice"]
assert b3_sl["by_kind"] == {
    "equalities": 1, "applications": 1, "orders": 1,
    "different": 1, "variants": 1, "differences": 1, "constants": 0,
}
assert sum(o["facts"] for o in b3_sl["by_origin"]) == 6
assert sum(o["admitted_cost"] for o in b3_sl["by_origin"]) == 5 + 7 + 5 + 5 + 3 + 5

# B5: Exact slice.top_hubs[*].skipped_by_cap — a hop-0 goal hub expanded at
# hop 0 (weight 305 <= 1024) has skipped_by_cap=False, while a hop-1 frontier
# hub rejected by admitted + weight > 1024 (weight 1005) has skipped_by_cap=True.
b5_eqs = [(1, 3), *((1, n) for n in range(100, 160)), *((3, n) for n in range(200, 400))]
b5_payload = function(block(10, [check(1, 2)]), equalities=b5_eqs)
b5_diag = diagnose(b5_payload)
b5_cr = b5_diag["visit"]["crowding"]
assert "slice" in b5_cr["caps_hit"]
assert b5_cr["slice"]["capped"] is True
hubs_by_term = {h["term"]: h for h in b5_cr["slice"]["top_hubs"]}
assert 3 in hubs_by_term and hubs_by_term[3]["skipped_by_cap"] is True
assert 1 in hubs_by_term and hubs_by_term[1]["skipped_by_cap"] is False

# Sibling-branch fact-span isolation & branch-join rebasing:
# Block 10 adds pre-branch equality (1, 10) then branches to block 20 (yes) and block 30 (no).
# Block 20 adds 4 equalities on term 1 and succeeds; block 30 adds 1 equality on term 1 and fails.
# Rewinding/restoring spans per arrival must attribute block 30's facts to blocks 10 and 30 only,
# never leaking sibling block 20.
def assume_eq(left, right):
    return (12, 0, 1, left, 1, right)


sibling_fork = function(
    block(
        10,
        [assume_eq(1, 10)],
        end=(
            2, 20, 30,
            1, *assume_eq(1, 20),
            1, *assume_eq(1, 30),
        ),
    ),
    block(20, [assume_eq(1, 21), assume_eq(1, 22), assume_eq(1, 23), assume_eq(1, 24)]),
    block(30, [assume_eq(1, 31), check(1, 2)]),
)
sf_diag = diagnose(sibling_fork)
assert sf_diag["normal"] == {"code": 1, "hints": 0, "block": 30, "step": 1}
sf_blocks = {o["block"] for o in sf_diag["visit"]["crowding"]["slice"]["by_origin"]}
assert 20 not in sf_blocks, sf_diag["visit"]["crowding"]["slice"]["by_origin"]
assert 30 in sf_blocks and 10 in sf_blocks, sf_diag["visit"]["crowding"]["slice"]["by_origin"]

# Diamond join: blocks 20 and 30 both jump to block 40 (which adds an equality and jumps to block 50).
# Pre-branch fact (1, 10) keeps block 10 origin; joined fact (1, 99) shared by both arms is
# attributed to block 40 branch_join, with zero leakage from block 20 or block 30.
diamond_join = function(
    block(
        10,
        [assume_eq(1, 10)],
        end=(
            2, 20, 30,
            0,
            0,
        ),
    ),
    block(20, [assume_eq(1, 99), assume_eq(1, 21)], end=(1, 40)),
    block(30, [assume_eq(1, 99), assume_eq(1, 31)], end=(1, 40)),
    block(40, [assume_eq(1, 41), check(1, 2)], end=(1, 50)),
    block(50, []),
)
dj_diag = diagnose(diamond_join)
assert dj_diag["normal"] == {"code": 1, "hints": 0, "block": 40, "step": 1}
dj_origins = dj_diag["visit"]["crowding"]["slice"]["by_origin"]
dj_blocks = {o["block"] for o in dj_origins}
assert 20 not in dj_blocks and 30 not in dj_blocks, dj_origins
assert 10 in dj_blocks, dj_origins
assert any(o["block"] == 40 and o["phase"] == "branch_join" for o in dj_origins), dj_origins
assert any(o["block"] == 40 and o["phase"] == "block_step" for o in dj_origins), dj_origins

# E2c RequireVariant (tag 19 with IsVariant predicate) + legacy tag 14 + deep retry on hub-capped predicate.
def function_full(*blocks, equalities=(), applications=(), constants=()):
    app_flat = []
    for app_id, sym_id, args in applications:
        app_flat.extend([app_id, 1, sym_id, len(args), *args])
    const_flat = []
    for cid, kind_tag, val in constants:
        const_flat.extend([cid, kind_tag, 0, val])
    return [
        10,
        len(equalities), *(v for pair in equalities for v in pair),
        len(applications), *app_flat,
        len(constants), *const_flat,
        *([0] * 7),
        0, 100_000, 0,
        len(blocks), *(v for b in blocks for v in b),
    ]


# Positive tag 19: IsVariant(pred=50)(obj=10) == true (const 20) directly proves RequireVariant and records VariantFact.
rv_pos = function_full(
    block(10, [(19, 1, 10, 40, 41, 50), (19, 1, 10, 40, 41, 50)]),
    equalities=[(30, 20)],
    applications=[(30, 50, [10])],
    constants=[(20, 1, 1)],
)
assert run(1, *rv_pos) == "0 0 -1 -1 -1\n" + BASE_SUFFIX

# Negative tag 19: IsVariant(pred=50)(obj=10) == false (const 21) must NOT prove RequireVariant.
rv_false = function_full(
    block(10, [(19, 1, 10, 40, 41, 50)]),
    equalities=[(30, 21)],
    applications=[(30, 50, [10])],
    constants=[(20, 1, 1), (21, 1, 0)],
)
assert run(1, *rv_false) == "1 0 10 0 0\n" + BASE_SUFFIX
rv_false_diag = diagnose(rv_false, deep=1)
assert rv_false_diag["normal"] == {"code": 1, "hints": 0, "block": 10, "step": 0}
assert rv_false_diag["visit"]["default"] == "unproved"
assert rv_false_diag["visit"]["deep"] == "unproved"

# Legacy tag 14 (no predicate) remains decoded cleanly and fails closed without VariantFact.
rv_legacy = function_full(
    block(10, [(14, 1, 10, 40, 41)]),
    equalities=[(30, 20)],
    applications=[(30, 50, [10])],
    constants=[(20, 1, 1)],
)
assert run(1, *rv_legacy) == "1 0 10 0 0\n" + BASE_SUFFIX

# Hub-capped tag 19: propagates LimitHints (sliceCapped=1) and succeeds under deep slice retry.
rv_hubs = [(30, 20), *((30, n) for n in range(100, 350)), *((20, n) for n in range(1000, 1250))]
rv_deep = function_full(
    block(10, [(19, 1, 10, 40, 41, 50)]),
    equalities=rv_hubs,
    applications=[(30, 50, [10])],
    constants=[(20, 1, 1)],
)
assert run(1, *rv_deep) == "1 1 10 0 0\n" + BASE_SUFFIX
rv_deep_diag = diagnose(rv_deep, deep=1)
assert rv_deep_diag["normal"] == {"code": 1, "hints": 1, "block": 10, "step": 0}
assert rv_deep_diag["visit"]["default"] == "unproved"
assert rv_deep_diag["visit"]["deep"] == "proved"
assert rv_deep_diag["visit"]["trace"]["slice_capped"]
print("validator proof diagnostics: passed")
