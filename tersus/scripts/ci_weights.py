#!/usr/bin/env python3
"""Expand relative case and suite costs over `tersus test --list tests/corpus` for --weights."""

import sys


# Individual >= 10 s outliers, relative to the non-outlier case mean (740.9 ms).
# Isolating extreme cases prevents one slow example from sitting beside ~320
# other cases on a single lane. See tools/test/README.md.
CASE_COST = {
    'tests/corpus/examples.tests::examples/hashmap.tersus': 21,
    'tests/corpus/examples.tests::examples/max_flow.tersus': 402,
}

# Rounded non-outlier file mean / non-outlier corpus mean, at least five samples.
COST = {
    'allocators': 2,
    'arc': 2,
    'async_await': 4,
    'async_blocks': 3,
    'async_channel': 5,
    'async_core': 4,
    'async_generics_traits': 4,
    'async_io': 6,
    'async_locks': 5,
    'async_postconditions': 4,
    'async_proofs': 5,
    'bitset': 2,
    'fs': 2,
    'future': 2,
    'hashmap': 2,
    'hashset': 2,
    'heterogeneous_containers': 2,
    'interner_multimap': 2,
    'lock_order': 2,
    'obligations': 2,
    'prelude_generic_traits': 3,
    'property': 2,
    'stdlib_laws_traits': 3,
    'sync': 2,
    'testing': 3,
    'testing_allocation': 3,
    'testing_diff': 3,
    'thread_pool': 3,
    'time': 2,
}


if __name__ == '__main__':
    case_costs = {case_id.encode(): cost for case_id, cost in CASE_COST.items()}
    costs = {f'tests/corpus/{stem}.tests'.encode(): cost for stem, cost in COST.items()}
    for line in sys.stdin.buffer:
        if line.endswith(b'\r\n'):
            key = line[:-2]
        elif line.endswith(b'\n'):
            key = line[:-1]
        else:
            key = line
        if not key or b'\r' in key:
            raise SystemExit(f'ci_weights: invalid test ID line: {line!r}')
        cost = case_costs.get(key)
        if cost is None:
            path = key.partition(b'::')[0]
            cost = costs.get(path, 1)
        sys.stdout.buffer.write(b'%d\t%s\n' % (cost, key))
