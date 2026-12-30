#!/usr/bin/env python3
"""Expand relative suite costs over `tersus test --list tests/corpus` for --weights."""

import sys


# Rounded file mean / corpus mean, at least five samples. See tools/test/README.md.
COST = {
    'allocators': 2,
    'async_await': 4,
    'async_blocks': 3,
    'async_channel': 4,
    'async_core': 5,
    'async_generics_traits': 4,
    'async_io': 5,
    'async_locks': 4,
    'async_postconditions': 3,
    'async_proofs': 4,
    'bitset': 2,
    'fs': 2,
    'future': 2,
    'hashmap': 2,
    'hashset': 2,
    'heterogeneous_containers': 2,
    'interner_multimap': 2,
    'io': 2,
    'lock_order': 2,
    'obligations': 2,
    'prelude_generic_traits': 3,
    'property': 3,
    'sync': 2,
    'testing': 4,
    'testing_allocation': 4,
    'testing_diff': 4,
    'thread_pool': 4,
    'time': 2,
}


if __name__ == '__main__':
    costs = {f'tests/corpus/{stem}.tests'.encode(): cost for stem, cost in COST.items()}
    for line in sys.stdin.buffer:
        path = line.partition(b'::')[0]
        sys.stdout.buffer.write(b'%d\t%s' % (costs.get(path, 1), line))
