#!/usr/bin/env python3
"""Verify that actual ThinLTO entry code retains the top-level source line."""

import os
import re
import sys
import tempfile
from pathlib import Path

from profile_build import run


def main(compiler, tmp):
    repo = Path(__file__).resolve().parents[2]
    env = {**os.environ, 'TERSUS_PROFILE_BUILD': '1'}
    src = tmp / 'entry.tersus'
    src.write_text('// The next statement executes in the native entry path.\nwriteByte(84u8);\nreturn 0;\n')
    exe = tmp / 'entry'
    run([compiler, '--repo-root', repo, 'build', src.name, '-O3', '--lto=thin', '-o', exe.name], cwd=tmp, env=env)
    assert run([exe]) == 'T0\n'

    # A row on an orphaned @tersus_main definition does not cover code that
    # runs from _start. Require a nonterminal row in the linked entry path.
    ranges = []
    for addr, size in re.findall(r'^([0-9a-f]+) ([0-9a-f]+) [Tt] (?:main|tersus_entry_thunk)(?:\.llvm\.\S+)?$',
                                 run(['nm', '-S', '--defined-only', exe]), re.M):
        start = int(addr, 16)
        ranges.append((start, start + int(size, 16)))
    assert ranges, 'missing linked entry function range'
    table = run(['llvm-dwarfdump', '--debug-line', exe])
    for addr, flags in re.findall(r'^0x([0-9a-f]+)\s+2\s+\d+(.*)$', table, re.M):
        if 'end_sequence' not in flags and any(lo <= int(addr, 16) < hi for lo, hi in ranges):
            lookup = run(['llvm-dwarfdump', f'--lookup=0x{addr}', exe])
            if re.search(r'Line info: file [^\n]*entry\.tersus[^\n]*line 2\b', lookup):
                return
    raise AssertionError('no native entry PC maps to the executed entry.tersus:2 statement')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='tersus-entry-profile-') as name:
        main(Path(sys.argv[1]).resolve(), Path(name))
    print('profile-entry: executed top-level source line survived ThinLTO')
