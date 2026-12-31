#!/usr/bin/env python3
"""Exercise real [PROF] formatting and every allocation column, not timing."""
import os
import re
import signal
import subprocess
import sys
import tempfile
from pathlib import Path


compiler = Path(sys.argv[1]).resolve()
source = Path(__file__).with_suffix('.tersus').resolve()
root = source.parents[2]
na = '(allocs=n/a; unavailable)'


def run(args, timeout=360):
    # `run` executes a separate ELF. Killing just the compiler can leave that
    # child blocked in a futex with our captured pipes still open.
    group = os.getpgrp()
    supervised = (os.environ.get('TERSUS_INTEGRATION_WORKER_ACTIVE') == '1'
                  and os.environ.get('TERSUS_WORKER_PGID') == str(group)
                  and group == os.getsid(0))
    with subprocess.Popen(args, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, start_new_session=not supervised) as proc:
        try:
            out, err = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            # In a private lane the inner deadline must also stop the worker;
            # the supervisor attributes the signal and resumes the remaining IDs.
            if supervised:
                os.killpg(group, signal.SIGKILL)
            else:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
            raise
        if proc.returncode or out != '0\n':
            raise AssertionError(f'{args}: {proc.returncode}\n{out}\n{err}')
        return err


def check(path, flags, expected):
    err = run([compiler, '--package-root', f'data={root / "lib/data"}', *flags, 'run', path])
    rows = re.findall(r'^\[PROF:TEST\] (\w+): \d+ms (.*)$', err, re.M)
    if rows != expected:
        raise AssertionError(f'{flags}: expected {expected}\n{err}')


if __name__ == '__main__':
    # Each spawn adds a 24-byte job (16-byte aligned header + 8-byte payload,
    # freed by the child) and an 8-byte result (freed by the parent). The
    # caller, nested pair and unrelated worker do one, two and two payloads
    # respectively. Only the process sees all five.
    check(source, [], [
        ('serial', '(allocs=5 bytes=3328276 frees=5 large=2/3197153)'),
        ('leaf', '(allocs=7 bytes=3328308 frees=6 large=2/3197153)'),
        ('joined', '(allocs=19 bytes=9984892 frees=19 large=6/9591459)'),
        ('process', '(allocs=29 bytes=16641444 frees=29 large=10/15985765)'),
        ('reset', na), ('toggle', na),
    ])
    check(source, ['--freestanding-checked'], [('serial', na)])
    with tempfile.TemporaryDirectory() as tmp:
        hosted = Path(tmp) / 'hosted.tersus'
        hosted.write_text(source.read_text().replace('return test();', '''
extern fn abs(x: I64) -> I64 [{ }] [{ affirm return >= 0; }];
if abs(0 - 3) != 3 { return 14; };
return test();'''))
        check(hosted, [], [('serial', na)])
    print('ALLOC_ATTRIBUTION_OK')
