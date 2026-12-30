#!/usr/bin/env python3
"""Bridge the native test runner's list and batch protocol to run_integration.py."""

import os
import subprocess
import sys
import time
from pathlib import Path

# The native runner invokes this script without -B, even for discovery.
if __name__ == '__main__':
    sys.dont_write_bytecode = True

import run_integration as runner

MAX_BATCH_BYTES = 64 * 1024
MAX_DETAIL_BYTES = 16 * 1024


def suite_names(compiler):
    names = {}
    for bucket in runner.manifest(compiler):
        for lane in bucket.lanes:
            for suite in lane.suites:
                key = f'integration::{suite.name}'.encode('ascii')
                if key in names:
                    raise ValueError(f'duplicate integration ID: {key!r}')
                names[key] = suite.name
    return names


def read_batch(source, names):
    data = source.read(MAX_BATCH_BYTES + 1)
    if len(data) > MAX_BATCH_BYTES:
        raise ValueError('integration batch too large')
    if not data:
        raise ValueError('empty integration batch')
    # Validate the whole request before starting even the first warmup. Bare
    # suite names can select multiple variants in the underlying runner.
    keys = data.removesuffix(b'\n').split(b'\n')
    for key in keys:
        if key not in names:
            raise ValueError(f'invalid integration ID: {key[:100]!r}')
    return keys


def run_suite(compiler, name):
    cmd = [sys.executable, runner.__file__, '--compiler', compiler, '--', name]
    start = time.monotonic_ns()
    tail = b''
    with subprocess.Popen(cmd, cwd=runner.ROOT, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env=dict(os.environ, TERSUS_INTEGRATION_WORKER_ACTIVE='1')) as child:
        while chunk := child.stdout.read(MAX_DETAIL_BYTES):
            tail = (tail + chunk)[-MAX_DETAIL_BYTES:]
        status = child.wait()
    elapsed = (time.monotonic_ns() - start) // 1_000_000
    return ('F', elapsed, tail) if status else ('P', elapsed, b'')


def main():
    if len(sys.argv) != 3 or sys.argv[2] not in ('--list', '--batch'):
        raise ValueError('usage: integration_worker.py /absolute/compiler (--list | --batch)')
    _, compiler, mode = sys.argv
    if not Path(compiler).is_absolute():
        raise ValueError('expected an absolute compiler path')
    if os.environ.get('TERSUS_INTEGRATION_WORKER_ACTIVE'):
        raise ValueError('recursive integration worker invocation')
    names = suite_names(compiler)
    output = sys.stdout.buffer
    if mode == '--list':
        for key in names:
            output.write(key + b'\n')
        return

    if not Path(compiler).is_file() or not os.access(compiler, os.X_OK):
        raise ValueError(f'compiler is not executable: {compiler}')
    for key in read_batch(sys.stdin.buffer, names):
        result, elapsed, detail = run_suite(compiler, names[key])
        output.write(f'{result} {elapsed} {len(detail)}\n'.encode('ascii'))
        output.write(key + b'\n' + detail)
        output.flush()


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f'integration_worker: {exc}')
