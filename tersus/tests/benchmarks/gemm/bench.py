#!/usr/bin/env python3
"""Audit both GEMMs, then optionally time their kernels on one logical CPU."""
import argparse
import json
import os
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from inspect_loop import inspect_loops

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MASK = (1 << 64) - 1


def build_tersus(compiler, tmp, trace=None):
    src = HERE / 'gemm.tersus'
    bins = {key: tmp / key for key in ('native', 'default')}
    subprocess.run([compiler, 'build', src, '-o', bins['default']], cwd=ROOT, check=True, timeout=300)
    native = [compiler, 'build', src, '-o', bins['native'], '-O3', '--lto=thin', '--target-cpu=native']
    if trace is None:
        subprocess.run(native, cwd=ROOT, check=True, timeout=300, env=dict(os.environ, TERSUS_THINLTO_JOBS='2'))
        return bins
    wrapper = HERE / 'trace-clang.sh'
    clang = shutil.which(os.environ.get('TERSUS_CLANG', 'clang'))
    if not clang:
        raise RuntimeError('Clang not found')
    # Parallel LLVM dumps can interleave lines from separate ThinLTO modules.
    env = dict(os.environ, TERSUS_CLANG=str(wrapper), TERSUS_THINLTO_JOBS='1',
               GEMM_CLANG=clang, GEMM_TRACE=str(trace))
    try:
        subprocess.run(native, cwd=ROOT, env=env, check=True, timeout=300)
    except subprocess.CalledProcessError:
        if trace.exists():
            print(trace.read_text()[-2000:], file=sys.stderr)
        raise
    return bins


def values(n, seed):
    out = []
    for _ in range(n * n):
        seed = (seed * 6364136223846793005 + 1442695040888963407) & MASK
        out.append((seed >> 40) - 8388608)
    return out


def reference(n, seed):
    # Each partial sum fits in 53 bits at the audit sizes. Scale once, exactly.
    a, b = values(n, seed), values(n, seed ^ 0x13579bdf2468ace0)
    digest = 0xcbf29ce484222325
    result = []
    for i in range(n):
        for j in range(n):
            total = sum(a[i*n + k] * b[k*n + j] for k in range(n))
            bits, = struct.unpack('<q', struct.pack('<d', total * 2.0**-46))
            digest = ((digest ^ bits) * 0x100000001b3) & MASK
            result.append(bits)
    return [digest if digest < 1 << 63 else digest - (1 << 64), *result]


def run(exe, n, seed, mode):
    start = time.perf_counter_ns()
    data = subprocess.check_output([exe, str(n), str(seed), mode], timeout=180)
    wall = time.perf_counter_ns() - start
    return [int(x) for x in data.splitlines()], wall


def audit(bins):
    for n, seed in ((32, 0), (64, 12345), (96, 987654321)):
        expected = reference(n, seed)
        for name, exe in bins.items():
            actual, _ = run(exe, n, seed, 'audit')
            if len(actual) != len(expected):
                raise AssertionError((name, n, 'wrong output length', len(actual)))
            for i, (x, y) in enumerate(zip(actual, expected)):
                if x != y:
                    raise AssertionError((name, n, seed, 'digest' if i == 0 else i - 1, x, y))
        print(f'{n}x{n}: digest and every cell match the integer oracle', file=sys.stderr)


def require_affinity(cpu):
    if os.sched_getaffinity(0) != {cpu}:
        raise SystemExit(f'CPU affinity is not confined to CPU {cpu}; refusing to report timings')


def samples(bins, n, trials):
    rows = []
    digest = None
    for trial in range(trials + 1):
        row = {}
        for name in (bins if trial % 2 == 0 else reversed(bins)):
            (h, kernel), wall = run(bins[name], n, 12345, 'time')
            if digest is None:
                digest = h
            if h != digest or not 0 < kernel < wall:
                raise AssertionError((name, n, digest, h, kernel, wall))
            row[name] = {'kernel_ns': kernel, 'wall_ns': wall}
        if trial:  # Drop one warmup per binary and size.
            rows.append(row)
    medians = {name: statistics.median(r[name]['kernel_ns'] for r in rows) for name in bins}
    return dict(n=n, seed=12345, digest=digest, median_kernel_ns=medians, samples=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', type=Path)
    parser.add_argument('--time', action='store_true', help='time 1024 and 1536 after the smoke test')
    parser.add_argument('--trials', type=int, default=9)
    parser.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument('--save-ir', type=Path, help='save the ThinLTO vectorizer dump')
    parser.add_argument('--require-fast-loop', action='store_true')
    parser.add_argument('--control', type=Path, help='also audit and time an externally built control')
    args = parser.parse_args()
    if args.trials < 1:
        parser.error('trials must be positive')
    with tempfile.TemporaryDirectory(prefix='tersus-gemm-') as directory:
        tmp = Path(directory)
        trace = tmp / 'vectorizer.txt'
        bins = {'rust': tmp / 'rust'}
        subprocess.run(['rustc', HERE / 'gemm.rs', '-C', 'opt-level=3', '-C', 'lto=thin',
                        '-C', 'target-cpu=native', '-o', bins['rust']], check=True, timeout=300)
        bins.update(build_tersus(args.compiler.resolve(), tmp, trace))
        if args.control:
            bins['control'] = args.control.resolve()
        if args.save_ir:
            shutil.copyfile(trace, args.save_ir)
        loops = inspect_loops(trace.read_text())
        audit(bins)
        report = dict(mode='unpinned smoke', loops=loops, binaries=list(bins))
        if args.time:
            os.sched_setaffinity(0, {args.cpu})
            require_affinity(args.cpu)
            report.update(mode='pinned timing', cpu=args.cpu)
            report['cases'] = [samples(bins, n, args.trials) for n in (1024, 1536)]
            require_affinity(args.cpu)
        print(json.dumps(report, indent=2))
        if args.require_fast_loop and not any(loop['fast'] for loop in loops):
            raise SystemExit('no packed FP64 kk loop free of overlap checks and guards')


if __name__ == '__main__':
    main()
