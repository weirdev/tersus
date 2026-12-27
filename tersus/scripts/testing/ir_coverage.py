#!/usr/bin/env python3
"""Measure emitted Tersus function and bbN block hits on Linux x86-64."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FUNCTION = re.compile(r'^define .*?@"((?:[cef]1_)?fn\.[^"]+)"\(')
BLOCK = re.compile(r'^(entry|bb[0-9]+):$')

# The freestanding program has no libc or profiling runtime. Map an inherited
# temporary file before the first call into Tersus. Threads only ever store 1.
INIT = '''
    %cov = call i64 asm sideeffect "syscall", "={rax},{rax},{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11},~{memory}"(i64 9, i64 0, i64 LENGTH, i64 3, i64 1, i64 FD, i64 0)
    %failed = icmp slt i64 %cov, 0
    br i1 %failed, label %bad_map, label %mapped
bad_map:
    call void asm sideeffect "syscall", "{rax},{rdi},~{rcx},~{r11},~{memory}"(i64 231, i64 125)
    unreachable
mapped:
    %bitmap = inttoptr i64 %cov to ptr
    store ptr %bitmap, ptr @coverage_map
'''
HIT = '''
@coverage_map = external global ptr
define internal void @coverage_hit(i64 %offset) alwaysinline {
entry:
    %map = load ptr, ptr @coverage_map
    %slot = getelementptr i8, ptr %map, i64 %offset
    store atomic i8 1, ptr %slot monotonic, align 1
    ret void
}
'''


def instrument(lines, out):
    functions = {}
    name = None
    index = 0
    for line in lines:
        if line.startswith('define '):
            match = FUNCTION.match(line)
            name = match[1] if match else None
            if name:
                if name in functions:
                    raise ValueError(f'duplicate definition: {name}')
                functions[name] = []
            # Instrumented functions (and callers) are no longer read-only.
            line = re.sub(r' memory\([^)]*\)(?= (?:#\d+ )?\{)', '', line)
        elif line.startswith('}'):
            name = None
        out.write(line)
        if name and BLOCK.fullmatch(line.rstrip('\n')):
            functions[name].append(line.split(':')[0])
            out.write(f'    call void @coverage_hit(i64 {index})\n')
            index += 1
    if not functions or any(not labels or labels[0] != 'entry' for labels in functions.values()):
        raise ValueError('missing Tersus function entries; check the emitter format')
    out.write(HIT)
    return functions


def report(functions, hits):
    if len(hits) != sum(map(len, functions.values())) or set(hits) - {0, 1} or not any(hits):
        raise ValueError('missing or invalid coverage bitmap')
    offset = 0
    rows = {}
    for name, labels in functions.items():
        bits = hits[offset:offset + len(labels)]
        offset += len(labels)
        if not bits[0] and any(bits):
            raise ValueError(f'block hit without entry: {name}')
        rows[name] = {'called': bool(bits[0]), 'blocks': len(labels) - 1,
                      'missed': [label for label, hit in zip(labels[1:], bits[1:]) if not hit]}
    called = sum(row['called'] for row in rows.values())
    blocks = len(hits) - len(rows)
    if not called or not blocks:
        raise ValueError('no entry hits or no bbN blocks')
    return {'functions_hit': called, 'functions_total': len(rows), 'blocks_hit': sum(hits) - called,
            'blocks_total': blocks, 'symbols': rows}


def test_output(stdout):
    # The native runner reports wall time even when no profiling is enabled.
    if not re.search(rb'(?:^|\n)Summary: [1-9][0-9]* passed, 0 failed \([0-9]+s\)\n?\Z', stdout):
        raise ValueError(f'expected a nonempty successful test summary: {stdout[-200:]!r}')
    return re.sub(rb'(?m)^((?:\[GROUP\] .*|Summary:) [0-9]+ passed, [0-9]+ failed) \([0-9]+s\)$',
                  rb'\1', stdout)


def seed(name):
    key = 'TERSUS_SEED_FILE' if name == 'tersus' else 'TERSUS_RUNTIME_SEED_FILE'
    path = Path(os.environ.get(key, ROOT / f'bootstrap/{name}.ll')).resolve()
    pin = (ROOT / f'bootstrap/{name}.sha256').read_text().split()[0]
    if hashlib.sha256(path.read_bytes()).hexdigest() != pin:
        raise ValueError(f'wrong {name} seed: {path}')
    return path


def measure(args, tmp):
    compiler = args.compiler.resolve()
    cmd = [compiler, '--repo-root', ROOT]
    if args.program:
        for package in args.package_root:
            cmd.extend(['--package-root', package])
        cmd.append('--freestanding-checked')
        ir = tmp / 'program.ll'
        with ir.open('wb') as f:
            subprocess.run([*cmd, 'llvm', args.program], stdout=f, check=True, timeout=600)
        reference = tmp / 'reference'
        subprocess.run([*cmd, '-O0', 'build', args.program, '-o', reference], check=True, timeout=600)
        baseline = [reference]
        extra = []
    else:
        ir = seed('tersus')
        baseline = cmd
        extra = ['--repo-root', ROOT]
    source = tmp / 'instrumented.ll'
    with ir.open() as inp, source.open('w') as out:
        functions = instrument(inp, out)
    size = sum(map(len, functions.values()))
    exe = tmp / 'instrumented'
    with tempfile.TemporaryFile(dir=tmp) as bitmap:
        bitmap.truncate(size)
        fd = bitmap.fileno()
        shim = (ROOT / 'bootstrap/entry_fast.ll').read_text()
        marker = '    %chk = load i64, ptr @tersus_entry_checked_flag'
        if shim.count(marker) != 1:
            raise ValueError('entry shim changed')
        init = INIT.replace('LENGTH', str(size)).replace('FD', str(fd))
        shim = shim.replace(marker, init + marker) + '\n@coverage_map = global ptr null\n'
        if args.program:
            shim = shim.replace('weak dso_local global i64 0', 'dso_local global i64 1')
        entry = tmp / 'entry.ll'
        entry.write_text(shim)
        subprocess.run([os.environ.get('TERSUS_CLANG', 'clang'), '-O0', '-ffreestanding',
                        '-fno-builtin', '-Wno-override-module', '-nostdlib', '-static',
                        source, entry, seed('runtime'), '-o', exe], check=True, timeout=600)
        data = args.stdin.read_bytes() if args.stdin else b''

        def observe(command, arguments, fds=()):
            proc = subprocess.run([*command, *arguments], input=data, capture_output=True,
                                  pass_fds=fds, timeout=1800)
            if proc.returncode:
                raise RuntimeError(f'{command}: exit {proc.returncode}: {proc.stdout[-500:]!r} {proc.stderr[-2000:]!r}')
            if not args.program and arguments[0] == 'test':
                return test_output(proc.stdout), proc.stderr
            return proc.stdout, proc.stderr

        measured = [exe, *extra]
        if not args.program:
            # A new compiler identity first rebuilds and certifies the validator.
            # Do not credit that workload to the user's selected tests.
            warmup = ['check', ROOT / 'examples/hello.tersus']
            if observe(baseline, warmup) != observe(measured, warmup, (fd,)):
                raise RuntimeError('compiler warmup mismatch')
            bitmap.seek(0)
            bitmap.write(bytes(size))
            bitmap.flush()
        expected = observe(baseline, args.arguments)
        if observe(measured, args.arguments, (fd,)) != expected:
            raise RuntimeError('instrumentation changed stdout or stderr')
        bitmap.seek(0)
        result = report(functions, bitmap.read())
    result.update(target=str(args.program or 'compiler'), arguments=args.arguments,
                  ir_sha256=hashlib.sha256(ir.read_bytes()).hexdigest())
    return result


def validate_workload(parser, args):
    # The native CLI ignores extra sources, bad shards and missing test paths.
    # Reject requests that would measure something other than the named work.
    if args.program:
        if args.program == Path('-') or not args.program.is_file():
            parser.error('--program requires a source file, not stdin')
        if args.stdin and (args.stdin == Path('-') or not args.stdin.is_file()):
            parser.error('--stdin requires a file of program input')
        return
    if args.package_root or args.stdin:
        parser.error('--package-root and --stdin require --program')
    if not args.arguments or args.arguments[0] not in ('test', 'check', 'llvm'):
        parser.error('compiler coverage requires -- test/check/llvm ...')
    cmd, *rest = args.arguments
    if cmd != 'test':
        if len(rest) != 1 or rest[0] == '-' or not Path(rest[0]).is_file():
            parser.error(f'{cmd} requires exactly one source file, not stdin')
        return
    seen = set()
    tokens = iter(rest)
    for token in tokens:
        if token in ('--filter', '--shard'):
            value = next(tokens, '')
            if token in seen or not value.strip() or value.startswith('-'):
                parser.error(f'expected one nonempty value for {token}, supplied once')
            seen.add(token)
            if token == '--shard':
                if not re.fullmatch(r'[0-9]{1,12}/[0-9]{1,12}', value):
                    parser.error('expected --shard K/N (up to 12 decimal digits each)')
                k, n = map(int, value.split('/'))
                if not 1 <= k <= n:
                    parser.error('expected 1 <= K <= N for --shard K/N')
        else:
            if not token or token.startswith('-'):
                parser.error(f'invalid test argument: {token!r}')
            path = Path(token)
            files = path.iterdir() if path.is_dir() else [path]
            if not any(p.name.endswith(('.tests', '.tersus')) and p.is_file() for p in files):
                parser.error(f'no test files at {token!r}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT / 'tersus')
    parser.add_argument('--program', type=Path, help='freestanding source instead of the compiler seed')
    parser.add_argument('--package-root', action='append', default=[])
    parser.add_argument('--stdin', type=Path)
    parser.add_argument('--min-block-percent', type=float, default=0)
    parser.add_argument('arguments', nargs='*', help='arguments to the target after --')
    args = parser.parse_args()
    if not 0 <= args.min_block_percent <= 100:
        parser.error('expected a percentage from 0 to 100')
    validate_workload(parser, args)
    with tempfile.TemporaryDirectory(prefix='tersus-coverage-') as directory:
        result = measure(args, Path(directory))
    percent = 100 * result['blocks_hit'] / result['blocks_total']
    print(f"functions {result['functions_hit']}/{result['functions_total']}, "
          f"bbN blocks {result['blocks_hit']}/{result['blocks_total']} ({percent:.2f}%)", file=sys.stderr)
    json.dump(result, sys.stdout, sort_keys=True, indent=2)
    print()
    if percent < args.min_block_percent:
        sys.exit(f'block coverage below {args.min_block_percent}%')


if __name__ == '__main__':
    main()
