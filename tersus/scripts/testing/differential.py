#!/usr/bin/env python3
"""Compare production optimizer replays, Linux backends and parsed AST codecs."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests/integration'))
import opt_replay

# These are single-file, no-input, deterministic run-eq cases. Do not silently
# discard OPT/STDIN/DATA fields or apply a hosted prefix to arbitrary programs.
CORPUS = {
    'list': ('copies.tests', 'testCopies / clone / a list is cloned'),
    'field': ('field_mutation.tests', 'field_mutation / nested struct 3 levels'),
    'tuple': ('field_mutation.tests', 'field_mutation / tuple owning list mutation'),
}
# Linux x86-64 C long matches Int. Keep the foreign call live to select hosting.
HOSTED = b'''extern fn labs(x: Int) -> Int [{ }] [{ affirm return >= 0; }];
if labs(0 - 3) != 3 { writeByte(33u8); };
'''


def examples():
    for name, (suite, case) in CORPUS.items():
        kind, expected, source = opt_replay.corpus_case(suite, case)
        if kind != b'KIND run-eq':
            raise ValueError(f'{case}: expected run-eq')
        yield name, source, expected
    yield 'unicode', 'π = 7; writeByte(65u8); return π * 6;'.encode(), b'A42\n'
    yield 'effects', opt_replay.EFFECT.encode(), b'CBAA3\n'


def run(args, stdin=b'', status=0):
    proc = subprocess.run(args, cwd=ROOT, input=stdin, capture_output=True, timeout=300)
    if proc.returncode != status:
        raise RuntimeError(f'{args}: expected exit {status}, got {proc.returncode}: {proc.stderr!r}')
    return proc.stdout, proc.stderr


def has_interpreter(path):
    # Check the actual ELF64 program headers, not just the intended build flags.
    with path.open('rb') as f:
        header = f.read(64)
        if header[:6] != b'\x7fELF\x02\x01':
            raise ValueError(f'{path}: expected little-endian ELF64')
        offset, = struct.unpack_from('<Q', header, 32)
        size, count = struct.unpack_from('<HH', header, 54)
        f.seek(offset)
        return any(struct.unpack_from('<I', f.read(size))[0] == 3 for _ in range(count))


def backends(compiler, tmp):
    for name, source, expected in examples():
        for mode, prefix in [('freestanding', b''), ('hosted', HOSTED)]:
            path = tmp / f'{name}-{mode}.tersus'
            path.write_bytes(prefix + source)
            exe = path.with_suffix('.bin')
            run([compiler, '--freestanding-checked', 'build', path, '-o', exe])
            if has_interpreter(exe) != bool(prefix):
                raise RuntimeError(f'{name}: did not build the {mode} backend')
            observed = run([exe])
            if observed != (expected, b''):
                raise RuntimeError(f'{name}/{mode}: expected {(expected, b"")!r}, got {observed!r}')
        print(f'{name}: hosted and freestanding match the oracle', flush=True)


def codec(compiler, tmp):
    exe = tmp / 'codec'
    run([compiler, '--freestanding-checked', '--package-root', f'data={ROOT}/lib/data',
         '--package-root', f'parser={ROOT}/lib/parser', 'build',
         'tests/developer/parse_codec.tersus', '-o', exe])
    # An idempotent but lossy writer could otherwise fool both readers.
    golden = b'''tersus-ast 2 parsed
StatementsEnd
NameEnd
NamePart "sentinel" 1
Var 2
Return 3
StatementsCons 4 0
root 5
'''
    fixture = b'return sentinel;'
    for name, source, _ in [*examples(), ('name', fixture, None)]:
        wire, err = run([exe, source, 'buffer'])
        if err or not wire.startswith(b'tersus-ast 2 parsed\n') or b'\nroot ' not in wire or not wire.endswith(b'\n'):
            raise RuntimeError(f'{name}: unexpected parser output: {wire[:120]!r}, {err!r}')
        if source == fixture and wire != golden:
            raise RuntimeError(f'expected {golden!r}, got {wire!r}')
        if run([exe, source, 'print']) != (wire, b''):
            raise RuntimeError(f'{name}: printAst bytes differ from the buffer')
        if run([exe, source, 'read'], wire) != (b'', b''):
            raise RuntimeError(f'{name}: unexpected output from streaming reader')
        print(f'{name}: parse / AST buffer / stream agree', flush=True)
    # Same tree shape, different identifier: a reader must preserve the name.
    run([exe, fixture, 'read'], golden.replace(b'sentinel', b'other'), status=6)
    run([exe, fixture, 'read'], b'not an AST\n', status=5)
    run([exe, b'return (;', 'buffer'], status=2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', type=Path)
    parser.add_argument('--suite', choices=['optimizer', 'backends', 'codec', 'all'], default='all')
    args = parser.parse_args()
    if not __debug__:
        parser.error('opt_replay and corpus_case require Python assertions')
    compiler = args.compiler.resolve()
    run([compiler, 'check', 'examples/hello.tersus'])
    with tempfile.TemporaryDirectory(prefix='tersus-diff-') as directory:
        tmp = Path(directory)
        if args.suite in ('optimizer', 'all'):
            opt_replay.exercise(compiler, os.environ.get('TERSUS_CLANG', 'clang'), tmp,
                                extra_cases=examples())
        if args.suite in ('backends', 'all'):
            backends(compiler, tmp)
        if args.suite in ('codec', 'all'):
            codec(compiler, tmp)
    print(f'PASS differential: {args.suite}')


if __name__ == '__main__':
    main()
