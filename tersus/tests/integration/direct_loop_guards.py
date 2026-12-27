#!/usr/bin/env python3
"""Check direct loop guards in unchanged proof output from ordinary corpus source."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
INSPECTOR = Path(__file__).with_name('inspect_direct_guard.tersus')


def corpus_source(suite, name):
    case = (ROOT / 'tests/corpus' / suite).read_bytes().split(b'CASE ' + name.encode() + b'\n', 1)[1]
    size = re.search(rb'(?m)^SOURCE (\d+)\n', case)
    if size is None:
        raise AssertionError(name)
    end = size.end() + int(size[1])
    if not case[end:].startswith(b'END\n'):
        raise AssertionError(name)
    return case[size.end():end]


def frame_entries(encoded):
    """Read the encoder's length-delimited response without rewriting records."""
    head, newline, _ = encoded.partition(b'\n')
    count = re.fullmatch(rb'OK (\d+)', head)
    if not newline or not count:
        raise AssertionError(head)
    offset = len(head) + len(newline)
    frames = {}
    for _ in range(int(count[1])):
        end = encoded.index(b'\n', offset)
        entry = re.fullmatch(rb'ENTRY "((?:[^"\\]|\\.)+)" (\d+)', encoded[offset:end])
        if not entry:
            raise AssertionError(encoded[offset:end])
        start = end + 1
        offset = start + int(entry[2])
        if encoded[offset:offset + 1] != b'\n' or entry[1] in frames:
            raise AssertionError(entry[1])
        frames[entry[1]] = encoded[start:offset]
        offset += 1
    if offset != len(encoded):
        raise AssertionError()
    return frames


def checked(args, env, *, data=None):
    run = subprocess.run(args, env=env, cwd=ROOT, input=data, capture_output=True, timeout=360)
    if run.returncode != 0:
        raise AssertionError((args, run.returncode, run.stdout[-2000:], run.stderr[-4000:]))
    return run.stdout


def seed_isolated_cache(dest, caller_cache):
    """Reuse prebuilt runtime/std/validator artifacts without sharing verdict caches."""
    dest.mkdir()
    if not caller_cache:
        return
    src = Path(caller_cache)
    if not src.is_dir():
        return
    for entry in sorted(src.iterdir(), key=lambda p: p.name):
        name = entry.name
        if name.startswith('std-cache-'):
            if not (entry.is_dir() and (entry / 'READY').is_file()):
                continue
        elif not (
            name.startswith(('validator-checked-', 'runtime-', 'entry-fast-', 'entry-checked-flag-'))
            and (name.startswith('validator-checked-') or name.endswith('.o'))
        ):
            continue
        if not entry.exists():
            continue
        os.symlink(entry.resolve(), dest / name)
    if list(dest.glob('verdicts*')):
        raise AssertionError((dest, 'seed must not contain verdict caches'))


def main(compiler):
    env = os.environ.copy()
    caller_cache = env.get('TERSUS_CACHE_DIR', '')
    env.pop('TERSUS_DUMP_PASS_DIR', None)
    env.pop('TERSUS_INPROC_WORKERS', None)
    env['TERSUS_BIN'] = str(compiler)
    cases = (
        ('connectives.tests', 'testConnectives / a direct enum guard validates its taken-edge projection',
         7, ((b'take', 1, 'typed enum match/nonmatch edges'),)),
        ('floats.tests', 'testFloats / direct ordered and raw float loop guards keep the computed Boolean',
         11, ((b'ordered', 2, 'branch on FloatLt'), (b'raw', 3, 'branch on the raw comparison result'))),
    )
    with tempfile.TemporaryDirectory(prefix='tersus-direct-loop-guards-') as tmp:
        temp = Path(tmp)
        inspector = temp / 'inspector'
        native_cache = temp / 'native-cache'
        framed_cache = temp / 'framed-cache'
        seed_isolated_cache(native_cache, caller_cache)
        seed_isolated_cache(framed_cache, caller_cache)
        native = {**env, 'TERSUS_CACHE_DIR': str(native_cache)}
        framed = {**env, 'TERSUS_CACHE_DIR': str(framed_cache), 'TERSUS_INPROC_WORKERS': '0'}
        checked([compiler, '--repo-root', ROOT, '--package-root', f'data={ROOT / "lib/data"}',
                 '--freestanding-checked', 'build', INSPECTOR, '-o', inspector], native)
        # Certify before dumping and keep native verdicts from skipping the framed encode.
        checked([compiler, '--repo-root', ROOT, 'check', ROOT / 'examples/hello.tersus'], framed)
        for suite, name, result, checks in cases:
            directory = temp / suite
            directory.mkdir()
            source = directory / 'guard.tersus'
            source.write_bytes(corpus_source(suite, name))
            dump = directory / 'passes'
            dump.mkdir()
            args = [compiler, '--repo-root', ROOT, '--freestanding-checked', 'run', source]
            if checked(args, native) != f'{result}\n'.encode():
                raise AssertionError(name)
            capture = {**framed, 'TERSUS_DUMP_PASS_DIR': str(dump)}
            if checked(args, capture) != f'{result}\n'.encode():
                raise AssertionError(name)
            requests = list(dump.glob('*_em_validation-encode.req'))
            if len(requests) != 1:
                raise AssertionError((name, requests))
            request, = requests
            response = directory / 'encoded.response'
            # Replay the compiler's own captured request, byte-for-byte, then only decode its response.
            checked([compiler, 'replay-pass', 'em', request, '-o', response], framed)
            frames = frame_entries(response.read_bytes())
            for fn, kind, expected in checks:
                actual = checked([inspector], native, data=frames[fn])
                if actual != f'{kind}\n'.encode():
                    raise AssertionError((fn, expected, actual))
                print(f'{fn.decode()}: {expected}', flush=True)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
