#!/usr/bin/env python3
"""Runner meta-tests. Run from tersus/: python3 tests/integration/failure_stages.py ./tersus"""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_selection import ROOT, path_id


def blob(key, value):
    return f'{key} {len(value)}\n'.encode() + value + b'\n'


def case(name, kind, source, expect, *, extra=b''):
    out = f'CASE {name}\nKIND {kind}\n'.encode() + extra
    if expect is not None:
        out += blob('EXPECT', expect)
    if source is not None:
        out += blob('SOURCE', source)
    return out + b'END\n'


def invoke(binary, file, env, cases):
    file.write_bytes(b''.join(cases))
    cwd = file.parent / 'caller'
    cwd.mkdir(exist_ok=True)
    (cwd / 'x').write_bytes(b'caller')
    result = subprocess.run([binary, '--repo-root', ROOT, 'test', file], cwd=cwd,
                            capture_output=True, env=env, timeout=600)
    if {p.name: p.read_bytes() for p in cwd.iterdir()} != {'x': b'caller'}:
        raise AssertionError('corpus run changed the caller directory')
    return result


def check(binary, file, env, cases, failures):
    result = invoke(binary, file, env, cases)
    output = result.stdout.decode(errors='replace')
    actual = re.findall(r'^\[FAIL\] ' + re.escape(path_id(file)) + r'::(.*?): (.*)$', output, re.M)
    summary = f'Summary: {len(cases) - len(failures)} passed, {len(failures)} failed ('
    if (result.returncode != int(bool(failures)) or summary not in output or
            [name for name, _ in actual] != list(failures) or
            any(failures[name] not in msg for name, msg in actual)):
        raise AssertionError((result.returncode, output, result.stderr, failures))


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    bad_syntax = b'x = ;'
    bad_type = b'return missingName;'
    bad_proof = b'x = 5; affirm x < 4;'
    overflow = b'return 9223372036854775807 + 1;'
    exit_42 = b'return intrinsic::trap(42);'
    exit_msg = b'import std::process { exit }; "assertion failed".printError(); return exit(77);'
    fake = b'import std::testing { fail }; return fail("Evaluation failed: Integer overflow");'
    noisy_overflow = b'"Evaluation failed: Out of memory\\n".printError(); ' + overflow
    joined_overflow = b'"progress".printError(); ' + overflow
    # F0 lowers the dependency unsuccessfully but still emits the main module.
    dep = b'''import std::future::future { ready };
linear struct Token { id: Int };
pub async fn badLinear() -> Int {
    t = Token { id: 1 };
    x = await ready(2);
    Token { id: v } = t;
    return x + v;
};
'''
    main_src = (b'import app::a::a { badLinear }; import std::async::block { blockOn }; '
                b'return blockOn(badLinear());')
    package = (blob('FILE app/package.tersus', b'') + blob('FILE app/a/a.tersus', dep) +
               blob('FILE app/main.tersus', main_src))
    # Reuse a real ownership rejection; this has to make it past proof.
    corpus = ROOT / 'tests/corpus/field_mutation.tests'
    body = corpus.read_bytes().split(b'CASE field_mutation / Drop struct extracted view mutation refused at ownership\n', 1)[1]
    size, _, source = body.split(b'\nSOURCE ', 1)[1].partition(b'\n')
    bad_build = source[:int(size)]
    alloc = (corpus.parent / 'allocators.tests').read_bytes()
    leak_body = alloc.split(b'CASE allocators/checked detects leak on drop\n', 1)[1]
    size, _, source = leak_body.split(b'\nSOURCE ', 1)[1].partition(b'\n')
    joined_leak = source[:int(size)].replace(b'return leak();', b'"progress".printError(); return leak();')
    positives = [
        case('internal-name', 'check-fail', b'fn internal(x: Int) -> Int { return x; }; return internal(true);',
             b'argument 1 of internal: expected Int, got Bool'),
        case('internal-module', 'pkg-check-fail', None, b'import app::internal::missing',
             extra=blob('FILE app/package.tersus', b'') + blob('FILE app/main.tersus', b'import app::internal::missing; return 0;')),
        case('dependency-refusal', 'pkg-check-fail', None, b'linear value t cannot be held across await', extra=package),
        case('parse', 'parse-fail', bad_syntax, b'expected a name'),
        case('check', 'check-fail', bad_type, b'Undefined variable: missingName'),
        case('move', 'check-fail', b'xs = [1]; ys = xs; return size(xs) + size(ys);', b'xs was moved'),
        case('proof', 'proof-fail', bad_proof, b'Could not prove: x < 4'),
        case('build', 'build-fail', bad_build, b'implicit copy'),
        case('trap', 'run-trap', overflow, b'Integer overflow'),
        case('noisy-trap', 'run-trap', noisy_overflow, b'Integer overflow'),
        case('normal-fail', 'run-exit', fake, b'1', extra=blob('STDERR', b'FAIL: Evaluation failed: Integer overflow')),
        case('exit', 'run-exit', exit_42, b'42'),
        case('exit-message', 'run-exit', exit_msg, b'77', extra=blob('STDERR', b'assertion')),
        case('empty-output', 'run-eq', b'', b''),
        case('write', 'run-eq', b'return "content".writeFile("x");', b'0\n'),
        case('next-case', 'run-eq', b'return size(String::readFile("x", 10));', b'0\n'),
        case('exit-write', 'run-exit', b'"x".writeFile("out.txt"); return intrinsic::trap(42);', b'42'),
        case('data', 'run-eq', b'return size(String::readFile("x", 10));', b'3\n',
             extra=blob('DATA x', b'abc')),
    ]
    # Match the actual message but ask for the wrong stage, and vice versa.
    negatives = [
        (case('joined-overflow-exit', 'run-exit', joined_overflow, b'1'), 'ambiguous terminal runtime diagnostic'),
        (case('joined-overflow-trap', 'run-trap', joined_overflow, b'Integer overflow'), 'ambiguous terminal runtime diagnostic'),
        (case('joined-leak-exit', 'run-exit', joined_leak, b'99'), 'ambiguous terminal runtime diagnostic'),
        (case('joined-leak-trap', 'run-trap', joined_leak, b'not freed'), 'ambiguous terminal runtime diagnostic'),
        (case('parse-as-check', 'check-fail', bad_syntax, b'expected a name'), 'unexpected parse-fail'),
        (case('check-as-parse', 'parse-fail', bad_type, b'missingName'), 'unexpected check-fail'),
        (case('check-as-proof', 'proof-fail', bad_type, b'missingName'), 'unexpected check-fail'),
        (case('proof-as-check', 'check-fail', bad_proof, b'x < 4'), 'checking succeeded'),
        (case('proof-as-build', 'build-fail', bad_proof, b'x < 4'), 'unexpected proof-fail'),
        (case('build-as-trap', 'run-trap', bad_build, b'implicit copy'), 'unexpected build-fail'),
        (case('proof-as-trap', 'run-trap', bad_proof, b'x < 4'), 'unexpected proof-fail'),
        (case('trap-as-exit', 'run-exit', overflow, b'1'), 'unexpected run-trap'),
        (case('exit-as-trap', 'run-trap', exit_42, b'42'), 'program exited 42'),
        (case('normal-fail-as-trap', 'run-trap', fake, b'Integer overflow'), 'program exited 1'),
        (case('earlier-stderr', 'run-trap', noisy_overflow, b'Out of memory'), 'expected error containing'),
        (case('wrong-stderr', 'run-exit', exit_msg, b'77', extra=blob('STDERR', b'other')), 'expected stderr containing'),
        (case('wrong-code', 'run-exit', exit_msg, b'1', extra=blob('STDERR', b'assertion')), 'program exited 77'),
        (case('wrong-exit', 'run-exit', exit_42, b'4'), 'program exited 42'),
        (case('zero', 'run-exit', b'return 42;', b'42'), 'exited 0'),
        (case('wrong-message', 'check-fail', bad_type, b'otherName'), 'expected error containing'),
        (case('package-capture', 'pkg-check-fail', None, b'could not write package test file',
              extra=blob('FILE app', b'file') + blob('FILE app/main.tersus', bad_type)), 'capture failed'),
        (case('escape-data', 'run-exit', exit_42, b'42', extra=blob('DATA ../x', b'bad')), 'invalid test file path'),
        (case('bad-data', 'run-exit', exit_42, b'42',
              extra=blob('DATA a', b'file') + blob('DATA a/b', b'impossible')), 'could not write DATA'),
    ]
    malformed = [
        (case('legacy', 'run-fail', bad_type, b'missingName'), 'unknown test kind'),
        (case('legacy-runtime', 'runtime-fail', overflow, b'Integer overflow'), 'unknown test kind'),
        (case('run-eq with exit', 'run-eq', b'return 42;', b'42\n', extra=b'EXIT 42\n'), 'unknown field'),
        (case('legacy-exit', 'run-exit', exit_42, b'42', extra=b'EXIT 42\n'), 'unknown field'),
        (case('rtf empty expect', 'run-exit', exit_42, b''), 'exit code'),
        (case('rtf neither expect nor exit', 'run-exit', exit_42, None), 'exit code'),
        (case('missing', 'check-fail', bad_type, None), 'nonempty EXPECT'),
        (case('empty', 'run-trap', overflow, b''), 'nonempty EXPECT'),
        (case('blank', 'parse-fail', bad_syntax, b' \t\n'), 'nonempty EXPECT'),
        (case('generic', 'proof-fail', bad_proof, b'Validation failed:'), 'nonempty EXPECT'),
        (case('generic-model', 'proof-fail', bad_proof, b'does not model yet'), 'nonempty EXPECT'),
        (case('generic-proof', 'proof-fail', bad_proof, b'Could not prove: '), 'nonempty EXPECT'),
        (case('bad-exit', 'run-exit', exit_42, b'42x'), 'exit code'),
        (case('missing-package', 'pkg-check-fail', None, b'main.tersus',
              extra=blob('FILE other.tersus', bad_type)), 'main.tersus'),
        (case('duplicate', 'check-fail', bad_type, b'missingName', extra=blob('EXPECT', b'bad')), 'duplicate EXPECT'),
        (case('empty-stderr', 'run-exit', exit_msg, b'77', extra=blob('STDERR', b'')), 'empty STDERR'),
        (case('trap-stderr', 'run-trap', overflow, b'Integer overflow', extra=blob('STDERR', b'overflow')), 'only valid for run-exit'),
    ]
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory).resolve() / 'stages.tests'
        for workers in ('1', '0'):
            env = dict(os.environ, TERSUS_INPROC_WORKERS=workers)
            check(binary, file, env, positives, {})
            check(binary, file, env, [data for data, _ in negatives],
                  {data.splitlines()[0][5:].decode(): msg for data, msg in negatives})
            print(f'PASS failure stages (TERSUS_INPROC_WORKERS={workers})')
        # Profiling shares stderr with the text worker's move and ownership diagnostics.
        profiled = dict(os.environ, TERSUS_INPROC_WORKERS='0', TERSUS_PROFILE='1')
        check(binary, file, profiled, [c for c in positives if c.startswith((b'CASE move\n', b'CASE build\n'))], {})
        print('PASS profiled worker diagnostics')
        # One malformed record can reject the entire file before selection.
        for data, reason in malformed:
            result = invoke(binary, file, os.environ, [data])
            if result.returncode != 2 or reason.encode() not in result.stdout + result.stderr:
                raise AssertionError((data, reason, result))
        print('PASS malformed failure expectations')


if __name__ == '__main__':
    main()
