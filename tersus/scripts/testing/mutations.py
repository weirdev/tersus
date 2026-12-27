#!/usr/bin/env python3
"""Opt-in, isolated source mutations. No mutant ever acts as the trusted compiler or validator."""
import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class Result:
    stdout: bytes
    status: int = 0
    stderr: bytes = b''


@dataclass(frozen=True)
class Mutation:
    name: str
    before: str
    after: str
    # An equivalent edit must survive. A fault must produce exactly this
    # change on one probe and preserve every other probe's result.
    kill: tuple[str, Result] | None = None


@dataclass(frozen=True)
class Target:
    package: str
    module: str
    entry: str
    probes: dict[str, tuple[bytes, Result]]
    mutations: tuple[Mutation, ...]


def equality(right):
    # One function, block 10, no initial facts, one non-quiet equality check.
    # Same wire as tests/integration/validator_proof_diagnostics.py.
    values = [1, 10, 0, *([0] * 9), 0, 100000, 0, 1, 10, 1, 11, 0, 1, 1, 1, right, 0, 0]
    return (' '.join(map(str, values)) + '\n').encode()


VALID = Result(b'0 0 -1 -1 -1\n0\n')
UNPROVED = Result(b'1 0 10 0 0\n0\n')
TARGETS = (
    Target('compiler', 'cliargs.tersus', 'tests/developer/cli_flags.tersus',
           {'flags': (b'', Result(b'0\n'))}, (
        Mutation('same-opt', 'out.optLevel = a.clone();', 'out.optLevel = clone(a);'),
        Mutation('ignore-opt', 'out.optLevel = a.clone();', 'out.optLevel = String::fromStr("-O2");',
                 ('flags', Result(b'3\n'))),
    )),
    Target('parser', 'lexer/lexer.tersus', 'tests/integration/parser_unicode.tersus',
           {'unicode': (b'', Result(b''))}, (
        Mutation('same-range', 'if cp >= 65 && cp <= 90 { return true; };',
                 'if cp > 64 && cp <= 90 { return true; };'),
        Mutation('exclude-Z', 'if cp >= 65 && cp <= 90 { return true; };',
                 'if cp >= 65 && cp < 90 { return true; };',
                 ('unicode', Result(b'', 1, b'FAIL parser_unicode: ASCII upper check failed\n'))),
    )),
    Target('validation', 'execution.tersus', 'driver.tersus', {
        'reflexive': (equality(1), VALID),
        'unproved': (equality(2), UNPROVED),
        'malformed': (b'0 0\n', Result(b'2 0 -1 -1 0\n0\n')),
    }, (
        Mutation('same-check', 'if checkedRel.holds = false {', 'if !checkedRel.holds {'),
        Mutation('skip-loud-check', 'if checkedRel.holds = false {',
                 'if checkedRel.holds = false && quiet {', ('unproved', VALID)),
        Mutation('reject-loud-check', 'if checkedRel.holds = false {',
                 'if checkedRel.holds = false || !quiet {', ('reflexive', UNPROVED)),
    )),
)


def edit(text, mutation):
    if text.count(mutation.before) != 1 or mutation.before == mutation.after:
        raise ValueError(f'{mutation.name}: need one unique, nontrivial edit')
    return text.replace(mutation.before, mutation.after)


def build_and_probe(compiler, work, target, mutation):
    name = mutation.name if mutation else 'baseline'
    print(f'{target.package}/{name}: building', flush=True)
    directory = work / target.package / name
    package = directory / target.package
    src = ROOT / ('compiler' if target.package == 'compiler' else 'lib/' + target.package)
    if target.package == 'compiler':
        # The package root also contains the executable entry. Importing it
        # as a library would run into top-level statements in compiler.tersus.
        package.mkdir(parents=True)
        for file in ('package.tersus', target.module):
            shutil.copyfile(src / file, package / file)
        for module in ('capture', 'testrunner', 'os'):
            shutil.copytree(src / module, package / module)
    else:
        shutil.copytree(src, package)
    if mutation:
        path = package / target.module
        path.write_text(edit(path.read_text(), mutation))
    args = [compiler, '--repo-root', ROOT, '--freestanding-checked', '-O0',
            '--package-root', f'data={ROOT}/lib/data']
    if target.package == 'validation':
        # Only a program under test. The repository's own validator still
        # certifies this build; do not replace it in the compiler cache.
        entry = package / target.entry
    else:
        args.extend(['--package-root', f'{target.package}={package}'])
        entry = ROOT / target.entry
    exe = directory / 'probe'
    subprocess.run([*args, 'build', entry, '-o', exe], cwd=directory, check=True,
                   timeout=600, env=dict(os.environ, TERSUS_CACHE_DIR=str(work / 'cache')))
    results = {}
    for probe, (payload, _) in target.probes.items():
        proc = subprocess.run([exe], cwd=directory, input=payload, capture_output=True, timeout=30)
        results[probe] = Result(proc.stdout, proc.returncode, proc.stderr)
    return results


def classify(target, mutation, results):
    expected = {name: result for name, (_, result) in target.probes.items()}
    if mutation and mutation.kill:
        probe, changed = mutation.kill
        if expected[probe] == changed:
            raise ValueError(f'{mutation.name}: kill must change the oracle')
        if results == expected:
            return 'SURVIVED'
        expected[probe] = changed
        if results == expected:
            return 'KILLED'
    elif results == expected:
        return 'CONTROL' if mutation else 'BASELINE'
    raise ValueError(f'expected {expected!r}, got {results!r}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT / 'tersus')
    parser.add_argument('--run', choices=['compiler', 'validator', 'all'], help='default: list only')
    args = parser.parse_args()
    if not args.run:
        for target in TARGETS:
            for m in target.mutations:
                print(target.package, m.name, 'fault' if m.kill else 'equivalent control')
        return 0
    compiler = args.compiler.resolve()
    killed = survived = 0
    with tempfile.TemporaryDirectory(prefix='tersus-mutants-') as directory:
        work = Path(directory)
        for target in TARGETS:
            group = 'validator' if target.package == 'validation' else 'compiler'
            if args.run not in ('all', group):
                continue
            for mutation in (None, *target.mutations):
                results = build_and_probe(compiler, work, target, mutation)
                verdict = classify(target, mutation, results)
                print(f'{target.package}/{mutation.name if mutation else "baseline"}: {verdict}', flush=True)
                killed += verdict == 'KILLED'
                survived += verdict == 'SURVIVED'
    if not killed + survived:
        raise ValueError('no faults tested')
    print(f'{killed}/{killed + survived} faults killed; {survived} survived (controls excluded)')
    return int(survived > 0)


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f'ERROR: {exc}', file=sys.stderr)
        sys.exit(2)
