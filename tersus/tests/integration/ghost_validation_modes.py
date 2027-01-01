#!/usr/bin/env python3
"""Verify ghost functions and proof contracts are rejected identically across check/llvm/run/build."""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


TERSUS = Path(sys.argv[1]).resolve()
REPO = Path(__file__).resolve().parents[2]


BROKEN_GHOST_FN = '''ghost fn badLemma(x: Int) -> Int [{ }] [{ affirm return > x; }] {
    return x;
};
fn main() -> Int [{ }] [{ }] {
    return 0;
};
return main();
'''

BROKEN_GENERIC_GHOST_FN = '''trait Tag { fn tag(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; };
impl Tag for Int { fn tag(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; };
ghost fn badGenericLemma<T: Tag>(x: T) -> Int [{ }] [{ affirm return > 10; }] {
    return x.tag();
};
fn useIt(v: Int) -> Int [{ }] [{ }] {
    affirm badGenericLemma(v) >= 0;
    return v;
};
return useIt(3);
'''

BROKEN_CONTRACT_WITH_GHOST = '''ghost fn doubleVal(x: Int) -> Int [{ affirm x >= -1000000; affirm x <= 1000000; }] [{ affirm return = x + x; }] {
    return x + x;
};
fn broken(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = doubleVal(x) + 1; }] {
    return x + x;
};
return broken(4);
'''

VALID_GHOST_AND_CONTRACT = '''trait Tag { fn tag(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; };
impl Tag for Int { fn tag(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 2; }; };
ghost fn goodLemma<T: Tag>(x: T) -> Int [{ }] [{ affirm return >= 0; }] {
    return x.tag();
};
fn doublePos(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return >= x; }] {
    affirm goodLemma(x) >= 0;
    return x + x;
};
return doublePos(21);
'''


def many_lemmas(total, broken, salt=0):
    """`total` ghost lemmas, enough for several validator batches; `broken` cannot prove its contract."""
    lines = []
    for i in range(total):
        if i == broken:
            lines.append(f'ghost fn lemma{i}(x: Int) -> Int [{{ }}] [{{ affirm return > x; }}] {{ return x; }};')
        else:
            lines.append(f'ghost fn lemma{i}(x: Int) -> Int [{{ affirm x >= 0; affirm x <= 1000; }}] '
                         f'[{{ affirm return = x + {i + salt}; }}] {{ return x + {i + salt}; }};')
    lines.append(f'fn main() -> Int [{{ }}] [{{ }}] {{ affirm lemma1(2) = {3 + salt}; return 0; }};')
    lines.append('return main();')
    return '\n'.join(lines) + '\n'


def refused_names(stderr):
    return set(re.findall(r'Could not prove: .*?\(in (lemma\d+)[,)]', stderr))


def assert_refusal_lands_on_its_frame(tmp, env, all_modes=True, salt=0):
    """Each framed batch entry keeps its own function: a refusal names exactly the broken
    lemma wherever it sits among its siblings, in every mode."""
    total = 24
    for broken in (0, 11, total - 1):
        name = f'lemma{broken}'
        src = tmp / f'lemmas_{broken}.tersus'
        src.write_text(many_lemmas(total, broken, salt), encoding='utf-8')
        modes = [('check', ['check', str(src)]), ('llvm', ['llvm', str(src)]),
                 ('run', ['run', str(src)]), ('build', ['build', str(src), '-o', str(tmp / 'lemmas.bin')])]
        for mode, args in (modes if all_modes else modes[:1]):
            proc = run_cli(args, env)
            assert proc.returncode != 0, (name, mode, proc.stdout, proc.stderr)
            assert refused_names(proc.stderr) == {name}, (name, mode, proc.stderr)
            assert not (tmp / 'lemmas.bin').exists(), (name, mode)
    src = tmp / 'lemmas_ok.tersus'
    src.write_text(many_lemmas(total, None, salt), encoding='utf-8')
    p_check = run_cli(['check', str(src)], env)
    assert p_check.returncode == 0 and p_check.stdout.strip() == 'OK', (p_check.stdout, p_check.stderr)
    if all_modes:
        p_run = run_cli(['run', str(src)], env)
        assert p_run.returncode == 0 and p_run.stdout.strip() == '0', (p_run.stdout, p_run.stderr)


def run_cli(args, env, timeout=120):
    return subprocess.run(
        [str(TERSUS), *args],
        cwd=REPO,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
    )


def assert_rejected_all_modes(name, source, tmp, env):
    src = tmp / f'{name}.tersus'
    src.write_text(source, encoding='utf-8')
    out_bin = tmp / f'{name}.bin'
    cases = [
        ('check', ['check', str(src)]),
        ('llvm', ['llvm', str(src)]),
        ('run', ['run', str(src)]),
        ('build', ['build', str(src), '-o', str(out_bin)]),
    ]
    for mode, args in cases:
        proc = run_cli(args, env)
        assert proc.returncode != 0, f'{name} ({mode}) unexpectedly succeeded:\nstdout={proc.stdout}\nstderr={proc.stderr}'
        assert 'Validation failed' in proc.stderr or 'Could not prove' in proc.stderr, (
            f'{name} ({mode}) failed without validation error:\nstderr={proc.stderr}'
        )
        if mode == 'build':
            assert not out_bin.exists(), f'{name} (build) wrote output binary despite validation failure'


def assert_accepted_all_modes(name, source, expected_stdout, tmp, env):
    src = tmp / f'{name}.tersus'
    src.write_text(source, encoding='utf-8')
    out_bin = tmp / f'{name}.bin'

    p_check = run_cli(['check', str(src)], env)
    assert p_check.returncode == 0 and p_check.stdout.strip() == 'OK', (p_check.returncode, p_check.stdout, p_check.stderr)

    p_llvm = run_cli(['llvm', str(src)], env)
    assert p_llvm.returncode == 0 and '@tersus_main' in p_llvm.stdout, (p_llvm.returncode, p_llvm.stderr)

    p_run = run_cli(['run', str(src)], env)
    assert p_run.returncode == 0 and p_run.stdout.strip() == expected_stdout, (p_run.returncode, p_run.stdout, p_run.stderr)

    p_build = run_cli(['build', str(src), '-o', str(out_bin)], env)
    assert p_build.returncode == 0 and out_bin.is_file(), (p_build.returncode, p_build.stdout, p_build.stderr)
    p_exec = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30)
    assert p_exec.returncode == 0 and p_exec.stdout.strip() == expected_stdout, (p_exec.returncode, p_exec.stdout, p_exec.stderr)


def main():
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix='tersus-ghost-modes-') as td:
        tmp = Path(td)
        assert_rejected_all_modes('broken_ghost_fn', BROKEN_GHOST_FN, tmp, env)
        assert_rejected_all_modes('broken_generic_ghost_fn', BROKEN_GENERIC_GHOST_FN, tmp, env)
        assert_rejected_all_modes('broken_contract_with_ghost', BROKEN_CONTRACT_WITH_GHOST, tmp, env)
        assert_accepted_all_modes('valid_ghost_and_contract', VALID_GHOST_AND_CONTRACT, '42', tmp, env)
        assert_refusal_lands_on_its_frame(tmp, env)
        # One worker sends every lemma in one batch; the default pools them into several. New
        # bodies keep the cached verdicts of the first pass from taking any frame out of the batch.
        assert_refusal_lands_on_its_frame(tmp, dict(env, TERSUS_VAL_WORKERS='1'), all_modes=False, salt=100)

    p_driver = run_cli(['llvm', 'lib/validation/driver.tersus'], env, timeout=240)
    assert p_driver.returncode == 0, f'llvm driver.tersus failed: {p_driver.stderr}'
    assert 'define ' in p_driver.stdout and '@tersus_main' in p_driver.stdout, 'driver.tersus IR missing @tersus_main'
    print('ghost_validation_modes: OK')


if __name__ == '__main__':
    main()
