#!/usr/bin/env python3
"""Verify ghost functions and proof contracts are rejected identically across check/llvm/run/build,
and verify content-addressed validated-source proof stripping preserves bit-for-bit IR parity,
1-byte tamper invalidation, and proof-line growth invariance."""
import fnmatch
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


TERSUS = Path(sys.argv[1]).resolve()
REPO = Path(__file__).resolve().parents[2]

PROF_ALLOC_RE = re.compile(r"^\[PROF:[A-Z0-9]+\]\s+(\S+):\s+\d+ms\s+\(allocs=(\d+)\s+bytes=(\d+)")
WARM_CACHE_PATTERNS = (
    "runtime-*.o",
    "entry-*.o",
    "hosted-*.o",
    "validator-*",
    "std-cache-*",
)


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

HEAVY_GHOST_PARITY = '''ghost struct Witness { pub tag: Int };
trait Tag { fn tag(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; };
impl Tag for Int { fn tag(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 2; }; };
ghost fn makeWitness(x: Int) -> Witness [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return.tag = x + x; }] {
    affirm x + x >= x;
    return Witness { tag: x + x };
};
ghost fn chainLemma(a: Int, b: Int) -> Int [{ affirm a >= 0; affirm a <= 1000000; affirm b >= 0; affirm b <= 1000000; }] [{ affirm return = a + b; affirm return >= a; }] {
    s = a + b;
    affirm s >= 0;
    affirm s >= b;
    return s;
};
ghost fn genericLemma<T: Tag>(x: T) -> Int [{ }] [{ affirm return >= 0; }] {
    return x.tag();
};
fn compute(n: Int) -> Int [{ affirm n >= 0; affirm n <= 500000; }] [{ affirm return >= n; }] {
    w = makeWitness(n);
    affirm w.tag = n + n;
    affirm genericLemma(n) >= 0;
    acc = n;
    i = 0;
    while i < n [{ affirm i >= 0; affirm i <= n; affirm acc = n + i; affirm acc >= n; }] shrinks n - i {
        affirm chainLemma(acc, 1) = acc + 1;
        acc = acc + 1;
        i = i + 1;
    };
    affirm acc >= n;
    return acc;
};
return compute(21);
'''

TAMPER_BASE = '''ghost fn helperLemma(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] {
    return x + 1;
};
fn checkedAddOne(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = helperLemma(x); }] {
    affirm helperLemma(x) = x + 1;
    return x + 1;
};
return checkedAddOne(41);
'''


def seed_isolated_cache(dst: Path, env: dict):
    src_env = env.get('TERSUS_CACHE_DIR')
    if src_env:
        src = Path(src_env)
    else:
        xdg = env.get('XDG_CACHE_HOME')
        src = Path(xdg) / 'tersus-native' if xdg else Path.home() / '.cache' / 'tersus-native'
    if not src.is_dir():
        return
    for item in src.iterdir():
        if not any(fnmatch.fnmatch(item.name, pat) for pat in WARM_CACHE_PATTERNS):
            continue
        target = dst / item.name
        if not target.exists():
            try:
                target.symlink_to(item)
            except OSError:
                pass


def parse_base_allocs(stderr: str) -> dict:
    totals = {}
    for line in stderr.splitlines():
        m = PROF_ALLOC_RE.match(line.strip())
        if not m:
            continue
        base = m.group(1).split(':', 1)[0]
        totals[base] = totals.get(base, 0) + int(m.group(2))
    return totals


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def run_cli(args, env, timeout=240):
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


def assert_cold_warm_ir_parity(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-parity'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    src = tmp / 'heavy_ghost_parity.tersus'
    src.write_text(HEAVY_GHOST_PARITY, encoding='utf-8')
    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'
    prof_env['TERSUS_ALLOC_STATS'] = '1'

    p_cold = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_cold.returncode == 0, f'cold llvm failed: {p_cold.stderr}'
    assert '[PROF] val_phys:' in p_cold.stderr or '[PROF] val_run:' in p_cold.stderr or '[PROF] val_encode:' in p_cold.stderr, (
        f'expected cold llvm to run validation:\n{p_cold.stderr}'
    )
    receipts = list(iso_cache.rglob('validated-src-v1-*.ok'))
    assert len(receipts) >= 2, (
        f'expected validator + entry validated-src-v1 receipts after cold llvm, found {len(receipts)} in {iso_cache}'
    )

    p_warm = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_warm.returncode == 0, f'warm llvm failed: {p_warm.stderr}'
    assert '[PROF] val_run:' not in p_warm.stderr and '[PROF] val_encode:' not in p_warm.stderr and '[PROF] val_phys:' not in p_warm.stderr, (
        f'expected warm llvm to skip validation via source receipt:\n{p_warm.stderr}'
    )
    cold_sha = sha256_text(p_cold.stdout)
    warm_sha = sha256_text(p_warm.stdout)
    assert cold_sha == warm_sha, f'cold vs warm LLVM IR mismatch: cold={cold_sha} warm={warm_sha}'

    p_run = run_cli(['--cache-dir', str(iso_cache), 'run', str(src)], env)
    assert p_run.returncode == 0 and p_run.stdout.strip() == '42', (p_run.returncode, p_run.stdout, p_run.stderr)

    out_bin = tmp / 'heavy_ghost_parity.bin'
    p_build = run_cli(['--cache-dir', str(iso_cache), 'build', str(src), '-o', str(out_bin)], env)
    assert p_build.returncode == 0 and out_bin.is_file(), (p_build.returncode, p_build.stdout, p_build.stderr)
    p_exec = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30)
    assert p_exec.returncode == 0 and p_exec.stdout.strip() == '42', (p_exec.returncode, p_exec.stdout, p_exec.stderr)


def assert_one_byte_tamper_rejected(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-tamper'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'

    src = tmp / 'tamper_prog.tersus'
    src.write_text(TAMPER_BASE, encoding='utf-8')
    p_warm1 = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_warm1.returncode == 0, f'initial tamper-base llvm failed: {p_warm1.stderr}'
    p_warm2 = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_warm2.returncode == 0 and sha256_text(p_warm1.stdout) == sha256_text(p_warm2.stdout), 'warm parity failed'
    assert '[PROF] val_run:' not in p_warm2.stderr and '[PROF] val_encode:' not in p_warm2.stderr and '[PROF] val_phys:' not in p_warm2.stderr, (
        f'expected second tamper-base llvm to hit warm source receipt:\n{p_warm2.stderr}'
    )

    mutations = [
        ('ghost_fn_body', TAMPER_BASE.replace('    return x + 1;\n};', '    return x + 2;\n};', 1)),
        ('ensures_contract', TAMPER_BASE.replace('affirm return = helperLemma(x);', 'affirm return > helperLemma(x);', 1)),
        ('body_affirm', TAMPER_BASE.replace('affirm helperLemma(x) = x + 1;', 'affirm helperLemma(x) > x + 1;', 1)),
    ]
    for label, mutated in mutations:
        diff_bytes = sum(1 for a, b in zip(TAMPER_BASE.encode('utf-8'), mutated.encode('utf-8')) if a != b)
        assert len(mutated.encode('utf-8')) == len(TAMPER_BASE.encode('utf-8')) and diff_bytes == 1, (
            f'expected exact 1-byte mutation for {label}, got diff_bytes={diff_bytes}'
        )
        src.write_text(mutated, encoding='utf-8')
        out_bin = tmp / f'tamper_{label}.bin'
        for mode, args in [('llvm', ['--cache-dir', str(iso_cache), 'llvm', str(src)]), ('build', ['--cache-dir', str(iso_cache), 'build', str(src), '-o', str(out_bin)])]:
            proc = run_cli(args, env)
            assert proc.returncode != 0, f'1-byte tamper ({label}, {mode}) was NOT rejected!'
            assert 'Validation failed' in proc.stderr or 'Could not prove' in proc.stderr, (
                f'1-byte tamper ({label}, {mode}) failed without validation error:\n{proc.stderr}'
            )
            if mode == 'build':
                assert not out_bin.exists(), f'1-byte tamper ({label}, build) wrote binary despite validation failure'


def build_proof_growth_source(n_lemmas: int) -> str:
    lines = []
    for k in range(n_lemmas):
        lines.append(
            f'ghost fn lemma{k}(a: Int, b: Int) -> Int '
            f'[{{ affirm a >= 0; affirm b >= 0; }}] '
            f'[{{ affirm return = a; affirm return >= 0; }}] {{\n'
            f'    affirm a + b >= 0;\n'
            f'    affirm a + b >= a;\n'
            f'    affirm a + b >= b;\n'
            f'    affirm a + b + {k} >= a + b;\n'
            f'    return a;\n'
            f'}};'
        )
    ens_clauses = ' '.join(f'affirm lemma{k}(n, 0) = n;' for k in range(min(n_lemmas, 20)))
    body_affirms = '\n'.join(f'        affirm lemma{k}(n, i) = n;' for k in range(n_lemmas))
    lines.append(
        f'fn compute(n: Int) -> Int [{{ affirm n >= 0; affirm n <= 500000; }}] [{{ affirm return = n + n; {ens_clauses} }}] {{\n'
        f'    acc = n;\n'
        f'    i = 0;\n'
        f'    while i < n [{{ affirm i >= 0; affirm i <= n; affirm acc = n + i; }}] shrinks n - i {{\n'
        f'{body_affirms}\n'
        f'        acc = acc + 1;\n'
        f'        i = i + 1;\n'
        f'    }};\n'
        f'    affirm acc = n + n;\n'
        f'    return acc;\n'
        f'}};\n'
        f'return compute(21);\n'
    )
    return '\n'.join(lines)


def assert_proof_growth_invariance(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-growth'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    small_src = tmp / 'proof_small.tersus'
    huge_src = tmp / 'proof_huge.tersus'
    small_src.write_text(build_proof_growth_source(1), encoding='utf-8')
    huge_src.write_text(build_proof_growth_source(40), encoding='utf-8')

    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'
    prof_env['TERSUS_ALLOC_STATS'] = '1'

    # Certify small, then measure warm llvm
    p_sc = run_cli(['--cache-dir', str(iso_cache), 'check', str(small_src)], env)
    assert p_sc.returncode == 0, f'small check failed: {p_sc.stderr}'
    p_sw = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(small_src)], prof_env)
    assert p_sw.returncode == 0, f'small warm llvm failed: {p_sw.stderr}'
    small_warm_allocs = parse_base_allocs(p_sw.stderr)

    # Measure huge cold llvm (writes receipt), then huge warm llvm
    p_hc = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(huge_src)], prof_env)
    assert p_hc.returncode == 0, f'huge cold llvm failed: {p_hc.stderr}'
    huge_cold_allocs = parse_base_allocs(p_hc.stderr)

    p_hw = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(huge_src)], prof_env)
    assert p_hw.returncode == 0, f'huge warm llvm failed: {p_hw.stderr}'
    huge_warm_allocs = parse_base_allocs(p_hw.stderr)

    # Exact bit-for-bit LLVM IR parity between 1-lemma and 40-lemma programs
    assert sha256_text(p_sw.stdout) == sha256_text(p_hw.stdout) == sha256_text(p_hc.stdout), (
        'proof-growth LLVM IR mismatch between small, huge-cold, and huge-warm'
    )

    cold_elab = huge_cold_allocs.get('fe_elaborate', 0)
    warm_elab = huge_warm_allocs.get('fe_elaborate', 0)
    small_elab = small_warm_allocs.get('fe_elaborate', 0)
    cold_low = huge_cold_allocs.get('fe_lower', 0)
    warm_low = huge_warm_allocs.get('fe_lower', 0)
    small_low = small_warm_allocs.get('fe_lower', 0)
    assert cold_elab > small_elab and warm_elab > 0 and small_elab > 0, (small_warm_allocs, huge_cold_allocs, huge_warm_allocs)
    # Adding 40x ghost fns + contracts + affirms should collapse >75% of the incremental elaboration overhead on warm llvm.
    cold_delta = cold_elab - small_elab
    warm_delta = warm_elab - small_elab
    assert warm_delta < cold_delta * 0.25, (
        f'expected warm stripped incremental fe_elaborate delta ({warm_delta}) < 25% of cold delta ({cold_delta})'
    )
    elab_growth = warm_delta / float(small_elab)
    low_growth = (warm_low - small_low) / float(small_low) if small_low > 0 else 0.0
    assert elab_growth < 0.10, (
        f'warm fe_elaborate grew too much with 40x proofs: small={small_elab}, huge_warm={warm_elab} ({elab_growth*100:.1f}%), huge_cold={cold_elab}'
    )
    assert low_growth < 0.10, (
        f'warm fe_lower grew too much with 40x proofs: small={small_low}, huge_warm={warm_low} ({low_growth*100:.1f}%), huge_cold={cold_low}'
    )


GENERIC_ASSOC_CONST_PROG = '''trait Scale {
    const FACTOR: Int;
    fn base(self: &Self) -> Int [{ }] [{ affirm return >= 0; affirm return <= 1000000; }];
};
struct Pair { pub x: Int };
impl Scale for Pair {
    const FACTOR: Int = 7;
    fn base(self: &Self) -> Int [{ }] [{ affirm return >= 0; affirm return <= 1000000; }] {
        if self.x >= 0 && self.x <= 1000000 { return self.x; };
        return 0;
    };
};
fn scaled<T: Scale>(v: &T) -> Int [{ }] [{ }] {
    return v.base() *| T::FACTOR;
};
p = Pair { x: 6 };
return scaled(&p);
'''

LIFETIME_AND_GHOST_CLOSURE_PROG = '''ghost fn ghostWithClosure(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] {
    f = fn(&self) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] => x + 1;
    return f();
};
fn useLonger<'a, 'b>(x: &'a Int, y: &'b Int) -> &'b Int from (x, y) [{ affirm 'a: 'b; }] {
    affirm live(x);
    affirm 'a: 'b;
    return &x;
};
fn callerOk<'x, 'y>(a: &'x Int, b: &'y Int) -> &'y Int from (a, b) where 'x: 'y {
    return useLonger(&a, &b);
};
fn runWithClosure(n: Int) -> Int [{ affirm n >= 0; affirm n <= 1000000; }] [{ }] {
    affirm ghostWithClosure(n) = n + 1;
    a = n + 1;
    b = 0;
    r = callerOk(&a, &b);
    affirm live(r);
    c = move fn(&self) -> Int => *r +| 1;
    return c();
};
return runWithClosure(40);
'''


def assert_generic_assoc_const_warm_parity(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-assoc-const'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'
    src = tmp / 'assoc_const.tersus'
    src.write_text(GENERIC_ASSOC_CONST_PROG, encoding='utf-8')

    p_cold = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_cold.returncode == 0, f'assoc-const cold llvm failed: {p_cold.stderr}'
    p_warm = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_warm.returncode == 0, f'assoc-const warm llvm failed: {p_warm.stderr}'
    assert '[PROF] val_run:' not in p_warm.stderr and '[PROF] val_encode:' not in p_warm.stderr and '[PROF] val_phys:' not in p_warm.stderr, (
        f'expected assoc-const warm llvm to hit source receipt:\n{p_warm.stderr}'
    )
    assert sha256_text(p_cold.stdout) == sha256_text(p_warm.stdout), 'assoc-const cold vs warm LLVM IR mismatch'

    p_run = run_cli(['--cache-dir', str(iso_cache), 'run', str(src)], env)
    assert p_run.returncode == 0 and p_run.stdout.strip() == '42', (p_run.returncode, p_run.stdout, p_run.stderr)


def assert_package_root_std_tamper_rejected(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-pkg-std'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    # Minimal standalone user `std` package (invoked with ONLY `--package-root std=...`, no `--std-root`),
    # so capture sees `hasUserStd = true` and `cap.hasStd = false`, genuinely exercising `!noPrelude && !cap.hasStd`.
    custom_std = tmp / 'custom-std'
    (custom_std / 'prelude').mkdir(parents=True)
    (custom_std / 'package.tersus').write_text('noPrelude = true;\n', encoding='utf-8')
    prelude_path = custom_std / 'prelude' / 'prelude.tersus'
    prelude_ok = (
        'pub ghost fn preludeCustomLemma(x: Int) -> Int [{ affirm x > 0; }] [{ affirm return = x; }] {\n'
        '    return x;\n'
        '};\n'
    )
    prelude_path.write_text(prelude_ok, encoding='utf-8')

    src = tmp / 'uses_implicit_std.tersus'
    src.write_text(
        'fn main(x: Int) -> Int [{ affirm x > 0; }] [{ affirm return = x; }] {\n'
        '    affirm preludeCustomLemma(x) = x;\n'
        '    return x;\n'
        '};\n'
        'return main(42);\n',
        encoding='utf-8',
    )

    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'
    base_flags = ['--cache-dir', str(iso_cache), '--package-root', f'std={custom_std}']

    p_cold = run_cli([*base_flags, 'llvm', str(src)], prof_env)
    assert p_cold.returncode == 0, f'implicit --package-root std cold llvm failed: {p_cold.stderr}'
    assert '[PROF] val_phys:' in p_cold.stderr or '[PROF] val_run:' in p_cold.stderr or '[PROF] val_encode:' in p_cold.stderr, (
        f'expected implicit --package-root std cold llvm to run validation:\n{p_cold.stderr}'
    )
    p_warm = run_cli([*base_flags, 'llvm', str(src)], prof_env)
    assert p_warm.returncode == 0 and sha256_text(p_cold.stdout) == sha256_text(p_warm.stdout), (
        f'implicit --package-root std warm parity failed: {p_warm.stderr}'
    )
    assert '[PROF] val_run:' not in p_warm.stderr and '[PROF] val_encode:' not in p_warm.stderr and '[PROF] val_phys:' not in p_warm.stderr, (
        f'expected implicit --package-root std warm hit:\n{p_warm.stderr}'
    )

    # 1-byte tamper in implicit std prelude ghost fn must invalidate receipt and be rejected
    prelude_bad = prelude_ok.replace('    return x;\n};', '    return 0;\n};', 1)
    assert len(prelude_bad.encode('utf-8')) == len(prelude_ok.encode('utf-8'))
    assert sum(1 for a, b in zip(prelude_ok.encode('utf-8'), prelude_bad.encode('utf-8')) if a != b) == 1
    prelude_path.write_text(prelude_bad, encoding='utf-8')
    p_bad = run_cli([*base_flags, 'llvm', str(src)], env)
    assert p_bad.returncode != 0, 'implicit --package-root std 1-byte tamper was NOT rejected!'
    assert 'Validation failed' in p_bad.stderr or 'Could not prove' in p_bad.stderr, (
        f'implicit --package-root std tamper failed without validation error:\n{p_bad.stderr}'
    )


def assert_duplicate_package_root_order_rejected(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-dup-root'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    pkg_ok = tmp / 'dep-ok'
    pkg_ok.mkdir()
    (pkg_ok / 'package.tersus').write_text('', encoding='utf-8')
    (pkg_ok / 'lib.tersus').write_text(
        'pub ghost fn checkVal(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] {\n'
        '    return x + 1;\n'
        '};\n'
        'pub fn compute(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] {\n'
        '    affirm checkVal(x) = x + 1;\n'
        '    return x + 1;\n'
        '};\n',
        encoding='utf-8',
    )

    pkg_bad = tmp / 'dep-bad'
    pkg_bad.mkdir()
    (pkg_bad / 'package.tersus').write_text('', encoding='utf-8')
    (pkg_bad / 'lib.tersus').write_text(
        'pub ghost fn checkVal(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] {\n'
        '    return x + 2;\n'
        '};\n'
        'pub fn compute(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return = x + 1; }] {\n'
        '    affirm checkVal(x) = x + 1;\n'
        '    return x + 1;\n'
        '};\n',
        encoding='utf-8',
    )

    src = tmp / 'dup_root_entry.tersus'
    src.write_text('import dep::lib { compute };\nreturn compute(41);\n', encoding='utf-8')

    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'
    ok_first = ['--cache-dir', str(iso_cache), '--package-root', f'dep={pkg_ok}', '--package-root', f'dep={pkg_bad}']
    bad_first = ['--cache-dir', str(iso_cache), '--package-root', f'dep={pkg_bad}', '--package-root', f'dep={pkg_ok}']

    p_cold = run_cli([*ok_first, 'llvm', str(src)], prof_env)
    assert p_cold.returncode == 0, f'dup-root ok-first cold llvm failed: {p_cold.stderr}'
    p_warm = run_cli([*ok_first, 'llvm', str(src)], prof_env)
    assert p_warm.returncode == 0 and sha256_text(p_cold.stdout) == sha256_text(p_warm.stdout), (
        f'dup-root ok-first warm parity failed: {p_warm.stderr}'
    )
    assert '[PROF] val_run:' not in p_warm.stderr and '[PROF] val_encode:' not in p_warm.stderr and '[PROF] val_phys:' not in p_warm.stderr, (
        f'expected dup-root ok-first warm hit:\n{p_warm.stderr}'
    )

    # Reversing duplicate --package-root order must miss receipt and reject dep-bad
    p_rev = run_cli([*bad_first, 'llvm', str(src)], env)
    assert p_rev.returncode != 0, 'reversed duplicate --package-root order was NOT rejected!'
    assert 'Validation failed' in p_rev.stderr or 'Could not prove' in p_rev.stderr, (
        f'reversed duplicate --package-root failed without validation error:\n{p_rev.stderr}'
    )


def assert_lifetime_and_ghost_closure_warm_parity(tmp: Path, env: dict):
    iso_cache = tmp / 'cache-lt-gclosure'
    iso_cache.mkdir()
    seed_isolated_cache(iso_cache, env)

    prof_env = env.copy()
    prof_env['TERSUS_PROFILE'] = '1'
    src = tmp / 'lt_ghost_closure.tersus'
    src.write_text(LIFETIME_AND_GHOST_CLOSURE_PROG, encoding='utf-8')

    p_cold = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_cold.returncode == 0, f'lifetime+ghost-closure cold llvm failed: {p_cold.stderr}'
    p_warm = run_cli(['--cache-dir', str(iso_cache), 'llvm', str(src)], prof_env)
    assert p_warm.returncode == 0, f'lifetime+ghost-closure warm llvm failed: {p_warm.stderr}'
    assert '[PROF] val_run:' not in p_warm.stderr and '[PROF] val_encode:' not in p_warm.stderr and '[PROF] val_phys:' not in p_warm.stderr, (
        f'expected lifetime+ghost-closure warm hit:\n{p_warm.stderr}'
    )
    assert sha256_text(p_cold.stdout) == sha256_text(p_warm.stdout), (
        'lifetime+ghost-closure cold vs warm LLVM IR mismatch'
    )

    p_run = run_cli(['--cache-dir', str(iso_cache), 'run', str(src)], env)
    assert p_run.returncode == 0 and p_run.stdout.strip() == '42', (p_run.returncode, p_run.stdout, p_run.stderr)


def main():
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix='tersus-ghost-modes-') as td:
        tmp = Path(td)
        assert_rejected_all_modes('broken_ghost_fn', BROKEN_GHOST_FN, tmp, env)
        assert_rejected_all_modes('broken_generic_ghost_fn', BROKEN_GENERIC_GHOST_FN, tmp, env)
        assert_rejected_all_modes('broken_contract_with_ghost', BROKEN_CONTRACT_WITH_GHOST, tmp, env)
        assert_accepted_all_modes('valid_ghost_and_contract', VALID_GHOST_AND_CONTRACT, '42', tmp, env)
        assert_cold_warm_ir_parity(tmp, env)
        assert_one_byte_tamper_rejected(tmp, env)
        assert_proof_growth_invariance(tmp, env)
        assert_generic_assoc_const_warm_parity(tmp, env)
        assert_package_root_std_tamper_rejected(tmp, env)
        assert_duplicate_package_root_order_rejected(tmp, env)
        assert_lifetime_and_ghost_closure_warm_parity(tmp, env)

    p_driver = run_cli(['llvm', 'lib/validation/driver.tersus'], env, timeout=360)
    assert p_driver.returncode == 0, f'llvm driver.tersus failed: {p_driver.stderr}'
    assert 'define ' in p_driver.stdout and '@tersus_main' in p_driver.stdout, 'driver.tersus IR missing @tersus_main'
    print('ghost_validation_modes: OK')


if __name__ == '__main__':
    main()
