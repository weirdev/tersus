"""Replay verified inputs, including aliased shared arguments and a loop swapping owners."""
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().with_suffix('')
ROOT = HERE.parents[2]
DECL = 'call void @llvm.experimental.noalias.scope.decl(metadata '
ON = 'replay-check-opt list-noalias'
DOMAIN = '!0 = distinct !{!0, !"tersus.list"}'


def run(*args, **kwargs):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=300, **kwargs)
    assert result.returncode == 0, (args, result.stderr[-2000:])
    return result.stdout


def body(ir, name):
    match = re.search(r'^define [^\n]*@"fn\.' + name + r'"\(.*?^}', ir, re.M | re.S)
    assert match, name
    return match.group()


def tags(ir, name, expected):
    fn = body(ir, name)
    decls = [line.strip()[len(DECL):-1] for line in fn.splitlines() if DECL in line]
    assert len(decls) == 2 and decls[0] != decls[1], fn
    assert fn.split('entry:\n', 1)[1].split('br label', 1)[0].count(DECL) == 2
    assert all(scope.startswith('!{!{!"') and name in scope and scope.endswith(', !0}}') for scope in decls)
    accesses = [line for line in fn.splitlines() if '!alias.scope' in line or '!noalias' in line]
    assert len(accesses) == len(expected), fn
    for line, (op, side) in zip(accesses, expected):
        assert op in line and line.endswith(f', !alias.scope {decls[side]}, !noalias {decls[1-side]}'), line
        assert 'ptr %l.' not in line, line


def test(compiler, tmp):
    env = os.environ.copy()
    env.pop('TERSUS_DUMP_PASS_DIR', None)
    clang = env.get('TERSUS_CLANG', 'clang')
    runtime = Path(env.get('TERSUS_RUNTIME_SEED_FILE', ROOT / 'bootstrap/runtime.ll')).resolve()
    assert hashlib.sha256(runtime.read_bytes()).hexdigest() == (ROOT / 'bootstrap/runtime.sha256').read_text().split()[0]
    # A shared parameter cannot be rebound even before ownership. The `changed` case
    # below covers the permitted but ambiguous reassignment of a derived reference.
    bad = tmp / 'rebind.tersus'
    bad.write_text('fn rebind(a: &List<Int>, b: &List<Int>) -> Int { a = b; return 0; };\n'
                   'a = [1]; b = [2]; return rebind(&a, &b);\n')
    rejected = subprocess.run([compiler, 'check', bad], cwd=ROOT, capture_output=True, env=env, timeout=300)
    assert rejected.returncode and b'a is borrowed' in rejected.stderr, rejected.stderr
    split = tmp / 'split'
    run(compiler, '--package-root', f'compiler={ROOT / "compiler"}', 'build', HERE / 'split.tersus', '-o', split, env=env)
    flags = ['-ffreestanding', '-fno-builtin', '-Wno-override-module']
    for case, answer in [('swap', b'304\n'), ('access', b'52\n')]:
        directory = tmp / case
        directory.mkdir()
        normal = run(compiler, 'llvm', HERE / (case + '.tersus'), env=env | {'TERSUS_DUMP_PASS_DIR': str(directory)})
        captured, = directory.glob('*_em_mono-ownership-emit.req')
        header, _, data = captured.read_bytes().partition(b'\n')
        prefix = b'pass mono-ownership-emit verify-pruned '
        assert header.startswith(prefix), header

        def request(options):
            req = directory / 'replay.req'
            req.write_bytes(prefix + options.encode() + b' ' + header[len(prefix):] + b'\n' + data)
            return [compiler, 'replay-pass', 'em', req, '-o', '-']

        def replay(options):
            meta, _, ir = run(*request(options), env=env).partition(b'\n')
            assert meta == b'tersus-emit 1 hosted 0'
            return ir

        assert replay('replay-check-opt') == normal
        plain = replay('replay-no-opt')
        refused = subprocess.run(request('replay-no-opt list-noalias'), cwd=ROOT, capture_output=True, env=env, timeout=300)
        assert refused.returncode and b'unknown emit option: list-noalias' in refused.stderr, refused.stderr
        assert b'noalias.scope.decl' not in plain + normal and b'!alias.scope' not in plain + normal
        ir = replay(ON).decode()
        assert ir.count(DOMAIN) == 1
        if case == 'access':
            tags(ir, 'both', [('load i64', 0), ('load i64', 0), ('store i64', 1), ('load i64', 1)])
            tags(ir, 'scaled', [('load double', 0), ('load double', 1), ('store double', 1)])
            assert '@"fn.plusOne"(' in body(ir, 'withCall')
            assert ' call ' not in body(ir, 'twoMutable')
            for fn in ['changed', 'exchange', 'twoMutable', 'withCall', 'replaceHeader', 'interior', 'raw']:
                text = body(ir, fn)
                assert DECL not in text and '!alias.scope' not in text and '!noalias' not in text, text
        else:
            tags(ir, 'upd', [('load i64', 0), ('store i64', 1)])
            profile = ' profile-source swap.tersus'
            debug = replay(ON + profile)
            assert b'!DICompileUnit' in debug and debug == replay('replay-check-opt' + profile)
            assert b'!alias.scope' not in debug and b'noalias.scope.decl' not in debug
            # Units share the distinct domain, but never a scope identifier.
            units = []
            for prefix_name, unit in [('c1_', 'compiler'), ('f1_', 'frontend'), ('e1_', 'emitter')]:
                opts = f'{ON} symbol-prefix {prefix_name} entry-symbol __tersus_unit_{unit}'
                if units:
                    opts += ' external-rt-state no-decls'
                chunk = replay(opts)
                assert all(prefix_name.encode() in line for line in chunk.splitlines() if b'!alias.scope' in line)
                assert chunk.count(DECL.encode()) == 2
                assert chunk.count(DOMAIN.encode()) == (0 if units else 1)
                units.append(chunk)
            merged = tmp / 'units.ll'
            merged.write_bytes(b'\n'.join(units))
            run(clang, *flags, '-c', merged, '-o', tmp / 'units.o')
        source = directory / 'tagged.ll'
        source.write_text(ir)
        assert run(split, source) == b'0\n'
        chunks = sorted(directory.glob('tagged.ll.*.ll'))
        assert len(chunks) == 3
        for chunk in chunks:
            text = chunk.read_text()
            assert text.count(DOMAIN) == 1 and 'declare void @llvm.experimental.noalias.scope.decl' in text
            if case == 'swap':
                # Catch pre-link unrolling before ThinLTO imports the update helper.
                assert len(re.findall(r'^define .*@"fn\.(?:upd|run)"\(', text, re.M)) <= 1
        for sources, opts in [([source], ['-O2']), (chunks, ['-O2', '-flto=thin', '-fuse-ld=lld', '-Wl,-u,tersus_entry_thunk'])]:
            exe = directory / 'run'
            run(clang, *flags, *opts, '-nostdlib', '-static', *sources, runtime, ROOT / 'bootstrap/entry_fast.ll', '-o', exe)
            assert run(exe) == answer, (case, opts)
        print(f'{case}: verified scopes, -O2 and split ThinLTO', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('list_noalias requires Python assertions enabled')
    with tempfile.TemporaryDirectory(prefix='tersus-list-noalias-') as d:
        test(Path(sys.argv[1]).resolve(), Path(d))
