#!/usr/bin/env python3
"""Verify opt-in line records, final DWARF, and real build diagnostics.

Run from tersus/: python3 tests/integration/profile_build.py ./tersus
Requires clang, ld.lld and llvm-dwarfdump. TERSUS_CLANG selects clang.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


SOURCE = '''\
fn step(x: Int) -> Int [{ affirm x >= -1000000; affirm x <= 1000000; }] [{ affirm return >= -1000000000007; affirm return <= 1000000000007; }] {
    y = x * x;
    return y + 7;
};

@inline(always)
fn marker() -> Int [{ }] [{ affirm return = 0; }] {
    first = letter(80u8);
    second = letter(81u8);
    return first + second;
};

@noinline
fn scan(n: Int) -> Int [{ affirm n >= -1000000; affirm n <= 1000000; }] [{ }] {
    a = step(n);
    effect = marker();
    return a + 11 + effect;
};

@noinline
fn letter(b: Byte) -> Int [{ }] [{ affirm return = 0; }] {
    writeByte(b);
    return 0;
};

ac = argCount();
result = if ac <= 1000000 { scan(ac) } else { 0 };
return result;
'''


def run(args, **kwargs):
    proc = subprocess.run(args, capture_output=True, text=True, timeout=360, **kwargs)
    assert proc.returncode == 0, (args, proc.returncode, proc.stdout, proc.stderr)
    assert 'invalid debug info' not in proc.stderr, proc.stderr
    return proc.stdout


def check_ir(ir, path):
    assert 'emissionKind: LineTablesOnly' in ir
    assert 'DILocalVariable' not in ir
    assert str(path.parent.resolve()) not in ir
    assert 'filename: "sample.profile.tersus"' in ir
    nodes = dict(re.findall(r'^!(\d+) = (.*)$', ir, re.M))
    scan = next(body for body in re.findall(r'^define [^\n]+\n.*?^}', ir, re.M | re.S)
                if 'scan' in body.splitlines()[0])
    scan_scope = re.search(r'!dbg !(\d+) \{', scan).group(1)
    assert 'name: "scan"' in nodes[scan_scope]

    def locations(op):
        return [nodes[i] for i in re.findall(rf'^ *[^\n]*{re.escape(op)}[^\n]*, !dbg !(\d+)$', scan, re.M)]

    loc, = locations('mul nsw i64')
    innermost, call_site = re.search(r'line: 2, column: 5, scope: !(\d+), inlinedAt: !(\d+)', loc).groups()
    assert 'name: "step"' in nodes[innermost]
    assert f'line: 15, column: 5, scope: !{scan_scope})' in nodes[call_site]
    assert any(f'line: 16, column: 5, scope: !{scan_scope})' in location for location in locations('marker'))
    assert any(f'line: 17, column: 5, scope: !{scan_scope})' in location for location in locations('add nsw i64'))


def check_split(ir, tmp, clang):
    # Follow the materializer's header/body contract on this small fixture.
    # Put the alwaysinline marker and its caller in different ThinLTO inputs.
    header = ir.split('; @tersus-hdr-begin\n')[1].split('; @tersus-hdr-end\n')[0]
    parts = re.findall(r'^; @tersus-fn (.*?)\n(.*?)^; @tersus-fn-end$', ir, re.M | re.S)
    assert len(parts) > 1
    side = [i for i, (decl, _) in enumerate(parts) if 'marker' in decl]
    assert len(side) == 1, side
    objs = []
    for i, indices in enumerate([side, [j for j in range(len(parts)) if j not in side]]):
        ll = tmp / f'chunk{i}.ll'
        ll.write_text(f'source_filename = "chunk{i}.ll"\n' + header + '\n'.join(
            body if j in indices else decl for j, (decl, body) in enumerate(parts)) + '\n')
        obj = ll.with_suffix('.o')
        run([clang, '-O2', '-flto=thin', '-Wno-override-module', '-c', ll, '-o', obj])
        assert obj.read_bytes().startswith(b'BC\xc0\xde'), obj
        objs.append(obj)
    # A partial link keeps program/runtime imports unresolved but still runs LTO.
    linked = tmp / 'split.o'
    run([clang, '-fuse-ld=lld', '-flto=thin', '-nostdlib', '-no-pie', '-Wl,-r', *objs, '-o', linked])
    return linked


def check_package(compiler, tmp, profile):
    pkg = tmp / 'app'
    for branch, value in [('left', 1), ('right', 2)]:
        directory = pkg / branch / 'wire'
        directory.mkdir(parents=True)
        (directory / 'wire.tersus').write_text(f'@noinline\nfn number() -> Int {{ return {value}; }};\n')
    (pkg / 'package.tersus').write_text('noPrelude = true;\n')
    dep = tmp / 'vendor' / 'actual'
    dep.mkdir(parents=True)
    (dep / 'package.tersus').write_text('noPrelude = true;\n')
    (dep / 'origin.v1.tersus').write_text('@noinline\nfn probe(x: Int) -> Int {\n    return x +| 39;\n};\n')
    (pkg / 'main.tersus').write_text('import app::left::wire as left;\n'
                                     'import app::right::wire as right;\n'
                                     'import dep::origin { probe };\n'
                                     'return probe(left::number() +| right::number());\n')
    repo = Path(__file__).resolve().parents[2]
    ir = run([compiler, '--repo-root', repo, '--package-root', 'dep=vendor/actual',
              'llvm', 'app/main.tersus'], cwd=tmp, env=profile)
    for path in ('app/main.tersus', 'app/left/wire/wire.tersus', 'app/right/wire/wire.tersus'):
        assert f'filename: "{path}"' in ir, path
    nodes = dict(re.findall(r'^!(\d+) = (.*)$', ir, re.M))
    probe = re.search(r'^define [^\n]*@"fn\.[^"]+\$probe"[^\n]*!dbg !(\d+) \{\n(.*?)^}', ir, re.M | re.S)
    assert probe, 'missing source scope for the imported probe'
    scope = nodes[probe[1]]
    file = re.search(r'file: !(\d+)', scope).group(1)
    assert 'filename: "vendor/actual/origin.v1.tersus"' in nodes[file], nodes[file]
    inst = re.search(r'\b(?:add (?:nsw )?i64|sadd\.(?:with\.overflow|sat\.i64))[^\n]*!dbg !(\d+)', probe[2])
    assert inst, 'missing location on the imported arithmetic instruction'
    loc = nodes[inst[1]]
    assert f'line: 3, column: 5, scope: !{probe[1]})' in loc, loc
    assert str(tmp) not in ir


def check_remarks(driver, src, tmp, profile):
    def build(name, mode, pattern):
        output = tmp / name
        proc = subprocess.run([*driver, 'build', src.name, '-o', output, f'--lto={mode}',
                               f'--opt-remarks={pattern}'], cwd=tmp, env=profile,
                              capture_output=True, text=True, timeout=180)
        return proc, output

    for mode, pattern in [('off', '^inline$'), ('thin', '^asm-printer$')]:
        proc, elf = build(f'remarks-{mode}', mode, pattern)
        assert proc.returncode == 0 and not proc.stdout, (proc.stdout, proc.stderr)
        assert 'invalid debug info' not in proc.stderr, proc.stderr
        if mode == 'off':
            assert re.search(r'sample\.profile\.tersus:16:5:.*\[-Rpass=inline\]', proc.stderr), proc.stderr
            assert set(re.findall(r'\[-Rpass(?:-missed|-analysis)?=([^\]]+)\]', proc.stderr)) == {'inline'}
        else:
            # The pre-link Clang invocation emits bitcode, not machine instructions.
            assert re.search(r'sample\.profile\.tersus:\d+:\d+:.*instructions in function', proc.stderr), proc.stderr
        assert run([elf, 'arg']).startswith('PQ')
        run(['llvm-dwarfdump', '--verify', elf])

        missed, quiet = build(f'no-match-{mode}', mode, '^not-a-tersus-llvm-pass$')
        assert missed.returncode == 0 and not missed.stderr, missed.stderr
        assert run([quiet, 'arg']) == run([elf, 'arg'])

        invalid, unpublished = build(f'invalid-regex-{mode}', mode, '[')
        assert invalid.returncode == 1 and "-Rpass=[" in invalid.stderr, invalid.stderr
        assert not unpublished.exists()

    empty, unpublished = build('empty-regex', 'off', '')
    assert empty.returncode == 2 and 'unexpected argument to build: --opt-remarks=' in empty.stderr, empty.stderr
    assert not unpublished.exists()


def check_large_diagnostics(driver, src, tmp, profile, clang):
    wrapper = tmp / 'clang-wrapper'
    wrapper.write_text(f'#!{sys.executable}\n' + '''\
import os
import subprocess
import sys
from pathlib import Path

args = sys.argv[1:]
status = subprocess.call([os.environ['TEST_CLANG'], *args])
if status == 0 and '-c' in args and '-fno-lto' in args and '-###' not in args:
    obj = Path(args[args.index('-o') + 1])
    if obj.name.startswith('prog-'):
        sys.stdout.buffer.write(b'clang stdout marker\\n')
        sys.stdout.buffer.flush()
        for _ in range(257):
            sys.stderr.buffer.write(b'x' * 65536)
        sys.stderr.buffer.write(b'\\nclang stderr tail marker\\n')
        sys.stderr.buffer.flush()
        status = int(os.environ['TEST_CLANG_STATUS'])
sys.exit(status)
''')
    wrapper.chmod(0o755)
    for status, diagnostic_opt in [(0, '--opt-remarks=^not-a-tersus-llvm-pass$'), (23, '--build-info')]:
        elf = tmp / f'large-diagnostics-{status}'
        log = elf.with_suffix('.log')
        env = {**profile, 'TERSUS_CLANG': str(wrapper), 'TEST_CLANG': clang,
               'TEST_CLANG_STATUS': str(status)}
        with log.open('wb') as stderr:
            proc = subprocess.run([*driver, 'build', src.name, '-o', elf, '--lto=off', diagnostic_opt],
                                  cwd=tmp, env=env, stdout=subprocess.PIPE, stderr=stderr, timeout=180)
        assert b'clang stdout marker' not in proc.stdout, proc.stdout
        with log.open('rb') as stderr:
            head = stderr.read(8192)
            size = stderr.seek(0, os.SEEK_END)
            assert size > 16 * 1024 * 1024, (status, size, head)
            stderr.seek(-256, os.SEEK_END)
            tail = stderr.read()
        assert b'clang stdout marker\n' in head, head
        assert b'clang stderr tail marker\n' in tail, tail
        if status == 0:
            assert proc.returncode == 0 and run([elf, 'arg']).startswith('PQ'), (proc.returncode, tail)
        else:
            assert proc.returncode == 1 and b'clang object compile failed (exit status 23)' in tail, tail
            assert not elf.exists()


def check_nested_without_origin(driver, tmp, profile):
    src = tmp / 'nested.tersus'
    body = ''.join(f'        y = (y ^ (y >> {i})) *% {2 * i + 1}u64;\n' for i in range(1, 17))
    src.write_text('fn outer(x: U64) -> U64 {\n'
                   '    fn nested(y: U64) -> U64 {\n' + body +
                   '        return y;\n'
                   '    };\n'
                   '    return nested(x);\n'
                   '};\n'
                   'return intrinsic::bitCastI64(outer(intrinsic::bitCastU64(argCount())));\n')
    ir = run([*driver, 'llvm', src.name], cwd=tmp, env=profile)
    metadata = dict(re.findall(r'^!(\d+) = (.*)$', ir, re.M))
    scope, = re.findall(r'^define [^\n]*nested[^\n]* !dbg !(\d+) \{', ir, re.M)
    file_id = re.search(r'\bfile: !(\d+)', metadata[scope]).group(1)
    assert 'filename: "<unknown>"' in metadata[file_id], metadata[file_id]


def main(compiler, tmp):
    env = os.environ.copy()
    env.pop('TERSUS_PROFILE_BUILD', None)
    profile = {**env, 'TERSUS_PROFILE_BUILD': '1'}
    clang = env.get('TERSUS_CLANG', 'clang')
    repo = Path(__file__).resolve().parents[2]
    driver = [compiler, '--repo-root', repo]
    src = tmp / 'sample.profile.tersus'
    src.write_text(SOURCE)

    plain = run([*driver, 'llvm', src.name], cwd=tmp, env=env)
    assert not re.search(r'!dbg|!llvm\.dbg|!DICompileUnit', plain)
    ir = run([*driver, 'llvm', src.name], cwd=tmp, env=profile)
    check_ir(ir, src)
    subprocess_ir = run([*driver, 'llvm', src.name], cwd=tmp,
                        env={**profile, 'TERSUS_INPROC_WORKERS': '0'})
    assert ir == subprocess_ir
    stripped = re.sub(r'(?:,)? !dbg !\d+', '', ir)
    stripped = re.sub(r'^!.*\n', '', stripped, flags=re.M)
    assert stripped == plain, 'profiling changed the executable IR of the fixture'

    binary = tmp / 'profile'
    ordinary = tmp / 'ordinary'
    run([*driver, 'build', src.name, '-o', binary], cwd=tmp, env=profile)
    run([*driver, 'build', src.name, '-o', ordinary], cwd=tmp, env=env)
    assert run([binary, 'arg']) == run([ordinary, 'arg'])
    assert 'file_names[' not in run(['llvm-dwarfdump', '--debug-line', ordinary])

    check_remarks(driver, src, tmp, profile)
    check_large_diagnostics(driver, src, tmp, profile, clang)

    for elf in (binary, check_split(ir, tmp, clang)):
        run(['llvm-dwarfdump', '--verify', elf])
        lines = run(['llvm-dwarfdump', '--debug-line', elf.name], cwd=elf.parent)
        assert 'sample.profile.tersus' in lines and str(tmp) not in lines
        for line in (2, 8, 17):
            assert re.search(rf'^0x[0-9a-f]+\s+{line}\s+\d+', lines, re.M), (line, lines)
        info = run(['llvm-dwarfdump', '--debug-info', elf])
        assert 'DW_TAG_inlined_subroutine' in info
        assert 'DW_AT_call_line\t(15)' in info  # MIR inlining of step
        assert 'DW_AT_call_line\t(16)' in info  # LLVM inlining of marker

    check_package(compiler, tmp, profile)
    check_nested_without_origin(driver, tmp, profile)
    invalid = tmp / 'unproved.tersus'
    invalid.write_text('affirm 1 = 2;\nreturn 0;\n')
    refused = subprocess.run([*driver, 'build', invalid.name, '-o', tmp / 'unproved'],
                             cwd=tmp, env=profile, capture_output=True, text=True, timeout=180)
    assert refused.returncode == 1 and 'Validation failed' in refused.stderr, refused.stderr
    assert not (tmp / 'unproved').exists()


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='tersus-profile-') as name:
        main(Path(sys.argv[1]).resolve(), Path(name))
    print('profile-build: IR, DWARF and ThinLTO checks passed')
