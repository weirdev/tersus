#!/usr/bin/env python3
"""Standalone verified replay and native execution of the optional MIR loop pass."""
import hashlib
import os
import re
import sys
import tempfile
from pathlib import Path

from list_noalias import DECL, tags
from opt_replay import FLAGS, META, REPO, command, succeed


def body(ir, name):
    return re.search(r'^define [^\n]*@"fn\.' + name + r'"\([^\n]*\n(.*?)^}', ir, re.M | re.S)[1]


def exercise(compiler, root):
    clang = os.environ.get('TERSUS_CLANG', 'clang')
    env = os.environ.copy()
    env.pop('TERSUS_DUMP_PASS_DIR', None)
    runtime = Path(env.get('TERSUS_RUNTIME_SEED_FILE', REPO / 'bootstrap/runtime.ll')).resolve()
    assert hashlib.sha256(runtime.read_bytes()).hexdigest() == (REPO / 'bootstrap/runtime.sha256').read_text().split()[0]
    fixture = Path(__file__).with_suffix('.tersus').read_text()
    # Repeated effects must survive unoptimized. This is too big to duplicate.
    large = ('@noinline\nfn large(n: Int, limit: Int) -> Int [{ affirm n >= 0; }] [{}] ~ {\n'
             '    for i in 0..n {\n        if i >= limit { return i; };\n' + '        writeByte(88u8);\n' * 65 +
             '    };\n    return n;\n};\n')
    src = root / 'input.tersus'
    src.write_text(fixture.replace('fn main()', large + 'fn main()').replace(
        '    if mode.eqStr("fail")',
        '    if mode.eqStr("large") { return large(3, 1); };\n'
        '    if large(1, 0) != 0 { return 7; };\n    if mode.eqStr("fail")'))
    # Warm the validator before capture; its own cold build also emits MIR.
    normal = succeed([compiler, 'llvm', src], env=env)
    assert normal == succeed([compiler, 'llvm', src], env=env | {'TERSUS_DUMP_PASS_DIR': str(root)})
    request, = root.glob('*_em_mono-ownership-emit.req')
    header, nl, data = request.read_bytes().partition(b'\n')
    parts = header.split(b' ', 3)
    assert parts[:3] == [b'pass', b'mono-ownership-emit', b'verify-pruned'], header

    def replay(mode, invalid=None):
        req = root / 'replay.req'
        req.write_bytes(b' '.join([*parts[:3], mode.encode(), parts[3]]) + nl + data)
        proc = command([compiler, 'replay-pass', 'em', req, '-o', '-'], env=env)
        if invalid:
            assert proc.returncode and not proc.stdout and f'unknown emit option: {invalid}'.encode() in proc.stderr, proc.stderr
            return
        assert not proc.returncode and proc.stdout.startswith(META), proc.stderr
        options = mode.split()
        if 'loop-precheck' in options and 'profile-source' not in options:
            report, = (line for line in proc.stderr.splitlines() if line.startswith(b'loop-precheck:'))
            counts = {k: int(v) for k, v in re.findall(r'([a-z-]+)=(\d+)', report.decode())}
            # Lower bounds: the linked standard library can add other candidates.
            # fork joins; escape, drift and resize have nonprivate state or writes;
            # large exceeds the copy cap; interior/nonlinear have no eligible guard.
            for key, minimum in [('copies', 6), ('guards', 6), ('shape', 1), ('effects', 3),
                                 ('cost', 1), ('no-guard', 2)]:
                assert counts[key] >= minimum, (key, counts)
            print(report.decode(), flush=True)
        else:
            assert b'loop-precheck:' not in proc.stderr
        return proc.stdout[len(META):].decode()

    plain = replay('replay-no-opt')
    default = replay('replay-check-opt')
    assert default.encode() == normal
    for flag, other in [('loop-precheck', 'list-noalias'), ('list-noalias', 'loop-precheck')]:
        replay(f'replay-no-opt {flag}', invalid=flag)
        replay(f'replay-check-opt {flag} {flag}', invalid=flag)
        replay(f'replay-check-opt {flag} {other} {flag}', invalid=flag)
    profile = 'profile-source loop_precheck.tersus'
    debug = replay(f'replay-check-opt {profile}')
    assert debug == replay(f'replay-check-opt loop-precheck {profile}')
    assert debug == replay(f'replay-check-opt list-noalias loop-precheck {profile}')
    assert debug == replay(f'replay-check-opt loop-precheck list-noalias {profile}')
    assert '!DICompileUnit' in debug and '!alias.scope' not in debug and DECL not in debug
    assert '@llvm.ssub.sat.i64' not in body(debug, 'copyPrefix')
    fast = replay('replay-check-opt loop-precheck')
    alias = replay('replay-check-opt list-noalias')
    both = replay('replay-check-opt list-noalias loop-precheck')
    reverse = replay('replay-check-opt loop-precheck list-noalias')
    assert both == reverse
    # Only the leaf can carry alias scopes. The caller's fast copy must skip both bounds checks.
    for ir in (plain, default, fast, alias, both, reverse):
        caller = body(ir, 'copyPrefix')
        assert DECL not in caller and '!alias.scope' not in caller and '!noalias' not in caller
    for ir in (plain, default, fast):
        leaf = body(ir, 'copyOne')
        assert DECL not in leaf and '!alias.scope' not in leaf and '!noalias' not in leaf
    for ir in (alias, both, reverse):
        tags(ir, 'copyOne', [('load i64', 0), ('store i64', 1)])
    for ir in (plain, default, alias):
        caller = body(ir, 'copyPrefix')
        assert caller.count('call i64 @"fn.copyOne"') == 1 and '@llvm.ssub.sat.i64' not in caller
    for ir in (fast, both, reverse):
        caller = body(ir, 'copyPrefix')
        assert caller.count('call i64 @"fn.copyOne"') == 2 and '@llvm.ssub.sat.i64' in caller
        _, copied = re.findall(r'^    %lb\.(\d+) = ', caller, re.M)
        assert caller.split(f'bb{copied}:\n')[1].count('br i1 ') == 2
    for name in ('scan', 'accept', 'early', 'lastValue', 'stop'):
        before, after = body(default, name), body(fast, name)
        assert before.count(' = icmp ne i64 ') >= 1 and after.count(' = icmp ne i64 ') > before.count(' = icmp ne i64 '), name
        assert '@llvm.ssub.sat.i64' not in before and '@llvm.ssub.sat.i64' in after, name
        assert '@llvm.ssub.sat.i64' not in body(plain, name), name
        assert after.count('call i64 @tersus_writeByte') == 2 * before.count('call i64 @tersus_writeByte') > 0, name
    fill = body(fast, 'fill')
    assert fill.count('call i64 @"fn.mark"') == 2 and fill.count(' = icmp ne i64 ') == 2
    assert '@llvm.ssub.sat.i64' in fill and '@llvm.ssub.sat.i64' not in body(default, 'fill')
    for name in ('escape', 'drift', 'resize', 'interior', 'nonlinear', 'fork', 'large'):
        assert body(fast, name) == body(default, name), name
    assert body(default, 'large').count('@tersus_writeByte') == 65
    scan = body(fast, 'scan')
    assert '@llvm.smul.with.overflow.i64' in scan
    assert '@llvm.sadd.sat.i64' in body(fast, 'early')
    # Both polarities: scan continues on false; accept continues on true.
    # Only the entry and latch may branch in either counted copy.
    for name in ('scan', 'accept'):
        text = body(fast, name)
        headers = re.findall(r'^    %lb\.(\d+) = ', text, re.M)
        assert len(headers) == 2, headers
        assert text.split(f'bb{headers[-1]}:\n')[1].count('br i1 ') == 2, name
        assert body(default, name).count('br i1 ') == 3, name
    assert 'call i64 @"fn.shrink"' in body(fast, 'drift')
    print('verified replay: opt-in only, guards removed, both headers counted, skips unchanged', flush=True)

    flag = root / 'checked.ll'
    flag.write_text('@tersus_entry_checked_flag = dso_local global i64 1\n')
    splitter = root / 'split'
    succeed([compiler, '--package-root', f'compiler={REPO / "compiler"}', 'build',
             REPO / 'tests/integration/replay_split.tersus', '-o', splitter], env=env, timeout=600)
    support = {False: [], True: []}
    for thin, objects in support.items():
        for ll in (runtime, REPO / 'bootstrap/entry_fast.ll', flag):
            obj = root / (ll.stem + ('.thin.o' if thin else '.o'))
            succeed([clang, '-O2', *(['-flto=thin'] if thin else []), *FLAGS, '-c', ll, '-o', obj])
            if thin:
                assert obj.read_bytes().startswith(b'BC\xc0\xde')
            objects.append(obj)

    def observe(ir, level, thin):
        source = root / 'test.ll'
        source.write_text(ir)
        units = [source]
        if thin:
            units = [root / f'unit{i}.ll' for i in range(2)]
            succeed([splitter, source, *units])
            for i, path in enumerate(units):
                chunk = path.read_bytes()
                assert chunk.startswith(f'source_filename = "tersus_chunk_{i}.ll"'.encode()) and b'\ndefine ' in chunk
        objs = []
        for ll in units:
            obj = ll.with_suffix('.o')
            succeed([clang, level, *(['-flto=thin'] if thin else []), *FLAGS, '-c', ll, '-o', obj])
            if thin:
                assert obj.read_bytes().startswith(b'BC\xc0\xde')
            objs.append(obj)
        exe = root / 'test'
        lto = ['-flto=thin', '-fuse-ld=lld', '-Wl,--thinlto-jobs=2,-u,tersus_entry_thunk'] if thin else []
        succeed([clang, level, *lto, '-nostdlib', '-static', '-o', exe, *objs, *support[thin]])
        results = []
        for args in ([], ['fail'], ['large']):
            proc = command([exe, *args], timeout=10)
            results.append((proc.returncode, proc.stdout, proc.stderr))
        return results

    # Output alone can't distinguish a safe fallback from speculative overflow
    # hidden by cancellation. In a separate diagnostic run, mark the first
    # precheck block and the single failure edge (P/S). Zero trips print neither.
    marked = both
    for name in ('scan', 'accept', 'early', 'lastValue', 'stop', 'fill', 'copyPrefix'):
        original = body(default, name)
        slow = max(map(int, re.findall(r'^bb(\d+):', original, re.M))) + 1
        text = body(both, name)
        probe = text
        markers = [(slow, 'S'), (slow + 2, 'P')]
        if name in ('fill', 'copyPrefix'):
            # The new counted header executes once, not on the latch edge.
            old, new = re.findall(r'^    %lb\.(\d+) = ', text, re.M)
            assert int(old) < slow < int(new)
            markers.append((int(new), 'V'))
        for block, char in markers:
            label = f'bb{block}:\n'
            assert label in probe
            probe = probe.replace(label, label + f'    call i64 @tersus_writeByte(i64 {ord(char)})\n')
        marked = marked.replace(text, probe)
    success, failure, oversized = observe(marked, '-O2', False)
    assert oversized == (0, b'X' * 65 + b'1\n', b''), oversized
    trace = (b'PABPSABABAPABABABPABABAB'
             b'PSA'          # Only the first endpoint fails.
             b'PHHPSH'       # True continues, opposite to scan.
             b'PSCPSDPD'     # Cancellation, negative overflow, safe break.
             b'PVPS'         # Fill first enters the copy, then falls back.
             b'PVPS'         # copyPrefix does the same with the tagged leaf.
             b'GFG0\n')
    assert success == (0, trace, b''), success
    print('combined trace:', success[1].decode().strip(), flush=True)
    assert failure[1] == b'PSEEE', failure

    for level, thin in [('-O0', False), ('-O2', False), ('-O2', True)]:
        ref = observe(plain, level, thin)
        assert ref[0] == (0, b'AB' + b'ABABA' + b'AB' * 6 + b'AHHHCDDGFG0\n', b''), ref
        assert ref[1][0] != 0 and ref[1][1] == b'EEE', ref
        assert ref[2] == (0, b'X' * 65 + b'1\n', b''), ref
        for name, variant in [('default', default), ('precheck', fast), ('alias', alias), ('both', both), ('reverse', reverse)]:
            got = observe(variant, level, thin)
            assert got == ref, (name, level, thin, got, ref)
        print(f'{level} split ThinLTO={thin}: no-opt, default, each option and both orders agree on output, exit and failure', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('loop_precheck requires Python assertions enabled')
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
