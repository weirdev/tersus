#!/usr/bin/env python3
"""Exercise the pre-encode cache on ordinary compiler-produced proof MIR."""
import argparse
import fnmatch
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


REPO = Path(__file__).resolve().parents[2]
HEX = r'[0-9a-f]{64}'
OUTER = re.compile(rf'(phys|prog-plain|prog-mono)-v3-(typed|framed)-({HEX})(?:-(no-core|{HEX}))?')
SOURCE = 'xs = [11, 22];\nreturn get(xs, 0);\n'
BATCH_SUMMARY = re.compile(
    r'^\[PROF\] val_batches: (typed|framed) hits=(\d+) misses=(\d+) batches=(\d+) '
    r'received=(\d+) valid=(\d+) workers=(\d+) launched=(\d+) refusal=(-?\d+)$'
)
BATCH_HASHES = re.compile(r'^\[PROF\] val_batch_hashes: (\d+)((?: [0-9a-f]{64})*)$')
INPUT_FRAME = re.compile(r'^\[PROF\] val_frame: (\d+) (\d+) ([01]) ([0-9a-f]{64}) (.+)$')


def refused_named(stderr, name):
    target = re.compile(r'Could not prove: .*? \(in (?:the contracts of )?' + re.escape(name) + r'(?=[,)])')
    return any(target.search(line) for line in stderr.splitlines())


def batch_reports(stderr):
    reports = []
    pending = []
    for line in stderr.splitlines():
        if summary := BATCH_SUMMARY.fullmatch(line):
            label, *numbers = summary.groups()
            report = dict(zip(('hits', 'misses', 'batches', 'received', 'valid', 'workers', 'launched', 'refusal'),
                              map(int, numbers)))
            reports.append(dict(transport=label, groups={}, frames=pending, **report))
            pending = []
        elif encoded := INPUT_FRAME.fullmatch(line):
            ordinal, size, hit = map(int, encoded.groups()[:3])
            pending.append(dict(ordinal=ordinal, size=size, hit=bool(hit), digest=encoded[4], name=encoded[5]))
        elif encoded := BATCH_HASHES.fullmatch(line):
            ordinal = int(encoded[1])
            assert reports and ordinal not in reports[-1]['groups'], stderr
            reports[-1]['groups'][ordinal] = encoded[2].split()
    assert reports, stderr
    return reports


def expect_schedule(report, transport, hits, sizes, *, refusal=False):
    chunks = len(sizes)
    assert report['transport'] == transport, report
    assert report['hits'] == hits and report['misses'] == sum(sizes), report
    workers = 0 if chunks == 0 else (1 if chunks == 1 else 4)
    assert report['workers'] == workers and report['batches'] == report['received'] == chunks, report
    assert report['valid'] == chunks - int(refusal), report
    if refusal:
        assert 0 <= report['refusal'] < chunks, report
    else:
        assert report['refusal'] == -1, report
    assert sorted(report['groups']) == list(range(chunks)), report
    assert [len(report['groups'][i]) for i in range(chunks)] == sizes, report
    if not report['frames']:
        assert not sizes, report
        return []
    assert [f['ordinal'] for f in report['frames']] == list(range(hits + sum(sizes))), report
    assert sum(f['hit'] for f in report['frames']) == hits, report
    misses = [f for f in report['frames'] if not f['hit']]
    if chunks > 1:
        misses.sort(key=lambda f: -f['size'])
    groups = []
    pos = 0
    for i, size in enumerate(sizes):
        group = misses[pos:pos + size]
        assert [f['digest'] for f in group] == report['groups'][i], (i, group, report)
        groups.append(group)
        pos += size
    return groups


def ordinary_program(total, seed, refuse=None):
    lines = []
    for i in range(total - 1):
        if i == refuse:
            lines.append(f'fn f{i}(x: Int) -> Int [{{ }}] [{{ affirm return > 0; }}] {{ return x; }};')
        else:
            n = seed + i
            lines.append(f'fn f{i}(x: Int) -> Int [{{ affirm x >= -1000000; affirm x <= 1000000; }}] [{{ affirm return = x + {n + 3}; }}] '
                         f'{{ a = x + {n}; b = a + 1; return b + 2; }};')
    result = ' +| '.join(f'f{i}(1)' for i in range(total - 1))
    return '\n'.join([*lines, f'return {result};', ''])


def file_sha(path):
    with path.open('rb') as src:
        return hashlib.file_digest(src, 'sha256').hexdigest()


WARM_PREBUILT_PATTERNS = ("runtime-*.o", "entry-*.o", "hosted-*.o", "std-cache-*")


def seed_prebuilt_artifacts(dst: Path) -> None:
    """Symlink only completed non-validator, non-verdict prebuilt artifacts so validate-self and verdict tests stay clean."""
    src_env = os.environ.get("TERSUS_CACHE_DIR")
    if not src_env:
        return
    src = Path(src_env).resolve()
    if not src.is_dir():
        return
    for item in src.iterdir():
        if not any(fnmatch.fnmatch(item.name, pat) for pat in WARM_PREBUILT_PATTERNS):
            continue
        if item.name.startswith("std-cache-"):
            if not (item.is_dir() and (item / "READY").is_file()):
                continue
        elif not item.is_file():
            continue
        target = dst / item.name
        if not target.exists():
            try:
                target.symlink_to(item)
            except OSError:
                pass


def exercise(binary, legacy, root):
    cache = root / 'cache'
    cache.mkdir()
    seed_prebuilt_artifacts(cache)
    src = root / 'input.tersus'
    src.write_text(SOURCE)
    env = dict(os.environ, TERSUS_CACHE_DIR=str(cache), TERSUS_ROOT=str(REPO),
               TERSUS_PROFILE='1', TERSUS_DUMP_PASS_DIR='', TERSUS_INPROC_WORKERS='1',
               TERSUS_VAL_WORKERS='4', TERSUS_TEST_PROOF_CACHE_TRACE='1')
    env.pop('TERSUS_BIN', None)

    def run(exe, *args, expected_rc=0, **overrides):
        proc = subprocess.run([exe, *args], cwd=REPO, env=env | overrides,
                              capture_output=True, text=True, timeout=300)
        assert proc.returncode == expected_rc, (proc.args, proc.returncode, proc.stderr, proc.stdout)
        return proc

    def check(exe, label, transport='typed', *, hit=False, has_core=True, flags=(), **overrides):
        proc = run(exe, *flags, 'check', str(src), **overrides)
        assert proc.stdout.strip() == 'OK', (label, proc.stdout)
        assert ('[PROF] val_encode:' in proc.stderr) != hit, (label, proc.stderr)
        if transport:
            assert f'[PROF] val_e0_{transport}:' in proc.stderr, (label, proc.stderr)
            assert ('[PROF] val_prog_cache_hit:' in proc.stderr) == hit, (label, proc.stderr)
            assert ('[PROF] val_phys_cache_hit:' in proc.stderr) == (has_core and hit), (label, proc.stderr)
            assert ('[PROF] val_phys_encode:' in proc.stderr) == (has_core and not hit), (label, proc.stderr)
        print(f'PASS {label}', flush=True)
        return proc

    def markers():
        return {p for p in cache.glob('verdicts-v2-*/*') if OUTER.fullmatch(p.name)}

    def fields(marker):
        match = OUTER.fullmatch(marker.name)
        assert match, marker
        return match.groups()

    def namespace(image_sha, validator_sha):
        return cache / ('verdicts-v2-' + hashlib.sha256(f'verdict-v2\n{validator_sha}\n{image_sha}'.encode()).hexdigest())

    def frame_stamps():
        return {p: p.stat().st_mtime_ns for p in cache.glob('verdicts-v2-*/*') if re.fullmatch(HEX, p.name)}

    def certify(exe):
        stdout = run(exe, 'validate-self').stdout
        fresh = re.fullmatch(r'VALIDATOR_SELF_CHECK_OK ([0-9a-f]{16})\s*', stdout)
        assert fresh, stdout
        certs = {p.read_text().strip().split(' ', 1)[1] for p in cache.glob('validator-checked-*.cert')}
        matching = {value for value in certs if value.startswith(fresh[1])}
        assert len(matching) == 1, (fresh[1], certs)
        return next(iter(matching))

    def pair(paths, directory, transport):
        assert len(paths) == 2, paths
        physical, logical = sorted(paths, key=lambda p: p.name)
        p_mode, p_transport, p_input, p_selector = fields(physical)
        l_mode, l_transport, _, l_selector = fields(logical)
        assert p_mode == 'phys' and l_mode.startswith('prog-'), paths
        assert p_transport == l_transport == transport, paths
        assert p_selector is None and l_selector == p_input, paths
        assert physical.parent == logical.parent == directory, paths
        return physical, logical

    if legacy:
        run(legacy, 'validate-self')
        check(legacy, 'populated legacy cache encodes', transport=None)
        check(legacy, 'populated legacy cache hits', transport=None, hit=True)
        assert not markers()
        assert any(re.fullmatch(rf'phys-{HEX}', p.name) for p in cache.glob('verdicts-*/*'))

    a_sha = file_sha(binary)
    validator = certify(binary)
    ns_a = namespace(a_sha, validator)
    a_before = markers()
    check(binary, 'fresh typed encode')
    a = markers() - a_before
    a_phys, a_logical = pair(a, ns_a, 'typed')
    check(binary, 'typed warm hit', hit=True)

    # Move genuine markers for this valid input to the old names in the matching namespace.
    legacy_names = []
    for marker in a:
        mode, _, mir, _ = fields(marker)
        old_marker = marker.with_name(f'{mode}-{mir}')
        assert not old_marker.exists(), old_marker
        marker.rename(old_marker)
        legacy_names.append(old_marker)
    fs = frame_stamps()
    check(binary, 'old markers in the matching namespace cannot bypass encoding')
    assert a <= markers() and all(p.is_file() for p in legacy_names)
    assert frame_stamps() == fs, 'exact-frame cache should survive the outer marker change'

    # The two images execute identical code. Only the executable bytes change.
    alternate = root / 'alternate-tersus'
    shutil.copy2(binary, alternate)
    with alternate.open('ab') as alt:
        alt.write(b'proof-cache integration image B\n')
    b_sha = file_sha(alternate)
    assert b_sha != a_sha
    assert certify(alternate) == validator, 'validator bytes changed between A and B'
    before_b = markers()
    check(alternate, 'changed running image re-encodes under the same schema')
    b = pair(markers() - before_b, namespace(b_sha, validator), 'typed')
    assert [fields(x) for x in b] == [fields(a_phys), fields(a_logical)], b
    check(alternate, 'changed image warm hit', hit=True)

    before_mailbox = markers()
    dumps = root / 'passes'
    dumps.mkdir()
    check(binary, 'framed mailbox cannot take a typed hit', transport='mailbox', TERSUS_DUMP_PASS_DIR=str(dumps))
    assert any(dumps.glob('*validation*encode*')), 'framed encoder request not captured'
    mailbox = pair(markers() - before_mailbox, ns_a, 'framed')
    check(binary, 'framed mailbox warm hit', transport='mailbox', hit=True, TERSUS_DUMP_PASS_DIR=str(dumps))
    assert all(marker.is_file() for marker in mailbox)
    check(binary, 'subprocess cannot take genuine mailbox outer hits',
          transport='subprocess', TERSUS_INPROC_WORKERS='0')
    for marker in (*a, *mailbox):
        marker.unlink()
    assert not any(p.parent == ns_a for p in markers())
    before_subprocess = markers()
    check(binary, 'subprocess re-encodes without publishing outer markers',
          transport='subprocess', TERSUS_INPROC_WORKERS='0')
    assert markers() == before_subprocess
    fs = frame_stamps()
    assert fs
    repeated = check(binary, 'subprocess re-encodes and reuses exact frames without launches',
                     transport='subprocess', TERSUS_INPROC_WORKERS='0')
    for report in batch_reports(repeated.stderr):
        assert report['hits'] > 0, report
        expect_schedule(report, 'framed', report['hits'], [])
    assert markers() == before_subprocess and frame_stamps() == fs

    # Change physical MIR in an unused bridge without changing the logical view.
    std = root / 'std'
    shutil.copytree(REPO / 'lib/std', std)
    storage = std / 'core/storage.tersus'
    body = storage.read_text()
    old = '    if end <= l.len {\n        return Slice { addr: Addr::offset(l.addr, start),'
    assert body.count(old) == 1, 'update the core bridge fixture'
    storage.write_text(body.replace(old, old.replace('end <= l.len', 'l.len >= end')))
    check(binary, 'changed physical MIR re-encodes unchanged logical input', flags=('--std-root', str(std)))
    new_phys, new_logical = pair(markers() - before_subprocess, ns_a, 'typed')
    assert fields(new_phys)[2] != fields(a_phys)[2]
    assert fields(new_logical)[:3] == fields(a_logical)[:3] and fields(new_logical)[3] != fields(a_logical)[3]
    check(binary, 'changed physical MIR warm hit', hit=True, flags=('--std-root', str(std)))

    src.write_text('return 0;\n')
    before_plain = markers()
    check(binary, 'plain proof with no core encodes', has_core=False, flags=('--no-prelude',))
    plain = markers() - before_plain
    assert len(plain) == 1 and next(iter(plain)).parent == ns_a, plain
    mode, transport, _, selector = fields(next(iter(plain)))
    assert (mode, transport, selector) == ('prog-plain', 'typed', 'no-core')
    check(binary, 'plain proof with no core warm hit', has_core=False, hit=True, flags=('--no-prelude',))

    for mode, transport, setting, salt in [('typed', 'typed', '', 1000), ('framed', 'mailbox', str(dumps), 2000)]:
        flags = ('--no-prelude',)
        for total, sizes in [(16, [16]), (17, [1] * 17), (18, [1] * 16 + [2])]:
            src.write_text(ordinary_program(total, salt + total * 30))
            before, old_outer = frame_stamps(), markers()
            proc = check(binary, f'{mode} cold {total} encoded frames', transport=transport,
                         has_core=False, flags=flags, TERSUS_DUMP_PASS_DIR=setting)
            report = batch_reports(proc.stderr)[-1]
            groups = expect_schedule(report, mode, 0, sizes)
            after = frame_stamps()
            actual = after.keys() - before.keys()
            expected = {ns_a / f['digest'] for group in groups for f in group}
            assert actual == expected and len(actual) == total, (total, actual, expected)
            outer = markers() - old_outer
            assert len(outer) == 1 and next(iter(outer)).parent == ns_a
            keep = min(actual)
            for key in actual - {keep}:
                key.unlink()
            next(iter(outer)).unlink()
            proc = check(binary, f'{mode} partial {total - 1} misses and one exact hit', transport=transport,
                         has_core=False, flags=flags, TERSUS_DUMP_PASS_DIR=setting)
            misses = total - 1
            expect_schedule(batch_reports(proc.stderr)[-1], mode, 1,
                            [misses] if misses <= 16 else [1] * 17)
            after_partial = frame_stamps()
            assert after_partial.keys() == after.keys() and after_partial[keep] == after[keep]

        src.write_text(ordinary_program(20, salt + 900, refuse=17))
        base_frames, old_outer = frame_stamps(), markers()
        settings = dict(TERSUS_DUMP_PASS_DIR=setting)

        def refuse(hits, expected_sizes, known):
            proc = run(binary, *flags, 'check', str(src), expected_rc=1, **settings)
            assert refused_named(proc.stderr, 'f17'), proc.stderr
            assert f'[PROF] val_e0_{transport}:' in proc.stderr, proc.stderr
            report = batch_reports(proc.stderr)[-1]
            groups = expect_schedule(report, mode, hits, expected_sizes, refusal=True)
            failed_groups = [i for i, group in enumerate(groups) if any(f['name'] == 'f17' for f in group)]
            assert failed_groups == [report['refusal']], report
            refused_batch = failed_groups[0]
            assert len(groups[refused_batch]) > 1, report
            successful = {ns_a / f['digest'] for i, group in enumerate(groups)
                          if i != refused_batch for f in group}
            failed = {ns_a / f['digest'] for f in groups[refused_batch]}
            frames = frame_stamps()
            assert frames.keys() - base_frames.keys() == successful | known, (report, successful, frames)
            assert not any(p.exists() for p in failed) and markers() == old_outer, report
            return successful

        successful = refuse(0, [1] * 16 + [4], set())
        print(f'PASS {mode} pooled f17 refusal publishes only exact successful sibling batches', flush=True)
        keep = min(successful)
        stamp = keep.stat().st_mtime_ns
        for key in successful - {keep}:
            key.unlink()
        refuse(1, [1] * 16 + [3], {keep})
        assert keep.stat().st_mtime_ns == stamp
        print(f'PASS {mode} partially warm multi-frame f17 refusal preserves only exact successful siblings', flush=True)

    serial_source = ordinary_program(16, 3900, refuse=7)
    src.write_text(serial_source)
    before, old_outer = frame_stamps(), markers()
    proc = run(binary, '--no-prelude', 'check', str(src), expected_rc=1, TERSUS_DUMP_PASS_DIR=str(dumps))
    assert refused_named(proc.stderr, 'f7'), proc.stderr
    cold_report = batch_reports(proc.stderr)[-1]
    [serial] = expect_schedule(cold_report, 'framed', 0, [16], refusal=True)
    assert frame_stamps() == before and markers() == old_outer
    [f7_ord] = [f['ordinal'] for f in serial if f['name'] == 'f7']

    src.write_text(serial_source.replace('affirm return > 0;', 'affirm return = x;'))
    check(binary, 'framed serial control warms unchanged earlier siblings', transport='mailbox',
          has_core=False, flags=('--no-prelude',), TERSUS_DUMP_PASS_DIR=str(dumps))
    new_success = frame_stamps().keys() - before.keys()
    known = next(ns_a / f['digest'] for f in serial
                 if f['ordinal'] < f7_ord and ns_a / f['digest'] in new_success)
    stamp = known.stat().st_mtime_ns
    for key in new_success - {known}:
        key.unlink()
    for mark in markers() - old_outer:
        mark.unlink()

    src.write_text(serial_source)
    proc = run(binary, '--no-prelude', 'check', str(src), expected_rc=1, TERSUS_DUMP_PASS_DIR=str(dumps))
    assert refused_named(proc.stderr, 'f7'), proc.stderr
    partial = batch_reports(proc.stderr)[-1]
    [remaining] = expect_schedule(partial, 'framed', 1, [15], refusal=True)
    assert remaining[f7_ord - 1]['name'] == 'f7', remaining
    assert frame_stamps().keys() - before.keys() == {known}
    assert known.stat().st_mtime_ns == stamp and markers() == old_outer
    print('PASS framed serial refusal resolves its borrowed name after an earlier exact hit', flush=True)

    src.write_text(ordinary_program(2, 4800))
    regular = check(binary, 'regular profile omits all exact cache keys',
                    has_core=False, flags=('--no-prelude',), TERSUS_TEST_PROOF_CACHE_TRACE='0')
    assert '[PROF] val_batches:' in regular.stderr
    assert '[PROF] val_batch_hashes:' not in regular.stderr and '[PROF] val_frame:' not in regular.stderr

    exercise_batch_envelopes(binary, cache, validator, root, src, env, check, run)


def encoder_payloads(binary, request, env):
    """Replay one dumped validation-encode request through a subprocess E0 worker."""
    proc = subprocess.Popen([str(binary), '__tersus_em', 'worker'], cwd=REPO, env=env,
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert proc.stdout.readline() == b'tersus-worker 1\n'
    out, err = proc.communicate(b'mir-records %d\n' % request.count(b'\n') + request, timeout=300)
    assert proc.returncode == 0, err
    reply, marker, code = out.rpartition(b'\x1e')
    assert marker and code == b'0\n', out[-200:]
    header, _, rest = reply.partition(b'\n')
    count = int(header.split(b' ')[1])
    assert header == b'OK %d' % count, header
    frames = []
    for _ in range(count):
        line, _, rest = rest.partition(b'\n')
        entry = re.fullmatch(rb'ENTRY "([^"]*)" (\d+)', line)
        assert entry, line
        size = int(entry[2])
        frames.append((entry[1].decode(), rest[:size]))
        assert rest[size:size + 1] == b'\n', rest[size:size + 20]
        rest = rest[size + 1:]
    assert rest == b'', rest[:100]
    return frames


def legacy_batch(payloads):
    return b'%d\n' % len(payloads) + b''.join(payloads)


def framed_batch(payloads, lengths=None):
    lengths = lengths or [len(p) for p in payloads]
    return b'-2 1 %d\n' % len(payloads) + b''.join(b'%d\n' % n + p for n, p in zip(lengths, payloads))


def exercise_batch_envelopes(binary, cache, validator, root, src, env, check, run):
    """Drive the certified validator with real encoder payloads in both batch envelopes."""
    # Each image certifies its own copy of the same validator; any certified copy will do.
    certified = sorted(p.with_suffix('') for p in cache.glob('validator-checked-*.cert')
                       if p.read_text().split()[1] == validator and p.with_suffix('').is_file())
    assert certified, validator
    validator_exe = certified[0]

    def verdict(batch):
        proc = subprocess.run([str(validator_exe)], input=batch, capture_output=True, timeout=300)
        assert proc.returncode == 0, proc.stderr
        return proc.stdout.decode().splitlines()[0]

    # f3 cannot prove its contract, f5 holds a branch that can never run.
    program = ordinary_program(6, 5100, refuse=3).replace(
        'return f0(1)', 'return dead(0) +| f0(1)').replace(
        '\nreturn ', '\nfn dead(x: Int) -> Int [{ affirm x >= 0; affirm x <= 9; }] [{ affirm return = x; }] '
        '{ if x < 0 { return x + 1; }; return x; };\nreturn ', 1)
    src.write_text(program)
    dumps = root / 'envelope-dumps'
    dumps.mkdir()
    run(binary, '--no-prelude', 'check', str(src), expected_rc=1, TERSUS_DUMP_PASS_DIR=str(dumps))
    [request] = sorted(dumps.glob('*_em_validation*encode*.req'))
    frames = encoder_payloads(binary, request.read_bytes(), env)
    names = [name for name, _ in frames]
    payloads = [payload for _, payload in frames]
    assert 'f3' in names and 'dead' in names, names
    # Encoder payloads end in whitespace, so the packer frames them byte for byte.
    assert all(p and p[-1] <= 32 for p in payloads), [p[-5:] for p in payloads]
    bad = names.index('f3')
    good = [p for n, p in frames if n != 'f3']

    want_refusal = verdict(legacy_batch(payloads))
    code, _, _, _, index = want_refusal.split()
    assert code == '1' and int(index) == bad, (want_refusal, names)
    assert verdict(framed_batch(payloads)) == want_refusal, 'framed and legacy envelopes disagree'
    print('PASS legacy and framed envelopes give one verdict on encoder payloads', flush=True)

    # Reordered siblings: the refusal follows f3 to its new position.
    reordered = payloads[::-1]
    for batch in (legacy_batch(reordered), framed_batch(reordered)):
        got = verdict(batch).split()
        assert got[0] == '1' and int(got[4]) == len(payloads) - 1 - bad, (got, names)
    # Replay: every proved frame twice, in both envelopes, still proves.
    assert verdict(legacy_batch(good + good)) == '0 0 -1 -1 -1'
    assert verdict(framed_batch(good + good)) == '0 0 -1 -1 -1'
    print('PASS reordered and replayed sibling frames keep their own verdicts', flush=True)

    # Shifted frame boundaries and a truncated last frame are malformed, never a verdict
    # about the neighbouring function.
    pair = good[:2]
    lengths = [len(p) for p in pair]
    for shifted in ([lengths[0] + 1, lengths[1] - 1], [lengths[0] - 1, lengths[1] + 1], [lengths[0], lengths[1] + 1]):
        got = verdict(framed_batch(pair, shifted))
        assert got.startswith('2 0 -1 -1 '), (shifted, got)
    assert verdict(framed_batch(pair)) == '0 0 -1 -1 -1'
    print('PASS shifted frame boundaries are malformed', flush=True)

    # Closed initial context: a wire that adds an equality to its first state is refused,
    # in either envelope and at its own index.
    entry, nl, rest = good[0].partition(b'\n')
    assert nl and rest.startswith(b'0 '), rest[:20]
    forged = entry + nl + b'1 0 1 ' + rest[2:]
    for batch in (legacy_batch([good[1], forged]), framed_batch([good[1], forged])):
        assert verdict(batch) == '2 0 -1 -1 1', verdict(batch)
    print('PASS an initial context with a relation is refused in both envelopes', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--legacy', type=Path, help='optional frozen pre-overlay MT-173 binary')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='tersus-proof-cache-') as directory:
        exercise(args.binary.resolve(), args.legacy.resolve() if args.legacy else None, Path(directory))
    print('PROOF_PROGRAM_CACHE_OK')


if __name__ == '__main__':
    main()
