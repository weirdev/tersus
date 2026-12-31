#!/usr/bin/env python3
"""Exercise the pre-encode cache on ordinary compiler-produced proof MIR."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fnmatch
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import traceback


REPO = Path(__file__).resolve().parents[2]
HEX = r'[0-9a-f]{64}'
OUTER = re.compile(rf'(phys|prog-plain|prog-mono)-v5-(typed|framed)-({HEX})(?:-(no-core|{HEX}))?')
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

    a_fields = [fields(a_phys), fields(a_logical)]

    # Snapshot A's verdict namespace into leg-alt and leg-phys before leg_main_tail mutates ns_a,
    # so both legs prove isolation against A's existing phys and prog-mono verdicts.
    alt_root = root / 'leg-alt'
    alt_root.mkdir()
    alt_cache = alt_root / 'cache'
    alt_cache.mkdir()
    shutil.copytree(ns_a, alt_cache / ns_a.name)

    phys_root = root / 'leg-phys'
    phys_root.mkdir()
    phys_cache = phys_root / 'cache'
    phys_cache.mkdir()
    shutil.copytree(ns_a, phys_cache / ns_a.name)

    def _make_sub_helpers(sub_root, sub_val_workers):
        sub_cache = sub_root / 'cache'
        sub_cache.mkdir(exist_ok=True)
        seed_prebuilt_artifacts(sub_cache)
        sub_src = sub_root / 'input.tersus'
        sub_src.write_text(SOURCE)
        sub_env = dict(env, TERSUS_CACHE_DIR=str(sub_cache), TERSUS_VAL_WORKERS=str(sub_val_workers))

        def s_run(exe, *args, expected_rc=0, **overrides):
            proc = subprocess.run([exe, *args], cwd=REPO, env=sub_env | overrides,
                                  capture_output=True, text=True, timeout=300)
            assert proc.returncode == expected_rc, (proc.args, proc.returncode, proc.stderr, proc.stdout)
            return proc

        def s_check(exe, label, transport='typed', *, hit=False, has_core=True, flags=(), **overrides):
            proc = s_run(exe, *flags, 'check', str(sub_src), **overrides)
            assert proc.stdout.strip() == 'OK', (label, proc.stdout)
            assert ('[PROF] val_encode:' in proc.stderr) != hit, (label, proc.stderr)
            if transport:
                assert f'[PROF] val_e0_{transport}:' in proc.stderr, (label, proc.stderr)
                assert ('[PROF] val_prog_cache_hit:' in proc.stderr) == hit, (label, proc.stderr)
                assert ('[PROF] val_phys_cache_hit:' in proc.stderr) == (has_core and hit), (label, proc.stderr)
                assert ('[PROF] val_phys_encode:' in proc.stderr) == (has_core and not hit), (label, proc.stderr)
            print(f'PASS {label}', flush=True)
            return proc

        def s_markers():
            return {p for p in sub_cache.glob('verdicts-v2-*/*') if OUTER.fullmatch(p.name)}

        def s_namespace(image_sha, validator_sha):
            return sub_cache / ('verdicts-v2-' + hashlib.sha256(f'verdict-v2\n{validator_sha}\n{image_sha}'.encode()).hexdigest())

        def s_certify(exe):
            stdout = s_run(exe, 'validate-self').stdout
            fresh = re.fullmatch(r'VALIDATOR_SELF_CHECK_OK ([0-9a-f]{16})\s*', stdout)
            assert fresh, stdout
            certs = {p.read_text().strip().split(' ', 1)[1] for p in sub_cache.glob('validator-checked-*.cert')}
            matching = {value for value in certs if value.startswith(fresh[1])}
            assert len(matching) == 1, (fresh[1], certs)
            return next(iter(matching))

        return sub_cache, s_check, s_markers, s_namespace, s_certify

    def leg_alt_image():
        # The two images execute identical code. Only the executable bytes change.
        _, s_check, s_markers, s_namespace, s_certify = _make_sub_helpers(alt_root, 2)
        alternate = alt_root / 'alternate-tersus'
        shutil.copy2(binary, alternate)
        with alternate.open('ab') as alt:
            alt.write(b'proof-cache integration image B\n')
        b_sha = file_sha(alternate)
        assert b_sha != a_sha
        assert s_certify(alternate) == validator, 'validator bytes changed between A and B'
        before_b = s_markers()
        s_check(alternate, 'changed running image re-encodes under the same schema')
        b = pair(s_markers() - before_b, s_namespace(b_sha, validator), 'typed')
        assert [fields(x) for x in b] == a_fields, b
        s_check(alternate, 'changed image warm hit', hit=True)

    def leg_changed_phys_mir():
        # Change physical MIR in an unused bridge without changing the logical view.
        sub_cache, s_check, s_markers, s_namespace, _ = _make_sub_helpers(phys_root, 2)
        std = phys_root / 'std'
        shutil.copytree(REPO / 'lib/std', std)
        storage = std / 'core/storage.tersus'
        body = storage.read_text()
        old = '    if end <= l.len {\n        return Slice { addr: Addr::offset(l.addr, start),'
        assert body.count(old) == 1, 'update the core bridge fixture'
        storage.write_text(body.replace(old, old.replace('end <= l.len', 'l.len >= end')))
        before_phys = s_markers()
        s_check(binary, 'changed physical MIR re-encodes unchanged logical input', flags=('--std-root', str(std)))
        new_phys, new_logical = pair(s_markers() - before_phys, s_namespace(a_sha, validator), 'typed')
        assert fields(new_phys)[2] != a_fields[0][2]
        assert fields(new_logical)[:3] == a_fields[1][:3] and fields(new_logical)[3] != a_fields[1][3]
        s_check(binary, 'changed physical MIR warm hit', hit=True, flags=('--std-root', str(std)))

    dumps = root / 'passes'
    dumps.mkdir()

    def leg_main_tail():
        before_mailbox = markers()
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
        fs_sub = frame_stamps()
        assert fs_sub
        repeated = check(binary, 'subprocess re-encodes and reuses exact frames without launches',
                         transport='subprocess', TERSUS_INPROC_WORKERS='0')
        for report in batch_reports(repeated.stderr):
            assert report['hits'] > 0, report
            expect_schedule(report, 'framed', report['hits'], [])
        assert markers() == before_subprocess and frame_stamps() == fs_sub

        # A library function with bounds is proved as written, although only copies of it are linked for the program.
        std = root / 'std-bounded'
        shutil.copytree(REPO / 'lib/std', std)
        std_map = std / 'map/map.tersus'
        text = std_map.read_text()
        head = '    fn replace(self: Self, value: V) -> V {\n'
        assert text.count(head) == 1, 'update the library fixture'
        std_map.write_text(text.replace(head, head + '        affirm 0 = 1;\n'))
        src.write_text('import std::map { HashMap, MapEntry };\nlet m: HashMap<Int, Int> = HashMap::new();\n'
                       'd = m.insert(1, 2);\nreturn match m.entry(1) {\n    MapEntry::Occupied { entry: e } => e.replace(3),\n'
                       '    MapEntry::Vacant { entry: e } => 0,\n};\n')
        proc = run(binary, '--std-root', str(std), 'check', str(src), expected_rc=1)
        assert 'Could not prove: 0 = 1' in proc.stderr and refused_named(proc.stderr, '<std$map$map$OccupiedEntry>::replace'), proc.stderr
        print('PASS a false claim in a library function with bounds is refused', flush=True)

        src.write_text('return 0;\n')
        before_plain = markers()
        check(binary, 'plain proof with no core encodes', has_core=False, flags=('--no-prelude',))
        plain = markers() - before_plain
        assert len(plain) == 1 and next(iter(plain)).parent == ns_a, plain
        mode, transport, _, selector = fields(next(iter(plain)))
        assert (mode, transport, selector) == ('prog-plain', 'typed', 'no-core')
        check(binary, 'plain proof with no core warm hit', has_core=False, hit=True, flags=('--no-prelude',))

        # A verdict covers only the functions it names, and native code is refused for any other it would run.
        src.write_text('fn once(x: Int) -> Int { return x +| 1; };\nreturn once(4);\n')
        before_run = markers()
        assert run(binary, 'run', str(src)).stdout == '5\n'
        named = [m for m in markers() - before_run if fields(m)[0].startswith('prog-')]
        assert len(named) == 1, named
        verdict = named[0].read_text()
        rows = verdict.splitlines()
        assert rows[0] == f'proved {len(rows) - 2}' and rows[-1] == 'end' and {'once', 'main'} <= set(rows), verdict
        for lost in ('once', 'main'):
            fewer = [r for r in rows[1:-1] if r != lost]
            named[0].write_text('\n'.join([f'proved {len(fewer)}', *fewer, 'end', '']))
            proc = run(binary, 'run', str(src), expected_rc=1)
            assert '[PROF] val_prog_cache_hit:' in proc.stderr and proc.stdout == '', proc.stderr
            assert f'native code would run a function that was not proved: {lost}\n' in proc.stderr, proc.stderr
            print(f'PASS native code is refused when no verdict covers {lost}', flush=True)
        for stale in ('1', 'proved 1\nonce\n', '\n'.join(['proved 1', *rows[1:]]), verdict[:-1]):
            named[0].write_text(stale)
            proc = run(binary, 'run', str(src))
            assert proc.stdout == '5\n' and '[PROF] val_prog_cache_hit:' not in proc.stderr, (stale, proc.stderr)
            assert named[0].read_text() == verdict, stale
        print('PASS a verdict that does not list what it proved is not reused', flush=True)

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

    errors = []
    with ThreadPoolExecutor(max_workers=2) as pool:
        futs = [
            ('leg_alt_image', pool.submit(leg_alt_image)),
            ('leg_changed_phys_mir', pool.submit(leg_changed_phys_mir)),
            ('leg_main_tail', pool.submit(leg_main_tail)),
        ]
        for name, fut in futs:
            try:
                fut.result()
            except Exception as exc:
                errors.append(f'{name}:\n{"".join(traceback.format_exception(exc))}')
    if errors:
        raise AssertionError('\n\n'.join(errors))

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
