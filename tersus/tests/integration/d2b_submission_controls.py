#!/usr/bin/env python3
"""Independent D2b submission, selection, packing, and threshold controls.

Derives expected frame identities and Check obligations from input MIR / source
declarations (never from selector output), reconciles actual encoded/submitted
bytes before names disappear, exercises direct/framed E0, ordinary + physical
requests, serial/parallel dispatch, fresh + mixed-hit caches, and verifies
below/at/above both the 16-frame validator and 40-function encoder thresholds.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


REPO = Path(__file__).resolve().parents[2]
BATCH_SUMMARY = re.compile(
    r'^\[PROF\] val_batches: (typed|framed) hits=(\d+) misses=(\d+) batches=(\d+) '
    r'received=(\d+) valid=(\d+) workers=(\d+) launched=(\d+) refusal=(-?\d+)$'
)
BATCH_HASHES = re.compile(r'^\[PROF\] val_batch_hashes: (\d+)((?: [0-9a-f]{64})*)$')
INPUT_FRAME = re.compile(r'^\[PROF\] val_frame: (\d+) (\d+) ([01]) ([0-9a-f]{64}) (.+)$')

# Rich obligation program combining:
#  - a used bodied proof rule (`rule plusTwo`)
#  - a covered generic copy (`idCov<Int>`)
#  - a narrowed variant copy boundary (`forwardNarrow<E::A>`)
#  - physical bridges (`listAsSlice`, `listSubSlice`)
#  - an exercised function-value conversion witness (`fn(Int) -> Int` with contract)
RICH_OBLIGATION_SOURCE = """\
import std::core::storage { listAsSlice, listSubSlice };

proof plusTwo(x) [{ affirm x >= 0; }] [{ affirm x + 2 > 0; }] {
    affirm x + 1 > 0;
    affirm x + 2 > 0;
};

enum E { A { n: Int }, B { m: Int } };

fn idCov<T>(x: T) -> T { return x; };

fn takeNarrowA(e: E::A) -> Int [{ }] [{ affirm return = e.n; }] { return e.n; };

fn forwardNarrow<T: NoRef>(x: T) -> T { return x; };

fn bumpPos(x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return > 0; }] {
    rewrite plusTwo x;
    return x + 2;
};

fn applyChecked(f: fn(a: Int) -> Int [{ affirm a >= 0; affirm a <= 1000000; }] [{ affirm return > 0; }], x: Int) -> Int [{ affirm x >= 0; affirm x <= 1000000; }] [{ affirm return > 0; }] {
    return f(x);
};

xs = [1, 2, 3];
s1 = listAsSlice(&xs);
s2 = listSubSlice(&xs, 0, s1.len);
let boxed: Option<E::A> = Option::Some { value: E::A { n: 5 } as E::A };
let nv: E::A = boxed.unwrap();
let nv2: E::A = forwardNarrow(nv);
a = if nv2 is E::A { takeNarrowA(nv2) +| forwardNarrow(2) } else { 0 };
b = idCov(7);
c = applyChecked(bumpPos, 3);
return s2.len +| a +| b +| c;
"""


def parse_encoded_frames(raw_bytes):
    """Parse OK <n>\\n (ENTRY "<name>" <len>\\n <payload>\\n)* exact frames."""
    nl = raw_bytes.index(b'\n')
    hdr = raw_bytes[:nl].decode('utf-8')
    assert hdr.startswith('OK '), f'expected OK header, got {hdr!r}'
    count = int(hdr[3:])
    pos = nl + 1
    frames = []
    for _ in range(count):
        en_nl = raw_bytes.index(b'\n', pos)
        ehdr = raw_bytes[pos:en_nl].decode('utf-8')
        assert ehdr.startswith('ENTRY "'), f'malformed ENTRY line: {ehdr!r}'
        q = ehdr.rindex('"')
        name = ehdr[7:q]
        blen = int(ehdr[q + 2:])
        pay_start = en_nl + 1
        pay_end = pay_start + blen
        assert raw_bytes[pay_end:pay_end + 1] == b'\n', f'missing trailing newline for {name}'
        payload = raw_bytes[pay_start:pay_end]
        frames.append((name, payload))
        pos = pay_end + 1
    assert pos == len(raw_bytes), f'trailing bytes after final ENTRY: {len(raw_bytes) - pos}'
    return frames


def parse_mir_declarations(mir_text):
    """Independently extract function/rule/entry names & @model attrs from MIR."""
    fns = {}
    rules = set()
    has_main = False
    cur_fn = None
    lines = mir_text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith('function "'):
            q = line.index('"', 10)
            cur_fn = line[10:q]
            fns[cur_fn] = {'model': None, 'covered': False}
        elif line.startswith('main "'):
            has_main = True
            cur_fn = None
        elif line.startswith('fnmeta ') and cur_fn is not None:
            m = re.search(r'flags (\d+) (\d+)', line)
            if m and m.group(2) == '1':
                fns[cur_fn]['covered'] = True
            mm = re.search(r'"model" (?:ident|str) "([^"]+)"', line)
            if mm:
                fns[cur_fn]['model'] = mm.group(1)
        elif line.startswith('data '):
            cnt = int(line.split()[1])
            # `tersus-ast 2 mir` header occupies line i+1; nodes 0..(cnt-3) follow.
            nodes = lines[i + 2:i + cnt]
            def decode_name(nid):
                parts = []
                while 0 <= nid < len(nodes):
                    nd = nodes[nid]
                    m = re.match(r'^NamePart "([^"]+)" (\d+)$', nd)
                    if not m:
                        break
                    parts.append(m.group(1))
                    nid = int(m.group(2))
                return ''.join(parts)
            for nd in nodes:
                m = re.match(r'^ProofDef (\d+) ', nd)
                if m:
                    nm = decode_name(int(m.group(1)))
                    if nm:
                        rules.add(nm)
            i += cnt
            continue
        i += 1
    return fns, rules, has_main


def _parse_wire_blocks(payload_bytes):
    """Exact tagged-wire parser (matching lib/data/validator/validator.tersus) returning
    (tokens, check_spans, assume_spans) where each span is (count_tok_idx, start_idx, end_idx)."""
    toks = [int(t) for t in payload_bytes.decode('utf-8').split()]
    pos = 0

    def rd():
        nonlocal pos
        v = toks[pos]
        pos += 1
        return v

    def skip_ints():
        n = rd()
        for _ in range(n):
            rd()

    def skip_valint():
        tag = rd()
        if tag == 0:
            rd()
        elif tag == 1:
            rd()
            skip_ints()
        else:
            raise AssertionError(f'bad ValInt tag {tag}')

    def skip_fn():
        tag = rd()
        assert tag in (0, 1), f'bad Fn tag {tag}'
        rd()

    def skip_ref():
        tag = rd()
        assert tag in (0, 1), f'bad Ref tag {tag}'
        rd()

    def skip_refs():
        n = rd()
        for _ in range(n):
            skip_ref()

    def skip_template():
        rd()  # tid
        ncnt = rd()
        for _ in range(ncnt):
            rd()
            skip_fn()
            skip_ref()
            skip_ints()
        gcnt = rd()
        for _ in range(gcnt):
            rd(); rd(); rd()
        rd(); rd(); rd()

    checks = []
    assumes = []

    def parse_steps():
        cnt_idx = pos
        cnt = rd()
        for _ in range(cnt):
            s_start = pos
            t = rd()
            if t == 0:
                rd(); skip_ref()
            elif t == 1:
                rd(); rd(); skip_fn(); skip_refs()
            elif t == 2:
                rd(); skip_fn(); skip_refs()
            elif t == 3:
                rd(); skip_fn(); skip_refs()
            elif t == 4:
                rd(); skip_ref(); skip_ref(); skip_ref()
            elif t == 5:
                rd(); skip_ref(); skip_ref()
            elif t == 6:
                rd(); skip_ref(); skip_ref(); skip_ref()
            elif t == 7:
                rd(); skip_ref()
            elif t == 8:
                rd(); skip_ref(); skip_ref()
            elif t == 9:
                rd()
            elif t == 10:
                skip_ref()
            elif t == 11:  # ExecutionStep::Check (rel, left, right, quiet)
                rd(); skip_ref(); skip_ref(); rd()
                checks.append((cnt_idx, s_start, pos))
            elif t == 12:  # ExecutionStep::Assume (rel, left, right)
                rd(); skip_ref(); skip_ref()
                assumes.append((cnt_idx, s_start, pos))
            elif t == 13:
                skip_ref(); rd(); rd(); rd()
            elif t == 14:
                skip_ref(); rd(); rd()
            elif t == 15:
                skip_ref(); skip_ref()
            elif t == 16:
                skip_template()
            elif t == 17:
                parse_steps()
            elif t == 18:
                pass
            else:
                raise AssertionError(f'unknown step tag {t}')

    def parse_end():
        t = rd()
        if t == 0:
            pass
        elif t == 1:
            rd()
        elif t == 2:
            rd(); rd(); parse_steps(); parse_steps()
        elif t == 3:
            rd(); rd(); skip_ref(); skip_ref(); skip_ref()
        elif t == 4:
            rd(); rd(); skip_ints(); parse_steps(); parse_steps(); parse_steps(); skip_ints()
            rd(); skip_ref(); skip_ref(); skip_ref(); rd(); skip_ref(); skip_ref()
            if rd():
                skip_ref(); rd(); rd()
            ocnt = rd()
            for _ in range(ocnt):
                rd(); skip_ref(); skip_ref()
        elif t == 5:
            pass
        elif t == 6:
            rd(); rd(); rd(); skip_ints(); parse_steps(); parse_steps(); parse_steps(); skip_ints()
            skip_ref(); rd(); skip_ref(); skip_ref()
        else:
            raise AssertionError(f'unknown end tag {t}')

    rd()  # entry
    # ValidatorContext
    for _ in range(rd()):
        rd(); rd()  # equalities
    for _ in range(rd()):
        rd(); skip_fn(); skip_ints()  # applications
    for _ in range(rd()):
        rd(); rd(); skip_valint()  # constants
    for _ in range(rd()):
        rd(); rd(); rd()  # orders
    for _ in range(rd()):
        rd(); rd()  # different
    for _ in range(rd()):
        rd(); rd(); rd(); rd()  # variants
    skip_ints()  # fieldFunctions
    skip_ints()  # constructorFunctions
    for _ in range(rd()):
        rd(); rd(); rd()  # constructorFields
    for _ in range(rd()):
        rd(); rd(); skip_valint()  # differences
    for _ in range(rd()):
        rd(); rd()  # localBindings
    rd()  # hostLimit
    rd()  # localLimit
    for _ in range(rd()):  # blocks
        rd()  # blk.id
        parse_steps()
        parse_end()
    assert pos == len(toks), f'unconsumed wire tokens: {len(toks) - pos}'
    return toks, checks, assumes


def count_wire_checks_and_assumes(payload_bytes):
    """Independently count wire ExecutionStep::Check (tag 11) and Assume (tag 12)."""
    _, checks, assumes = _parse_wire_blocks(payload_bytes)
    return len(checks), len(assumes)


def mutate_wire_check(payload_bytes, mode):
    """Mutate a real wire frame: remove first Check or turn it into Assume."""
    toks, checks, _ = _parse_wire_blocks(payload_bytes)
    assert checks, 'no Check step found in payload to mutate'
    cnt_idx, s_start, s_end = checks[0]
    new_toks = list(toks)
    if mode == 'remove':
        new_toks[cnt_idx] -= 1
        del new_toks[s_start:s_end]
    elif mode == 'assume':
        # Check is [11, rel, ltag, lval, rtag, rval, quiet]; Assume is [12, rel, ltag, lval, rtag, rval].
        new_toks[s_start] = 12
        del new_toks[s_end - 1]
    else:
        raise ValueError(mode)
    # Entry id followed by newline, remaining space-separated tokens, trailing newline.
    return (f'{new_toks[0]}\n' + ' '.join(str(x) for x in new_toks[1:]) + '\n').encode('utf-8')


def pack_batch_bytes(frames):
    parts = [f'{len(frames)}\n'.encode('utf-8')]
    for _, pay in frames:
        parts.append(pay)
        if not pay.endswith(b'\n'):
            parts.append(b'\n')
    return b''.join(parts)


def reconcile_submission(expected_names, submitted_frames, submitted_hashes, min_checks_by_name,
                         phys_counterparts=None, expected_digests_by_name=None):
    """Independent D2b gate verifier: detects missing frames, missing or mismatched counterparts,
    duplicate occurrences, swapped hash pairs, and removed/weakened Checks."""
    seen_names = {}
    if len(submitted_frames) != len(submitted_hashes):
        return 'count mismatch between submitted frames and paired hashes'
    for idx, ((name, payload), digest) in enumerate(zip(submitted_frames, submitted_hashes)):
        actual_sha = hashlib.sha256(payload).hexdigest()
        if actual_sha != digest:
            return f'hash mismatch / swapped hash pair at slot {idx} ({name})'
        if name in seen_names:
            return f'duplicate occurrence of {name} at slots {seen_names[name]} and {idx}'
        seen_names[name] = idx
        if name in min_checks_by_name:
            checks, _ = count_wire_checks_and_assumes(payload)
            if checks < min_checks_by_name[name]:
                return f'same-name payload {name} lost required Check ({checks} < {min_checks_by_name[name]})'

    for exp in expected_names:
        if exp in seen_names:
            continue
        if phys_counterparts is not None and exp in phys_counterparts:
            cp_sha = phys_counterparts[exp]
            if not re.fullmatch(r'[0-9a-f]{64}', cp_sha):
                return f'invalid counterpart digest length/format for {exp}'
            if expected_digests_by_name is None or exp not in expected_digests_by_name:
                return f'missing expected digest to verify counterpart exemption for {exp}'
            if cp_sha != expected_digests_by_name[exp]:
                return f'mismatched counterpart digest for {exp}'
            continue
        return f'missing frame or missing checked counterpart for {exp}'
    return None


def reconcile_compiler_report(report, e0_map, expected_names, min_checks_by_name,
                              phys_counterparts=None, expected_digests_by_name=None):
    """Reconcile the compiler's actual [PROF] val_frame / val_batch_hashes submission
    against captured E0 frame bytes and MIR-derived expectations."""
    submitted_frames = []
    submitted_hashes = []
    missed_hashes = []
    for entry in report['frames']:
        name = entry['name']
        digest = entry['digest']
        assert name in e0_map, f'compiler submitted unknown frame not in E0 output: {name}'
        payload = e0_map[name]
        assert entry['size'] == len(payload), f'byte size mismatch for {name}: {entry["size"]} != {len(payload)}'
        submitted_frames.append((name, payload))
        submitted_hashes.append(digest)
        if not entry['hit']:
            missed_hashes.append(digest)

    assert len(missed_hashes) == report['misses'], (len(missed_hashes), report['misses'])
    assert len(submitted_frames) == report['hits'] + report['misses'], (len(submitted_frames), report)

    # Reconcile actual batch hashes against missed val_frame digests (emitted by compiler when misses <= 32).
    if report['misses'] <= 32:
        batched_hashes = []
        for bid in sorted(report['groups']):
            batched_hashes.extend(report['groups'][bid])
        assert sorted(batched_hashes) == sorted(missed_hashes), (
            f'val_batch_hashes diverged from missed val_frame digests: {len(batched_hashes)} vs {len(missed_hashes)}'
        )
        assert len(batched_hashes) == report['misses'], (len(batched_hashes), report['misses'])

    return reconcile_submission(
        expected_names, submitted_frames, submitted_hashes, min_checks_by_name,
        phys_counterparts=phys_counterparts, expected_digests_by_name=expected_digests_by_name,
    )


def parse_batch_reports(stderr):
    reports = []
    pending = []
    for line in stderr.splitlines():
        if m := BATCH_SUMMARY.fullmatch(line):
            label, *nums = m.groups()
            rep = dict(zip(('hits', 'misses', 'batches', 'received', 'valid', 'workers', 'launched', 'refusal'),
                           map(int, nums)))
            reports.append(dict(transport=label, groups={}, frames=pending, **rep))
            pending = []
        elif m := INPUT_FRAME.fullmatch(line):
            ordinal, sz, hit = map(int, m.groups()[:3])
            pending.append(dict(ordinal=ordinal, size=sz, hit=bool(hit), digest=m[4], name=m[5]))
        elif m := BATCH_HASHES.fullmatch(line):
            ordinal = int(m[1])
            reports[-1]['groups'][ordinal] = m[2].split()
    return reports


def build_n_helper_program(n_helpers, fail_idx=None):
    lines = []
    for i in range(n_helpers):
        if i == fail_idx:
            lines.append(f'fn f{i}(x: Int) -> Int [{{ }}] [{{ affirm return > 0; }}] {{ return x; }};')
        else:
            lines.append(f'fn f{i}(x: Int) -> Int [{{ affirm x >= 0; affirm x <= 1000000; }}] [{{ affirm return = x + {i + 1}; }}] {{ return x + {i + 1}; }};')
    body = ' +| '.join(f'f{i}(1)' for i in range(n_helpers)) if n_helpers > 0 else '0'
    lines.append(f'return {body};')
    return '\n'.join(lines) + '\n'


def find_validator_bin(cache_dir):
    certs = sorted(cache_dir.glob('validator-checked-*.cert'))
    assert certs, f'no certified validator in {cache_dir}'
    for cert in certs:
        b = cert.with_suffix('')
        if b.is_file() and os.access(b, os.X_OK):
            return b
    raise AssertionError('no executable certified validator found')


def exercise(binary, root):
    cache = root / 'cache'
    cache.mkdir()
    base_env = dict(
        os.environ,
        TERSUS_CACHE_DIR=str(cache),
        TERSUS_ROOT=str(REPO),
        TERSUS_PROFILE='1',
        TERSUS_INPROC_WORKERS='1',
        TERSUS_VAL_WORKERS='4',
        TERSUS_TEST_PROOF_CACHE_TRACE='1',
        TERSUS_DUMP_PASS_DIR='',
    )
    base_env.pop('TERSUS_BIN', None)

    def run_cli(*args, expected_rc=0, **overrides):
        proc = subprocess.run([str(binary), *args], cwd=REPO, env=base_env | overrides,
                              capture_output=True, text=True, timeout=300)
        assert proc.returncode == expected_rc, (proc.args, proc.returncode, proc.stderr, proc.stdout)
        return proc

    # Warm validator once.
    run_cli('check', 'examples/hello.tersus')
    val_bin = find_validator_bin(cache)

    # 1. Rich obligation program: direct E0, framed mailbox E0, framed subprocess E0,
    #    ordinary + physical requests, fresh + mixed-hit caches.
    rich_src = root / 'rich.tersus'
    rich_src.write_text(RICH_OBLIGATION_SOURCE)

    # (a) Direct E0 fresh check (clear all verdict markers so both physical and logical
    #     passes run fresh and emit full [PROF] val_frame + val_batch_hashes traces).
    vdirs = sorted(cache.glob('verdicts-v2-*'))
    assert len(vdirs) == 1
    vdir = vdirs[0]
    for p in vdir.iterdir():
        p.unlink()
    p_typed = run_cli('check', str(rich_src))
    assert p_typed.stdout.strip() == 'OK'
    assert '[PROF] val_e0_typed:' in p_typed.stderr
    assert '[PROF] val_phys_encode:' in p_typed.stderr
    assert '[PROF] val_encode:' in p_typed.stderr
    typed_reports = parse_batch_reports(p_typed.stderr)
    assert len(typed_reports) == 2 and all(r['transport'] == 'typed' for r in typed_reports), typed_reports
    print('PASS rich obligation program direct E0 (typed) cold', flush=True)

    # (b) Framed E0 (mailbox via TERSUS_DUMP_PASS_DIR) — clear markers again so framed cold
    #     submissions emit full [PROF] val_frame + val_batch_hashes AND capture actual requests.
    dumps = root / 'rich-dumps'
    dumps.mkdir()
    for p in vdir.iterdir():
        p.unlink()
    p_framed = run_cli('check', str(rich_src), TERSUS_DUMP_PASS_DIR=str(dumps))
    assert p_framed.stdout.strip() == 'OK'
    assert '[PROF] val_e0_mailbox:' in p_framed.stderr
    framed_reports = parse_batch_reports(p_framed.stderr)
    assert len(framed_reports) == 2 and all(r['transport'] == 'framed' for r in framed_reports), framed_reports
    phys_reqs = sorted(dumps.glob('*validation-mono-encode_physical.req'))
    log_reqs = sorted(dumps.glob('*validation-encode.req'))
    assert len(phys_reqs) == 1 and len(log_reqs) == 1, (phys_reqs, log_reqs)

    # Run E0 directly on the exact captured requests to inspect actual encoded frames before names disappear.
    phys_enc = subprocess.run([str(binary), '__tersus_em'], input=phys_reqs[0].read_bytes(),
                              capture_output=True, timeout=120, check=True).stdout
    log_enc = subprocess.run([str(binary), '__tersus_em'], input=log_reqs[0].read_bytes(),
                             capture_output=True, timeout=120, check=True).stdout
    phys_frames = parse_encoded_frames(phys_enc)
    log_frames = parse_encoded_frames(log_enc)

    # Derive expected identities INDEPENDENTLY from captured input MIR (NEVER from log_map or selector output!).
    phys_fns, _, _ = parse_mir_declarations(phys_reqs[0].read_text())
    log_fns, log_rules, log_has_main = parse_mir_declarations(log_reqs[0].read_text())
    assert log_has_main
    assert 'plusTwo' in log_rules, f'missing bodied rule plusTwo in MIR: {sorted(log_rules)}'
    for req_fn in ('takeNarrowA', 'bumpPos', 'applyChecked', 'forwardNarrow',
                   'forwardNarrow[E::A]', 'forwardNarrow[Int]',
                   '<std$core$types$Option>::unwrap', 'idCov'):
        assert req_fn in log_fns, f'missing expected declaration {req_fn} in MIR: {sorted(log_fns)}'
    phys_bridge_names = {n for n, info in phys_fns.items() if info['model'] in ('physicalBridge', 'sliceFromSeq')}
    assert 'std$core$storage$listAsSlice' in phys_bridge_names
    assert 'std$core$storage$listSubSlice' in phys_bridge_names

    phys_map = {n: p for n, p in phys_frames}
    log_map = {n: p for n, p in log_frames}
    log_digests = {n: hashlib.sha256(p).hexdigest() for n, p in log_frames}
    phys_counterparts = {n: hashlib.sha256(phys_map[n]).hexdigest() for n in phys_bridge_names}

    # Build expected logical obligations strictly from MIR declarations + known conversion witness.
    expected_logical = [
        'rule plusTwo', 'takeNarrowA', 'bumpPos', 'applyChecked',
        'forwardNarrow', '<std$core$types$Option>::unwrap<E::A>', 'idCov<Int>',
        'function conversion bumpPos #1', 'main',
    ] + sorted(phys_bridge_names)
    min_checks = {'bumpPos': count_wire_checks_and_assumes(log_map['bumpPos'])[0]}
    assert min_checks['bumpPos'] >= 1, 'bumpPos expected at least 1 Check step'

    # Reconcile BOTH actual compiler cold submissions (direct typed AND framed mailbox):
    #  - report[0] = physical pass (34 frames > 32 trace cap; verify ALL phys_frames retained & validated with 0 exemptions)
    #  - report[1] = logical pass (<= 32 frames; reconcile EVERY [PROF] val_frame & val_batch_hashes against E0 bytes + MIR!)
    phys_hashes = [hashlib.sha256(p).hexdigest() for _, p in phys_frames]
    assert reconcile_submission(sorted(phys_bridge_names), phys_frames, phys_hashes, {}) is None
    for label, reps in (('typed', typed_reports), ('framed', framed_reports)):
        assert reps[0]['hits'] == 0 and reps[0]['misses'] == len(phys_frames) and reps[0]['valid'] == reps[0]['batches'], (label, reps[0])
        assert len(reps[1]['frames']) > 0 and reps[1]['misses'] <= 32, (label, reps[1])
        err_l = reconcile_compiler_report(
            reps[1], log_map, expected_logical, min_checks,
            phys_counterparts=phys_counterparts, expected_digests_by_name=log_digests,
        )
        assert err_l is None, f'{label} logical actual submission reconciliation failed: {err_l}'
        # Verify physical bridges were actually exempted in the fresh cold logical pass (since physical pass ran fresh).
        log_submitted_names = {f['name'] for f in reps[1]['frames']}
        for bname in phys_bridge_names:
            assert bname not in log_submitted_names, f'{label} logical pass unexpectedly re-submitted exact checked counterpart {bname}'
        assert '<std$core$types$Option>::unwrap<E::A>' in log_submitted_names, f'{label} logical pass dropped narrowed copy'
    print('PASS rich obligation program typed + framed actual submission & MIR-independent reconciliation', flush=True)

    # (c) Framed subprocess E0 (`TERSUS_INPROC_WORKERS=0`) with mixed-hit cache:
    #     delete prog-* and half of exact-frame markers and verify mixed hits + misses succeed cleanly.
    for p in list(vdir.glob('prog-*')):
        p.unlink()
    frame_markers = [p for p in vdir.iterdir() if re.fullmatch(r'[0-9a-f]{64}', p.name)]
    assert len(frame_markers) >= 4
    for p in frame_markers[:len(frame_markers) // 2]:
        p.unlink()
    p_sub = run_cli('check', str(rich_src), TERSUS_INPROC_WORKERS='0')
    assert p_sub.stdout.strip() == 'OK'
    assert '[PROF] val_e0_subprocess:' in p_sub.stderr
    sub_reports = parse_batch_reports(p_sub.stderr)
    assert any(r['hits'] > 0 and r['misses'] > 0 for r in sub_reports), sub_reports
    print('PASS rich obligation program framed subprocess mixed-hit cache', flush=True)

    # 2. Gate negative controls on the independent reconciler (verifying EVERY defect class is caught,
    #    including mismatched counterpart digest and same-name payload with Check removed/assumed that passes validator!).
    log_hashes = [hashlib.sha256(p).hexdigest() for _, p in log_frames]
    # (a) Missing frame
    dropped_frames = [(n, p) for n, p in log_frames if n != 'bumpPos']
    dropped_hashes = [hashlib.sha256(p).hexdigest() for _, p in dropped_frames]
    err = reconcile_submission(expected_logical, dropped_frames, dropped_hashes, min_checks,
                               phys_counterparts=phys_counterparts, expected_digests_by_name=log_digests)
    assert err and 'missing frame' in err, err
    # (b) Missing counterpart (bridge absent from both logical submission AND phys_counterparts)
    no_bridge_frames = [(n, p) for n, p in log_frames if n != 'std$core$storage$listSubSlice']
    no_bridge_hashes = [hashlib.sha256(p).hexdigest() for _, p in no_bridge_frames]
    err = reconcile_submission(expected_logical, no_bridge_frames, no_bridge_hashes, min_checks,
                               phys_counterparts={}, expected_digests_by_name=log_digests)
    assert err and 'missing' in err, err
    # (b2) Mismatched counterpart digest (bridge absent from logical submission; counterpart digest does not match)
    bad_cp = dict(phys_counterparts)
    bad_cp['std$core$storage$listSubSlice'] = '0' * 64
    err = reconcile_submission(expected_logical, no_bridge_frames, no_bridge_hashes, min_checks,
                               phys_counterparts=bad_cp, expected_digests_by_name=log_digests)
    assert err and 'mismatched counterpart digest' in err, err
    # (c) Duplicate occurrence
    dup_frames = log_frames + [('bumpPos', log_map['bumpPos'])]
    dup_hashes = [hashlib.sha256(p).hexdigest() for _, p in dup_frames]
    err = reconcile_submission(expected_logical, dup_frames, dup_hashes, min_checks,
                               phys_counterparts=phys_counterparts, expected_digests_by_name=log_digests)
    assert err and 'duplicate occurrence' in err, err
    # (d) Swapped hash pair
    swapped_hashes = list(log_hashes)
    swapped_hashes[0], swapped_hashes[1] = swapped_hashes[1], swapped_hashes[0]
    err = reconcile_submission(expected_logical, log_frames, swapped_hashes, min_checks,
                               phys_counterparts=phys_counterparts, expected_digests_by_name=log_digests)
    assert err and 'swapped hash pair' in err, err
    # (e) Same-name payload with required Check removed OR turned into Assume (even though validator accepts it!)
    for mut_mode in ('remove', 'assume'):
        mut_pay = mutate_wire_check(log_map['bumpPos'], mut_mode)
        # Confirm mutated frame STILL passes certified validator binary with Valid (`0 0 -1 -1 -1\n0\n`)!
        v_check = subprocess.run([str(val_bin)], input=pack_batch_bytes([('bumpPos', mut_pay)]),
                                 capture_output=True, timeout=60, check=True)
        assert v_check.stdout.decode('utf-8').strip() == '0 0 -1 -1 -1\n0', v_check.stdout
        mut_frames = [(n, mut_pay if n == 'bumpPos' else p) for n, p in log_frames]
        mut_hashes = [hashlib.sha256(p).hexdigest() for _, p in mut_frames]
        err = reconcile_submission(expected_logical, mut_frames, mut_hashes, min_checks,
                                   phys_counterparts=phys_counterparts, expected_digests_by_name=log_digests)
        assert err and 'lost required Check' in err, (mut_mode, err)
    print('PASS Gate negative controls (missing frame/counterpart, mismatched counterpart digest, duplicate, swapped hash, removed/assumed Check)', flush=True)

    # 3. 16-frame validator dispatch threshold: below (15), at (16), above (17) in BOTH typed and framed modes!
    t16_src = root / 't16.tersus'
    t16_dumps = root / 't16-dumps'
    t16_dumps.mkdir()
    for mode, dump_dir in [('typed', ''), ('framed', str(t16_dumps))]:
        for total_frames, exp_workers, exp_batches in [(15, 1, 1), (16, 1, 1), (17, 4, 17)]:
            # Clear verdict markers so every frame is a cold miss hitting the threshold branch directly.
            for p in vdir.iterdir():
                p.unlink()
            t16_src.write_text(build_n_helper_program(total_frames - 1))
            proc = run_cli('--no-prelude', 'check', str(t16_src), TERSUS_DUMP_PASS_DIR=dump_dir)
            assert proc.stdout.strip() == 'OK'
            rep = parse_batch_reports(proc.stderr)[-1]
            assert rep['transport'] == mode, rep
            assert rep['misses'] == total_frames and rep['hits'] == 0, rep
            assert rep['workers'] == exp_workers and rep['batches'] == exp_batches and rep['valid'] == exp_batches, rep
    print('PASS 16-frame threshold below/at/above (15, 16, 17) in typed + framed', flush=True)

    # 4. 40-function encoder parallel threshold (`size(&normIdxs) >= 40`):
    #    below (39 helpers), at (40 helpers), above (41 helpers) — BOTH valid AND separate refusal batches!
    t40_src = root / 't40.tersus'
    for n_helpers in (39, 40, 41):
        t40_dumps = root / f't40-dumps-{n_helpers}'
        t40_dumps.mkdir()
        for p in vdir.iterdir():
            p.unlink()
        t40_src.write_text(build_n_helper_program(n_helpers))
        # Valid batch via framed dump so we reconcile EVERY emitted frame against input declarations!
        proc = run_cli('--no-prelude', 'check', str(t40_src), TERSUS_DUMP_PASS_DIR=str(t40_dumps))
        assert proc.stdout.strip() == 'OK'
        enc_reqs = sorted(t40_dumps.glob('*validation-encode.req'))
        assert len(enc_reqs) == 1
        enc_out = subprocess.run([str(binary), '__tersus_em'], input=enc_reqs[0].read_bytes(),
                                 capture_output=True, timeout=120, check=True).stdout
        frames40 = parse_encoded_frames(enc_out)
        expected40 = [f'f{i}' for i in range(n_helpers)] + ['main']
        hashes40 = [hashlib.sha256(p).hexdigest() for _, p in frames40]
        assert len(frames40) == n_helpers + 1, (n_helpers, len(frames40))
        assert reconcile_submission(expected40, frames40, hashes40, {}) is None

        # Also exercise typed (direct E0) on the same threshold count.
        for p in vdir.iterdir():
            p.unlink()
        p_t = run_cli('--no-prelude', 'check', str(t40_src))
        assert p_t.stdout.strip() == 'OK'
        assert '[PROF] val_e0_typed:' in p_t.stderr
        rep_t = parse_batch_reports(p_t.stderr)[-1]
        assert rep_t['misses'] == n_helpers + 1 and rep_t['workers'] == 4 and rep_t['valid'] == rep_t['batches'], rep_t

        # Separate refusal batch (driver stops at first failure): fail the final helper f{n_helpers - 1}.
        fail_idx = n_helpers - 1
        t40_src.write_text(build_n_helper_program(n_helpers, fail_idx=fail_idx))
        for p in vdir.iterdir():
            p.unlink()
        p_ref = run_cli('--no-prelude', 'check', str(t40_src), expected_rc=1)
        assert f'(in f{fail_idx}' in p_ref.stderr, p_ref.stderr
    print('PASS 40-function encoder threshold below/at/above (39, 40, 41) valid + separate refusals', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='tersus-d2b-controls-') as d:
        exercise(args.binary.resolve(), Path(d))
    print('D2B_SUBMISSION_CONTROLS_OK')


if __name__ == '__main__':
    main()
