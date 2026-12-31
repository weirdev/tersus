#!/usr/bin/env python3
"""Check the LLVM IR of a failed thread launch and of both JoinTask emitters.

From tersus/: python3 tests/integration/thread_launch_ir.py ./tersus
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


PROGRAM = '''a = Thread::spawn(move fn(self) -> I64 => 41);
b = Thread::spawn(move fn(self) -> List<I64> => [1, 2]);
ra = a.join();
rb = b.join();
return ra +| size(&rb);
'''
TRAP = re.compile(r'call i64 asm sideeffect "syscall", "[^"]*"\(i64 231, i64 103\)')


def functions(ir, marker):
    found = re.findall(rf'^define [^\n]*@"fn\.[^"]*{re.escape(marker)}[^"]*"\([^\n]*\n.*?^}}', ir, re.M | re.S)
    assert found, f'missing {marker} functions'
    return found


def blocks(body):
    out = {}
    label = 'entry'
    for line in body.splitlines()[1:]:
        m = re.fullmatch(r'([A-Za-z_][\w.]*):', line.strip())
        if m:
            label = m[1]
            out[label] = []
        else:
            out.setdefault(label, []).append(line.strip())
    return out


def check_spawn(body):
    bs = blocks(body)
    fail = [k for k in bs if k.startswith('spawn_fail')]
    done = [k for k in bs if k.startswith('spawn_done')]
    assert len(fail) == 1 and len(done) == 1, body
    job = re.search(r'%(tjob\d+) = call ptr @tersus_addr_alloc', body)[1]
    slot = re.search(r'%(tslot\d+) = call ptr @tersus_addr_alloc', body)[1]
    frees = [l for l in bs[fail[0]] if l.startswith('call void @tersus_addr_free')]
    assert frees == [f'call void @tersus_addr_free(ptr %{job})', f'call void @tersus_addr_free(ptr %{slot})'], frees
    sel = re.search(rf'%(tslot_out\d+) = select i1 %th_ok\d+, ptr %{slot}, ptr null', '\n'.join(bs[done[0]]))
    assert sel, 'a failed launch must return a null slot'
    after = '\n'.join(bs[done[0]])
    assert f'store ptr %{sel[1]}, ptr' in after, 'the selected slot must be the one returned'
    assert f'store ptr %{slot}, ptr' not in after, 'the raw slot must not escape a failed launch'
    assert TRAP.search(body), 'Thread::spawn must fail-stop on a failed launch'


def check_join(body, read):
    bs = blocks(body)
    bad = [k for k in bs if k.startswith('join_bad')]
    ok = [k for k in bs if k.startswith('join_ok')]
    assert len(bad) == 1 and len(ok) == 1, body
    assert TRAP.search(bs[bad[0]][0]) and bs[bad[0]][1] == 'unreachable', bs[bad[0]]
    guard = '\n'.join(bs['bb0'])
    mh = re.search(r'(%\w+)\s*=\s*icmp ne i64 %\w+, 0', guard)
    ms = re.search(r'(%\w+)\s*=\s*icmp ne ptr %(\w+), null', guard)
    assert mh and ms, guard
    slot = ms[2]
    mand = re.search(rf'(%\w+)\s*=\s*and i1 (?:{re.escape(mh[1])}, {re.escape(ms[1])}|{re.escape(ms[1])}, {re.escape(mh[1])})', guard)
    assert mand, guard
    assert re.search(rf'br i1 {re.escape(mand[1])}, label %{re.escape(ok[0])}, label %{re.escape(bad[0])}', guard), guard
    for label, lines in bs.items():
        uses = [l for l in lines if '@tersus_thread_join' in l or (f'ptr %{slot}' in l and 'icmp' not in l)]
        assert label == ok[0] or not uses, f'{label} reads or frees the slot before the guard: {uses}'
    guarded = '\n'.join(bs[ok[0]])
    assert '@tersus_thread_join' in guarded and f'call void @tersus_addr_free(ptr %{slot})' in guarded, guarded
    assert re.search(read.format(slot=re.escape(slot)), guarded, re.M), f'expected {read} in the guarded join'


def main(tersus):
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'launch.tersus'
        src.write_text(PROGRAM)
        proc = subprocess.run([tersus, 'llvm', str(src)], capture_output=True, text=True, timeout=300)
    if proc.returncode:
        raise AssertionError(proc.stderr)
    ir = proc.stdout
    spawns = functions(ir, 'Thread>::spawn[')
    assert len(spawns) == 2, len(spawns)
    for body in spawns:
        check_spawn(body)
    check_join(functions(ir, 'Thread>::join<I64>')[0], r'load i64, ptr %{slot}$')
    check_join(functions(ir, 'Thread>::join<std$core$types$List<I64>>')[0], r'@llvm\.memcpy[^\n]*, ptr %{slot}, ')
    print('PASS thread launch IR: (0, null) on failure; scalar and aggregate joins guarded')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(strict=True))
