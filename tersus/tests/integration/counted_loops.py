#!/usr/bin/env python3
"""Check counted-loop LLVM shapes and run the same cases as native code."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


REPO = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_suffix('.tersus').resolve()

# Raw owned MIR can expose or write an Int slot without an explicit Borrow.
MIR = '''pass emit
tersus-mir 1
defs 2
def 0 fn "example" "example" "" "" "" 1 1 -1 -1 -1 "" 0 0 0 0
def 1 entry "main" "main" "" "" "" 2 1 -1 -1 -1 "" 0 0 0 0
ownership 0
function "example" params 2 1 2 returns some int sizeparams 0 typeparams 0 borrowed 0
fnmeta kind fn span 1 1 extern none flags 0 0 attrs 0 def 0
local 0 return none int
local 1 user some "i" int
local 2 user some "n" int
local 3 temp none bool
local 4 temp none int
local 5 temp none int
block 0
{setup}goto 1
block 1
assign 3 binary lt copy 1 copy 2
switch copy 3 2 3
block 2
{mutation}assign 1 binary add copy 1 const int 3
goto 1
block 3
assign 0 use copy 1
return
end
main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0
fnmeta kind entry span 2 1 extern none flags 0 0 attrs 0 def 1
local 0 return none int
block 0
assign 0 use const int 0
return
end
'''


def run(*args, check=True, stdin=None):
    result = subprocess.run(args, cwd=REPO, capture_output=True, input=stdin, timeout=360)
    if check and result.returncode:
        raise AssertionError(f'{args}: exit {result.returncode}\n{result.stderr.decode(errors="replace")}')
    return result


def body(ir, name):
    pattern = rf'^define [^\n]*@"fn\.{name}"\([^\n]*\n(.*?)^}}'
    match = re.search(pattern, ir, re.M | re.S)
    assert match, f'no LLVM definition for {name}'
    return match[1]


def check_disconnected_latches(compiler):
    # The diagnostic emitter preserves disconnected MIR blocks, unlike the optimized path.
    raw = MIR.removeprefix('pass emit\n').format(setup='', mutation='')
    args = (compiler, '__tersus_em', 'bodies')
    for stride, latch in ((1, b'%lc.'), (3, b'%loop.more')):
        rv = f'binary add copy 1 const int {stride}'
        for update in (f'assign 1 {rv}', f'assignref 1 0 {rv}', f'assign 4 {rv}\nassign 1 use copy 4'):
            control = raw.replace('assign 1 binary add copy 1 const int 3', update)
            text = run(*args, stdin=control.encode()).stdout
            assert latch in text and re.search(rb'store i64 %[^,]+, ptr %l\.1\b', text), update
    dead = raw.replace('params 2 1 2', 'params 3 1 2 6')
    dead = dead.replace('block 0\ngoto 1', 'local 6 user some "choose" bool\nblock 0\nassign 0 use const int 0\nreturn')
    dead = dead.replace('block 2\nassign 1 binary add copy 1 const int 3\ngoto 1', '''block 2
switch copy 6 4 5
block 4
assign 1 binary add copy 1 const int 1
goto 1
block 5
assign 1 binary add copy 1 const int 3
goto 1''')
    text = run(*args, stdin=dead.encode()).stdout
    assert b'bb4:' in text and b'bb5:' in text, 'the disconnected MIR did not reach emission'
    assert b'%lc.' not in text and b'%loop.more' not in text, 'mixed latches claimed a disconnected header'


def check_call_destination(compiler):
    raw = MIR.removeprefix('pass emit\n').format(setup='', mutation='')
    raw = raw.replace('defs 2\n', 'defs 3\n').replace(
        'ownership 0\n', 'def 2 fn "newBound" "newBound" "" "" "" 1 1 -1 -1 -1 "" 0 0 0 0\nownership 0\n',
    )
    raw = raw.replace('main "main" params', '''function "newBound" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0
fnmeta kind fn span 1 1 extern none flags 0 0 attrs 0 def 2
local 0 return none int
block 0
assign 0 use const int 1
return
end
main "main" params''')
    for destination, counted in ((5, True), (2, False)):
        case = raw.replace('block 2\n', f'block 2\ncall const fn "newBound" 0 {destination} 4\nblock 4\n')
        text = run(compiler, '__tersus_em', 'bodies', stdin=case.encode()).stdout
        assert re.search(
            rb'(%c\d+) = call i64 @"fn\.newBound"\(\)\n    store i64 \1, ptr %l\.' + str(destination).encode() + rb'\b',
            text,
        ), 'fixture no longer stores the call result to the selected slot'
        if counted:
            assert b'%loop.more' in text, 'call to an unrelated destination suppressed counting'
        else:
            assert b'%loop.more' not in text, 'counted a loop whose bound is overwritten by a call result'
            assert re.search(rb'bb1:\n(?:    [^\n]+\n)*?    (%c\d+) = icmp slt i64 [^\n]+\n    br i1 \1, label %bb2, label %bb3', text)
            assert re.search(rb'store i64 %[^,\n]+, ptr %l\.1\n    br label %bb1\n', text), 'lost the ordered backedge'


def main(compiler):
    cli = (str(Path(compiler).resolve()), '--repo-root', str(REPO))
    ir = run(*cli, 'llvm', SOURCE).stdout.decode()
    for name in ('unitRange', 'unitDown', 'capturedBounds'):
        text = body(ir, name)
        # The guard and latch must use the same bound, whether loaded once or already in SSA.
        bound = re.search(r'%lc\.\d+ = icmp ne i64 %[^,]+, (%(?:lb|p)\.\d+)', text)
        assert bound and re.search(r'icmp s(?:lt|gt) i64 [^\n]*' + re.escape(bound[1]) + r'\b', text), name
        assert re.search(r'(%c\d+) = icmp s(?:lt|gt) i64 [^\n]+\n    br i1 \1,', text), name
        assert '%loop.count' not in text, name
    for name, width, magnitude in (
        ('up', 64, 3), ('down', 64, 7), ('signedDistance', 64, 9223372036854775807),
        ('minimumStep', 64, 9223372036854775808), ('unsignedUp', 8, 3), ('unsignedDown', 64, 7),
        ('unsignedWide', 128, 170141183460469231731687303715884105727), ('finalUpdate', 64, 3), ('nested', 64, 3),
    ):
        text = body(ir, name)
        assert '%loop.remaining.' in text, name
        assert re.search(rf'udiv i{width} %loop\.last\d+, {magnitude}\b', text), name
        assert re.search(rf'%loop\.more\d+ = icmp ne i{width} %loop\.next\d+, 0', text), name
    for name in ('mutableBound', 'borrowedBound', 'variableStep', 'wrappingStep', 'effectfulBound', 'skippedStep', 'rewrittenIndex'):
        text = body(ir, name)
        assert 'icmp slt i64 ' in text and '%loop.more' not in text and '%lc.' not in text, name
    assert 'add nsw i64' in body(ir, 'unitRange')
    assert 'add nsw i64' in body(ir, 'finalUpdate')
    assert '@llvm.sadd.with.overflow' not in ir

    with tempfile.TemporaryDirectory(prefix='tersus-counted-loops-') as tmp:
        request = Path(tmp) / 'alias.req'
        for setup, mutation, counted in (
            ('', '', True),
            ('assign 4 listop refAddr 1 copy 2\n', 'assign 5 listop rawStoreInt 2 copy 4 const int 1\n', False),
            ('', 'assign 5 listop cellReplace 2 copy 2 const int 1\n', False),
        ):
            request.write_text(MIR.format(setup=setup, mutation=mutation))
            emitted = run(*cli, 'replay-pass', 'em', request, '-o', '-').stdout.decode()
            text = body(emitted, 'example')
            assert ('%loop.more' in text) == counted, (setup, mutation)
            if counted:
                assert 'alloca i1' not in text, 'guard-only Boolean still has a stack slot'
                assert '%l.2 =' not in text and 'i64 %p.2' in text, 'immutable bound spilled'
                assert '%l.1 = alloca i64' in text, 'reassigned parameter lost its slot'
            elif setup:
                assert '%l.2 = alloca i64' in text, 'address-taken bound lost its slot'

        binary = Path(tmp) / 'loops'
        run(*cli, 'build', SOURCE, '-o', binary)
        assert run(binary).stdout == b'BBBBBBBBB'
        # Phase 6 retires runtime overflow traps: an unguarded counted step that can overflow is refused at validation time.
        unguarded = b'fn bad(start: Int, end: Int) -> Int ~ { i = start; while i < end ~ { i = i + 3; }; return i; }; return bad(9223372036854775806, 9223372036854775807);\n'
        refused = run(*cli, 'check', '-', check=False, stdin=unguarded)
        assert refused.returncode != 0 and b'Validation failed' in refused.stdout + refused.stderr, refused
    check_disconnected_latches(cli[0])
    check_call_destination(cli[0])
    print('Counted-loop LLVM and behavior checks passed')


if __name__ == '__main__':
    main(sys.argv[1])
