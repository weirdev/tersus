#!/usr/bin/env python3
"""Pin the raw E0 source-map protocol and its proof CLI consumers."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


# Captured from `tersus --no-prelude check -` with:
#   x = 2719;
#   y = x; affirm x > 0;
#   return y;
MIR = b'''tersus-mir 4
defs 1
def 0 entry "main" "main" "" "" "" 0 0 -1 -1 -1 "" 0 0 0 0
ownership 0
main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0
fnmeta kind entry span 0 0 extern none flags 0 0 attrs 0 def 0
spec requires 0 ensures 1 termination none writes 0 mutparams 0 from 0
env none 0
local 0 return none int
local 1 user some "x" int
local 2 user some "y" int
block 0
assign 1 use const int 2719
assign 2 use copy 1
ghost validation none 2 "x" copy 1 "y" copy 2 2
assign 0 use copy 2
return
end
copies 0
linear 0
drops 0
stubs 0
declared 0
nested 0
assumes 0
data 37
tersus-ast 2 mir
StatementsEnd
NamesEnd
NameEnd
NamePart "b" 2
NamesCons 3 1
NameEnd
NamePart "a" 5
NamesCons 6 4
ValidationsEnd
ValidationsEnd
Rel Gt
BuiltinFunct 10
ProofsEnd
VFunct 7 8 9 11 12
CTerm 13
ProofsEnd
NameEnd
NamePart "0" 16
VInt 17
CTerm 18
ProofsCons 19 15
NameEnd
NamePart "x" 21
ATerm 22
ProofsCons 23 20
FApp 14 24
ProofAssert 25
ValidationStatement 26
StatementsCons 27 0
StatementsEnd
Block 29
StatementsCons 30 28
StatementsEnd
Block 32
StatementsCons 33 31
root 34
'''
WIRE = (b'OK 1\nENTRY "main" 237\n-1 \n'
        b'0 0 4 3 0 0 0 2 0 0 9223372036854775807 1 0 0 -9223372036854775808 0 0 0 2719 0 0 0 0 0 0 0 0 4 3 2 -1 0 1 0 0 '
        b'10 0 1 1 0 12 3 1 1 0 1 12 3 0 1 1 2 0 2 0 1 12 3 1 1 0 2 12 3 0 2 1 2 11 2 1 3 0 1 0 0 0 0 2 12 3 1 1 0 0 12 3 0 0 1 2 0 \n')
SITES = b'SITES 1\n'
TRUNCATED = SITES + b'TRUNCATED\n'
CAFE = b'"caf\\xC3\\xA9"'


def add_small_frame(mir):
    # Give a second frame one site on the same line as the crowded frame.
    function = b'''function NAME params 0 returns some int sizeparams 0 typeparams 0 borrowed 0
fnmeta kind fn span 1 1 extern none flags 0 0 attrs 0 def 1
spec requires 0 ensures 1 termination none writes 0 mutparams 0 from 0
env none 0
local 0 return none int
block 0
ghost position none 0 10 1
assign 0 use const int 1
return
end
'''.replace(b'NAME', CAFE)
    empty_contracts = b'''StatementsEnd
Block 35
StatementsCons 36 34
StatementsEnd
Block 38
StatementsCons 39 37
root 40
'''
    return (mir.replace(b'defs 1\n', b'defs 2\n')
            .replace(b'ownership 0\n', b'def 1 fn NAME NAME "" "" "" 1 1 -1 -1 -1 "" 0 0 0 0\nownership 0\n'.replace(b'NAME', CAFE))
            .replace(b'spec requires 0 ensures 1', b'spec requires 2 ensures 3')
            .replace(b'"y" copy 2 2\n', b'"y" copy 2 4\n')
            .replace(b'main "main" params', function + b'main "main" params')
            .replace(b'\nassign 1 ', b'\nghost function none 0 ' + CAFE + b' ' + CAFE + b' true\nassign 1 ')
            .replace(b'declared 0\n', b'declared 1 ' + CAFE + b'\n')
            .replace(b'data 37\n', b'data 43\n')
            .replace(b'root 34\n', empty_contracts))


def exercise(tersus):
    marked = (MIR.replace(b'\nassign 2 ', b'\nghost position none 0 2 1\nassign 2 ')
              .replace(b'\nghost validation ', b'\nghost position none 0 2 8\nghost validation ')
              .replace(b'\nassign 0 ', b'\nghost position none 0 3 1\nassign 0 '))
    bound = b'SITE "main" 0 6 2 8 "boundary"\n'
    check = b'SITE "main" 0 6 2 8 "check: x > 0\\x09line 2"\n'
    source = b'SOURCE "main" "pkg" "mod" "file"\n'
    identified = marked.replace(b'def 0 entry "main" "main" "" "" ""',
                                b'def 0 entry "main" "main" "pkg" "mod" "file"')
    many = b''.join(f'ghost position none 0 10 {col}\nassign 2 use copy 1\n'.encode()
                    for col in range(1, 66))
    crowded = marked.replace(b'ghost position none 0 3 1\n', many + b'ghost position none 0 3 1\n')
    with_small_frame = add_small_frame(crowded)
    small_boundary = b'SITE ' + CAFE + b' 0 0 10 1 "boundary"\n'

    for mode in ('validation', 'validation-mono'):
        def invoke(header, mir):
            request = f'pass {mode}-{header}\nprogram {mir.count(bytes([10]))}\n'.encode() + mir
            return subprocess.run([tersus, '__tersus_em'], input=request,
                                  capture_output=True, timeout=30)

        def e0(header, mir=marked):
            proc = invoke(header, mir)
            assert proc.returncode == 0, proc.stderr
            return proc.stdout

        assert e0('encode', MIR) == e0('encode') == WIRE
        assert e0('note "main" 0 6', MIR) == b'NOTE "x > 0"\n'
        assert e0('note "main" 0 6') == b'NOTE "x > 0\\x09line 2"\n'
        assert e0('sites 2 0') == SITES + b'SITE "main" 0 3 2 1 "boundary"\n' + bound + check
        assert e0('sites 2 8') == SITES + bound + check
        assert e0('sites 2 8', identified) == SITES + source + bound + check
        assert e0('sites "main" 0 6') == SITES + check
        assert e0('sites "main" 0 3') == e0('sites "main" -1 0') == SITES
        assert e0('sites 2 7') == e0('sites 99 0') == e0('sites 2 0', MIR) == SITES
        assert e0('sites 10 65', crowded) == SITES + b'SITE "main" 0 199 10 65 "boundary"\n'
        assert e0('sites 10 0', crowded) == TRUNCATED
        assert e0('sites 10 0', with_small_frame) == TRUNCATED
        assert e0(f'sites function {CAFE.decode()} 10 0', with_small_frame) == SITES + small_boundary
        assert e0('sites function "main" 10 0', with_small_frame) == TRUNCATED
        assert e0('sites function "missing" 10 0', with_small_frame) == SITES
        assert b'could not read request header' in invoke('sites function main 2 8', marked).stderr
        assert b'could not read request header' in invoke('sites 0 0', marked).stderr
        assert b'could not read request header' in invoke('sites 2 -1', marked).stderr


def exercise_unicode_cli(tersus):
    root = Path(__file__).resolve().parents[2]
    text = 'fn café() -> Int [{ }] [{ }] {\n    affirm 5 = 6;\n    return 5;\n};\nreturn 0;\n'
    with tempfile.TemporaryDirectory(prefix='tersus-proof-unicode-') as directory:
        source = Path(directory) / 'proofs.tersus'
        source.write_text(text, encoding='utf-8')

        def explain(*args):
            proc = subprocess.run(
                [tersus, '--repo-root', root, '--std-root', root / 'lib/std', '--no-prelude',
                 'proof', 'explain', source, '--json', *args],
                capture_output=True, text=True, encoding='utf-8', timeout=300,
            )
            assert proc.returncode == 0, (proc.stdout, proc.stderr)
            return json.loads(proc.stdout)

        for args, status in (
            (('--at', '2:5'), 'mapped'),
            (('--at', '2:5', '--function', 'café'), 'mapped'),
            (('--function', 'café'), 'unproved'),
            ((), 'unproved'),
        ):
            result = explain(*args)
            assert result['status'] == status, result
            checks = [site for site in result['sites'] if site['note'].startswith('check: ')]
            assert len(checks) == 1, result
            site = checks[0]
            assert (site['frame'], site['line'], site['column']) == ('café', 2, 5), site
            assert site['diagnostic']['visit']['default'] == 'unproved', site
        assert source.read_text(encoding='utf-8') == text


if __name__ == '__main__':
    tersus = Path(sys.argv[1]).resolve()
    exercise(tersus)
    exercise_unicode_cli(tersus)
