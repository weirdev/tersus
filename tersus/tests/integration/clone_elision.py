#!/usr/bin/env python3
import re
import subprocess
import sys
import tempfile
from pathlib import Path


TERSUS = Path(sys.argv[1]).resolve()
CLONE_NAME = '<Payload as std$core$ownership$Clone>::clone'


def tersus(*args):
    proc = subprocess.run([TERSUS, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=90)
    if proc.returncode != 0:
        raise AssertionError(f'{args}: exit {proc.returncode}\n{proc.stderr}')
    return proc.stdout


DEFAULT_ENTRY = '''x = Payload { num: 3 };
y = clone(x);
return y.num;
'''


def program(decls, body, diverges=False, drop='return 0;', entry=DEFAULT_ENTRY):
    mode = '~' if diverges else ''
    return f'''{decls}
struct Payload {{ num: Int }};
impl Drop for Payload {{ fn drop(self: Self) -> Int {{ {drop} }}; }};
impl Clone for Payload {{
    @noinline
    fn clone(self: &Self) -> Self [{{ }}] [{{ affirm return === self; }}] {mode} {{
        {body}
        return Payload {{ num: self.num }};
    }};
}};
{entry}'''


def ir_has_clone(ir, symbol='tersus_main'):
    body = re.search(rf'^define [^\n]*@{re.escape(symbol)}\([^\n]*\n.*?^}}', ir, re.M | re.S)
    assert body, f'missing LLVM body for {symbol}'
    return any('call ' in line and f'@"fn.{CLONE_NAME}"(' in line for line in body[0].splitlines())


def main_mir_has_clone(mir):
    main = re.search(r'^main [^\n]*\n.*?^end$', mir, re.M | re.S)
    assert main, 'missing MIR entry body'
    return f'call const fn "{CLONE_NAME}" ' in main[0]


def main(dir_):
    def source(name, text):
        file = dir_ / f'{name}.tersus'
        file.write_text(text)
        return file

    n = 48
    chain = '\n'.join(f'@noinline\nfn link{i:03d}() -> Int {{ return link{i + 1:03d}(); }};' for i in range(n))
    chain += f'\n@noinline\nfn link{n:03d}() -> Int {{ writeByte(88u8); return 0; }};'
    effect = source('effect', program(chain, 'ignored = link000();'))
    assert tersus('--freestanding-checked', 'run', effect) == 'X3\n', 'long chain lost its write'

    mir = tersus('owned', effect)
    links = re.compile(r'^function "link\d{3}"[^\n]*\n.*?^end\n', re.M | re.S)
    bodies = sorted(links.findall(mir))
    assert len(bodies) == n + 1, 'unexpected helper count'
    for label, order in [('caller-first', bodies), ('callee-first', reversed(bodies))]:
        replacements = iter(order)
        ordered = links.sub(lambda _: next(replacements), mir)
        req = dir_ / f'{label}.req'
        req.write_text('pass optimize\n' + ordered)
        optimized = tersus('replay-pass', 'em', req, '-o', '-')
        assert main_mir_has_clone(optimized), f'{label}: long chain Clone disappeared'
        req.write_text('pass verify\n' + optimized)
        tersus('replay-pass', 'em', req)

    loop = source('loop', program(
        '@noinline\nfn spin(n: Int) -> Int ~ { while n > 0 ~ { }; return 0; };',
        'ignored = spin(self.num);', True,
    ))
    recursive = source('recursive', program(
        '@noinline\nfn spin() -> Int ~ { return spin(); };', 'ignored = spin();', True,
    ))
    drop = source('drop', program(
        '@noinline\nfn boom(n: Int) -> Int { return intrinsic::trap(n); };',
        '', drop='return boom(self.num);',
    ))
    indirect = source('indirect', program(
        '@noinline\nfn leaf() -> Int { return 0; };\n'
        '@noinline\nfn invoke(f: fn() -> Int) -> Int { return f(); };', 'ignored = invoke(leaf);',
    ))
    for case in (loop, recursive, drop, indirect):
        assert ir_has_clone(tersus('llvm', case)), f'{case.name}: Clone disappeared'

    noisy_drop = source('noisy_drop', program('''struct Guard { num: Int };
impl Drop for Guard {
    fn drop(self: Self) -> Int { writeByte(88u8); return 0; };
};
@noinline
fn withGuard() -> Int { guard = Guard { num: 0 }; return 0; };''', 'ignored = withGuard();'))
    assert tersus('--freestanding-checked', 'run', noisy_drop) == 'X3\n', 'Clone skipped a nested destructor'

    pure = source('pure', program(
        '@noinline\nfn leaf() -> Int { return 0; };\n'
        '@noinline\nfn left() -> Int { return leaf(); };\n'
        '@noinline\nfn right() -> Int { return leaf(); };',
        'a = left(); b = right(); c = left();',
    ))
    assert main_mir_has_clone(tersus('owned', pure)), 'positive fixture did not contain a Clone'
    assert not ir_has_clone(tersus('llvm', pure)), 'safe Clone was not elided'
    assert tersus('--freestanding-checked', 'run', pure) == '3\n'

    # The source is read again after this Clone, so moving it would be wrong.
    peek = source('peek', program('', '', entry='''x = Payload { num: 3 };
y = clone(x);
return x.num + y.num;
'''))
    assert main_mir_has_clone(tersus('owned', peek)), 'peek fixture did not contain a Clone'
    assert not ir_has_clone(tersus('llvm', peek)), 'safe read-only Clone was not elided'
    assert tersus('--freestanding-checked', 'run', peek) == '6\n'

    # A return slot cannot become a Peek.
    move = source('move', program('', '', entry='''@noinline
fn returnClone() -> Payload { x = Payload { num: 3 }; return clone(x); };
return returnClone().num;
'''))
    mir = tersus('owned', move)
    caller = re.search(r'^function "returnClone"[^\n]*\n.*?^end$', mir, re.M | re.S)
    assert caller and f'call const fn "{CLONE_NAME}" ' in caller[0], 'move fixture did not contain a Clone'
    move_ir = tersus('llvm', move)
    assert not ir_has_clone(move_ir, '"fn.returnClone"'), 'safe return-slot Clone was not elided'
    assert not re.search(r'^define [^\n]*@[^\n]*clone\.', move_ir, re.M), 'unexpected structural clone.* helper in emitted LLVM IR'

    # M3 No Implicit Clones: consuming a Drop value twice without explicit clone(...) must fail closed.
    bad_dup = source('bad_dup', program('', '', entry='''@noinline
fn take(p: Payload) -> Int { return p.num; };
x = Payload { num: 3 };
a = take(x);
b = take(x);
return a + b;
'''))
    proc = subprocess.run([TERSUS, 'check', bad_dup], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=90)
    assert proc.returncode != 0, 'implicit duplicate move of Payload was unexpectedly accepted'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='tersus-clone-elision-') as tmp:
        main(Path(tmp))
    print('Clone elision regressions passed')
