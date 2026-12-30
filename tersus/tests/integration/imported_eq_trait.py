#!/usr/bin/env python3
"""An Addr meets the Eq trait of an imported package only when the package's functions for its laws can stand for them."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LAW = 'ghost fn addrEqSym<T>(a: &Addr<T>, b: &Addr<T>) -> Int [{ affirm *a = *b; }]'
PACKAGE = '''@lang("eq")
trait Same {
    fn eq(self: &Self, other: &Self) -> Bool [{}] [{}];
    ghost fn eqSym(self: &Self, other: &Self) -> Int [{ affirm *self = *other; }] [{ affirm *other = *self; }];
};
''' + LAW + ''' [{ affirm *b = *a; }] { return 0; };
'''
PROGRAM = '''import foo::eq::eq { Same };
fn f<T: Same>(a: &T, b: &T) -> Int [{ affirm *a = *b; }] [{ affirm *b = *a; }] { ghost d = Same::eqSym(a, b); return 7; };
let p: Addr<Int> = Addr::null();
return f(&p, &p);
'''


def run(compiler, tmp, package):
    foo = tmp / 'foo'
    (foo / 'eq').mkdir(parents=True, exist_ok=True)
    (foo / 'package.tersus').write_text('noPrelude = true;\n')
    (foo / 'eq' / 'eq.tersus').write_text(package)
    (tmp / 'main.tersus').write_text(PROGRAM)
    return subprocess.run([compiler, '--no-prelude', '--package-root', f'foo={foo}', 'run', tmp / 'main.tersus'],
                          cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main(compiler, tmp):
    good = run(compiler, tmp, PACKAGE)
    assert good.returncode == 0 and good.stdout == '7\n', good
    # It needs more than the law does, or it is run and not erased.
    for law in (LAW.replace('*a = *b', '*a === *b'), LAW.replace('ghost ', '')):
        bad = run(compiler, tmp, PACKAGE.replace(LAW, law))
        assert bad.returncode != 0 and 'Addr<Int> does not' in bad.stdout, bad


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='tersus-imported-eq-') as name:
        main(Path(sys.argv[1]).resolve(), Path(name))
    print('imported-eq-trait: OK')
