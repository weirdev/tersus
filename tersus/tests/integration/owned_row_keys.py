#!/usr/bin/env python3
"""Check that no emitted ownership row or lowered type names a unit-local `?` unknown.

From tersus/: python3 tests/integration/owned_row_keys.py ./tersus
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


TERSUS = Path(sys.argv[1]).resolve()

WRAP_VARIANT = '''struct Wrap<T> {{ x: T }};
enum E<{param}> {{ A {{ n: Int }}, B {{ x: {field} }} }};

x = E::A {{ n: 7 }};
if x is E::A {{
    v = x as E::A;
    w = Wrap {{ x: v }};
    return w.x.n;
}};
return 0;
'''

NESTED_VARIANT = '''struct Wrap<T> {{ x: T }};
{decl}enum Outer<T> {{ Hold {{ val: T }}, Nil }};
{init}
if x is {variant} {{
    v = x as {variant};
    y = Outer::Hold {{ val: v }};
    if y is Outer::Hold {{
        z = y as Outer::Hold;
        w = Wrap {{ x: z }};
        return {result};
    }};
}};
return 0;
'''

LIFETIME_E = "enum E<'a> { A { n: Int }, B { x: &'a Int } };\n"
TYPE_E = 'enum E<T> { A { n: Int }, B { x: T } };\n'


def nested(decl, init, variant, result):
    return NESTED_VARIANT.format(decl=decl, init=init, variant=variant, result=result)


def deep_wrap(depth):
    lines = ['struct Wrap<T> { x: T };', LIFETIME_E.rstrip('\n'), 'x = E::A { n: 7 };', 'if x is E::A {',
             '    v = x as E::A;', '    w0 = Wrap { x: v };']
    lines += [f'    w{i} = Wrap {{ x: w{i - 1} }};' for i in range(1, depth)]
    lines += ['    return 7;', '};', 'return 0;', '']
    return '\n'.join(lines)


DEEP = 65


# (name, source, no prelude, expected stdout or None, owned key prefix that must also name a lowered makedata)
CASES = [
    ('variant_of_lifetime_generic', WRAP_VARIANT.format(param="'a", field="&'a Int"), True, '7\n', 'Wrap<E<'),
    ('variant_of_type_generic', WRAP_VARIANT.format(param='T', field='T'), True, '7\n', 'Wrap<E<'),
    ('cowstr_variant', '''struct Wrap<T> { x: T };
c = CowStr::Owned { value: String::fromStr("abc") };
if c is CowStr::Owned {
    v = c as CowStr::Owned;
    w = Wrap { x: v };
    return size(&w.x.value.bytes);
};
return 0;
''', False, '3\n', 'Wrap<std$string$string$CowStr<'),
    ('nested_variant_of_lifetime_generic',
     nested(LIFETIME_E, 'x = E::A { n: 7 };', 'E::A', 'w.x.val.n'), True, '7\n', 'Wrap<Outer<E<'),
    ('nested_variant_of_type_generic',
     nested(TYPE_E, 'x = E::A { n: 7 };', 'E::A', 'w.x.val.n'), True, '7\n', 'Wrap<Outer<E<'),
    ('nested_cowstr_variant',
     nested('', 'x = CowStr::Owned { value: String::fromStr("abc") };', 'CowStr::Owned',
            'size(&w.x.val.value.bytes)'), False, '3\n', 'Wrap<Outer<std$string$string$CowStr<'),
    # (the verifier refuses any type this deep, a variant or not, after the frontend has emitted its names)
    ('deep_wrapped_variant', deep_wrap(DEEP), True, None, 'Wrap<' * DEEP + 'E<'),
    ('cowstr_borrowed_or_owned', '''fn label(pkg: &String, hasSub: Bool) -> CowStr from pkg {
    if !hasSub { return CowStr::Borrowed { value: pkg.asStr() }; };
    return CowStr::Owned { value: clone(*pkg) };
};
s = String::fromStr("abc");
b = label(&s, false);
o = label(&s, true);
return b.len() *| 10 +| o.len();
''', False, '33\n', None),
]

OWNED = re.compile(r'^owned "([^"]*)"', re.M)
NAMED = re.compile(r'\b(?:variant|makedata|isvariant|asvariant|readfield) (?:copy \d+ |move \d+ )?"([^"]*)"')
MAKEDATA = re.compile(r'\bmakedata "([^"]*)"')


def check(name, source, no_prelude, expected, match_prefix, tmp):
    case = tmp / name
    dump = case / 'dump'
    dump.mkdir(parents=True)
    src = case / 'main.tersus'
    src.write_text(source)
    argv = [TERSUS]
    if no_prelude:
        argv.append('--no-prelude')
    env = dict(os.environ, TERSUS_DUMP_PASS_DIR=str(dump))
    proc = subprocess.run([*argv, 'run', str(src)], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, timeout=600, env=env)
    if expected is not None:
        assert proc.returncode == 0 and proc.stdout == expected, f'{name}: exit {proc.returncode}\n{proc.stdout}{proc.stderr}'
    owned = 0
    matched = []
    for req in sorted(dump.glob('*.req')):
        text = req.read_text(errors='replace')
        keys = OWNED.findall(text)
        owned += len(keys)
        bad = sorted({k for k in keys if '?' in k})
        assert not bad, f'{name}: {req.name} keys owned rows by unknowns: {bad[:5]}'
        if req.name.endswith('_em_finish-lowered.req'):
            names = sorted({n for n in NAMED.findall(text) if '?' in n})
            assert not names, f'{name}: {req.name} names lowered types by unknowns: {names[:5]}'
            if match_prefix:
                made = set(MAKEDATA.findall(text))
                matched += [k for k in keys if k.startswith(match_prefix) and k in made]
    assert owned > 0, f'{name}: no owned rows were dumped'
    assert match_prefix is None or matched, f'{name}: no owned {match_prefix}... key names a lowered makedata'


def main():
    with tempfile.TemporaryDirectory(prefix='tersus-owned-keys-') as d:
        for case in CASES:
            check(*case, Path(d))
    print('OWNED_ROW_KEYS_OK')


if __name__ == '__main__':
    main()
