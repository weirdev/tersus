"""Check the producer on the same unstripped units sent to finish-lowered."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


PROVIDERS = '''
import std::core::ownership { Clone, Copy };
import std::core::types { List };
struct Cell<T> { value: T, link: &mut T };
fn project<T>(c: &mut Cell<T>) -> &mut T from c { return &mut (*c).value; };
fn stored<T>(c: &mut Cell<T>) -> &mut T from c { return &mut *(*c).link; };
fn second<T>(a: &mut T, c: &mut Cell<T>) -> &mut T from c { return &mut (*c).value; };
fn ident<T>(x: &mut T) -> &mut T from x { return &mut *x; };
fn via(x: &mut Int) -> &mut Int from x { return ident(&mut *x); };
fn again(x: &mut Int) -> &mut Int from x { return via(&mut *x); };
fn latter(x: &mut Int, y: &mut Int) -> &mut Int from y { return &mut *y; };
fn ordered(x: &mut Int, y: &mut Int) -> &mut Int from x { return latter(&mut *y, &mut *x); };
fn reborrow(c: &mut Cell<Int>) -> &mut Int from c { r = &mut (*c).value; return &mut *r; };
fn twin(c: &mut Cell<Int>) -> &mut Int from c { return &mut (*c).value; };
fn stable(c: &mut Cell<Int>, b: Bool) -> &mut Int from c ~ {
    r = &mut (*c).value; while b ~ { r = &mut (*c).value; }; return r;
};
fn loaded(c: &mut Cell<Int>) -> &mut Int from c { return via(&mut *(*c).link); };
fn arms(c: &mut Cell<Int>, b: Bool) -> &mut Int from c {
    if b { return &mut (*c).value; }; return &mut *(*c).link;
};
fn join(c: &mut Cell<Int>, b: Bool) -> &mut Int from c {
    r = if b { &mut (*c).value } else { &mut *(*c).link }; return r;
};
fn reverse(c: &mut Cell<Int>, b: Bool) -> &mut Int from c {
    r = if b { &mut *(*c).link } else { &mut (*c).value }; return r;
};
fn back(c: &mut Cell<Int>, b: Bool) -> &mut Int from c ~ {
    r = &mut (*c).value; while b ~ { r = &mut *(*c).link; }; return r;
};
struct Shared<T> { v: &T };
fn shared(s: &mut Shared<Int>) -> &Int from s { return &*(*s).v; };
struct View<'a> { v: &'a Int };
struct Pair<'a, 'b> { left: View<'a>, right: View<'b> };
fn same<'a>(p: &mut Pair<'a, 'a>) -> &mut View<'a> from p { return &mut (*p).right; };
fn different<'a, 'b>(p: &mut Pair<'a, 'b>) -> &mut View<'b> from p { return &mut (*p).right; };
fn relay<'x, 'y>(p: &mut Pair<'x, 'x>) -> &mut View<'x> from p { return same(&mut *p); };
trait Access { fn slot(self: &mut Self) -> &mut Int from self; };
struct Good { value: Int };
impl Access for Good { fn slot(self: &mut Self) -> &mut Int from self { return &mut (*self).value; }; };
fn bound<T: Access>(c: &mut T) -> &mut Int from c { return c.slot(); };
struct Stats { min: Int, max: Int };
impl Clone for Stats { };
impl Copy for Stats { };
struct Holder { r: &mut Int };
enum Mode { Low { n: Int }, High };
fn moded(s: &mut Stats, m: &Mode) -> &mut Int from s {
    match m { Mode::Low { n: n } => { return &mut (*s).min; }, Mode::High => { return &mut (*s).max; }, };
};
fn take(x: &mut Int, on: Bool) -> &mut Int from x { return &mut *x; };
fn flag(x: &mut Int) -> &mut Int from x { return take(&mut *x, true); };
fn keep<T>(x: &mut Int, t: T) -> &mut Int from x { return &mut *x; };
fn copied(s: &mut Stats, o: &Stats) -> &mut Int from s { return keep(&mut (*s).min, *o); };
fn pack(x: &mut Int, y: &mut Int) -> &mut Int from x { h = Holder { r: &mut *y }; return keep(&mut *x, h); };
struct Own<T> { value: T };
fn front<T>(c: &mut Own<T>, a: &mut T) -> &mut T from c { return &mut (*c).value; };
fn lead(c: &mut Own<Int>, a: &mut Int) -> &mut Int from c { return front(&mut *c, &mut *a); };
fn whole(xs: &mut List<Int>, i: Int) -> &mut Int from xs [{ affirm i >= 0; affirm i < size(xs); }] [{}] { return &mut get(*xs, i); };
struct Bag { items: List<Int> };
fn inside(b: &mut Bag, i: Int) -> &mut Int from b [{ affirm i >= 0; affirm i < size((*b).items); }] [{}] { return &mut get((*b).items, i); };
'''
STORED_IMPL = '''
struct Bad { link: &mut Int };
impl Access for Bad { fn slot(self: &mut Self) -> &mut Int from self { return &mut *(*self).link; }; };
'''


def capture(compiler, directory, source, name):
    directory.mkdir()
    # Only the text worker writes the input file. The readback build inherits the lane's worker mode.
    env = dict(os.environ, TERSUS_INPROC_WORKERS='0', TERSUS_DUMP_PASS_DIR=str(directory),
               TERSUS_NO_STD_CACHE='1', TERSUS_FINISH_WORKERS='1')
    result = subprocess.run([compiler, '--no-prelude', 'check', '-'], input=source + 'return 0;\n',
                            env=env, text=True, stdout=subprocess.PIPE, check=True)
    assert result.stdout.strip() == 'OK', result.stdout
    for request in directory.glob('*_em_finish-lowered.req'):
        mir = request.read_text().split('\n', 2)[2]
        if f'\nfunction "{name}" ' in mir:
            return mir
    raise AssertionError(f'no provider for {name}')


def edit(mir, name, *pairs):
    """Rewrite one function; each `before` must occur exactly once in it."""
    start = mir.index(f'\nfunction "{name}" ')
    end = mir.index('\nend\n', start)
    text = mir[start:end]
    for before, after in pairs:
        assert text.count(before) == 1, (name, before, text.count(before))
        text = text.replace(before, after)
    return mir[:start] + text + mir[end:]


def body(mir, name, types, rows, *pairs):
    """Replace a function's blocks. `types` declares temporaries, or a `match` local, numbered from 20."""
    start = mir.index(f'\nfunction "{name}" ')
    old = mir[mir.index('\nblock 0\n', start):mir.index('\nend\n', start)]
    new = ''.join(f'\nlocal {20 + i} {ty if ty.startswith("match ") else "temp none " + ty}' for i, ty in enumerate(types))
    return edit(mir, name, (old, new + '\nblock 0\nghost position none 0 1 1\n' + '\n'.join(rows)), *pairs)


def main(tmp):
    compiler = Path(sys.argv[1]).resolve()
    probe = tmp / 'readback'
    subprocess.run([compiler, '-O1', '--package-root', f'data={Path.cwd() / "lib/data"}',
                    '--package-root', f'mir={Path.cwd() / "lib/mir"}', '--freestanding-checked',
                    'build', Path(__file__).with_suffix('.tersus'), '-o', probe], check=True)
    wrong, checked = [], 0

    def check(label, mir, expected):
        nonlocal checked
        path = tmp / 'unit.mir'
        path.write_text(mir)
        out = subprocess.check_output([probe, path, *expected], text=True).splitlines()
        assert len(out) == len(expected), out
        for line, (name, value) in zip(out, expected.items()):
            checked += 1
            ok = line == f'{name}: {value}'
            print(f'{"ok  " if ok else "FAIL"} {label}: {line}', flush=True)
            if not ok:
                wrong.append(f'{label}: {line}, expected {value}')

    def unknown(label, mir, *names):
        check(label, mir, dict.fromkeys(names, 'Unknown'))

    value = '<std$map$map$HashMap>::valueMutAt'
    std = capture(compiler, tmp / 'std', 'import std::map::map { HashMap };\n', value)
    check('real std map', std, {value: 'OwnStorage(self, exclusive, mutref param "V" type)'})
    unknown('one visible impl', capture(compiler, tmp / 'one', PROVIDERS, 'bound'), 'bound')
    mir = capture(compiler, tmp / 'two', PROVIDERS + STORED_IMPL, 'bound')

    def own(formal, result='int'):
        return f'OwnStorage({formal}, exclusive, mutref {result})'

    def view(lifetime):
        return f'named "View" 1 lifetime lparam "{lifetime}"'

    check('source', mir, {
        'project': own('c', 'param "T" type'), 'second': own('c', 'param "T" type'), 'via': own('x'), 'again': own('x'),
        'reborrow': own('c'), 'twin': own('c'), 'stable': own('c'), 'latter': own('y'), 'ordered': own('x'),
        'same': own('p', view("'a")), 'different': own('p', view("'b")), 'relay': own('p', view("'x")),
        '<Good as Access>::slot': own('self'),
        'flag': own('x'), 'moded': own('s'), 'copied': own('s'), 'pack': own('x'), 'lead': own('c'), 'whole': own('xs'), 'inside': own('b'),
    })
    unknown('source', mir, 'stored', 'shared', 'loaded', 'arms', 'join', 'reverse', 'back', 'bound',
            '<Bad as Access>::slot', 'Access for $Self::slot')

    # Mutate the producer input, not the move checker. Source checking rejects many
    # of these bodies first. Each control changes one thing its passing twin has.
    cell, field = 'named "Cell" 1 type int', 'field "Cell<Int>" "value"'
    load = ['assign 20 deref copy 1', 'assign 21 readfield copy 20 "Cell<Int>" "link"']

    # Which providers a call may use.
    direct, explicit = 'call const fn "ident"', 'call const fn "ident[ int]"'
    check('explicit instance', edit(mir, 'via', (direct, explicit)), {'via': own('x')})
    swapped = mir.replace('"ident" 1 type int', '"ident" 1 type bool')
    assert swapped != mir
    unknown('instance argument', edit(swapped, 'via', (direct, explicit)), 'via')
    unknown('absent target', edit(mir, 'via', (direct, 'call const fn "absent"')), 'via')
    unknown('cycle', edit(mir, 'via', (direct, 'call const fn "again"')), 'via', 'again')
    unknown('external', edit(mir, 'project', ('extern none', 'extern some "foreign"')), 'project')
    unknown('dispatch', edit(mir, 'project', ('attrs 0 def', 'attrs 0 dispatch 1 "twin" def')), 'project')
    stubbed = re.sub(r'\nstubs (\d+)', lambda m: f'\nstubs {int(m[1]) + 1} "ident"', mir)
    unknown('stub', stubbed, 'ident', 'via', 'again')

    # The selected argument keeps its proof in each of these; another argument is wrong.
    unknown('shared reference in an exclusive slot',
            edit(mir, 'ordered', ('local 3 temp none mutref', 'local 3 temp none ref'), ('assign 3 borrowmut', 'assign 3 borrow')), 'ordered')
    unknown('other argument type', edit(mir, 'lead', ('local 2 user some "a" int', 'local 2 user some "a" bool'),
                                        ('local 4 temp none mutref int', 'local 4 temp none mutref bool')), 'lead')
    unknown('literal of another type', edit(mir, 'flag', ('const bool true', 'const int 1')), 'flag')
    equal = '''lifetime lparam "'x" lifetime lparam "'x"'''
    assert mir.count(equal) == 2  # actual and reborrow, both still well-typed
    unknown('repeated lifetime', mir.replace(equal, '''lifetime lparam "'x" lifetime lparam "'y"'''), 'relay')

    # Header IDs and spec names must describe the same formals.
    shared = (' mutborrowed 1 1', ' mutborrowed 0'), ('mutparams 1 "c"', 'mutparams 0')
    unknown('consistently shared formal', edit(mir, 'project', *shared), 'project')
    unknown('header without mode', edit(mir, 'project', shared[0]), 'project')
    unknown('spec without mode', edit(mir, 'project', shared[1]), 'project')
    unknown('spec without source', edit(mir, 'project', ('from 1 "c"', 'from 0')), 'project')
    unknown('header without source', edit(mir, 'project', (' from 1 1', ' from 0')), 'project')
    unknown('spec names another source', edit(mir, 'latter', ('from 1 "y"', 'from 1 "x"')), 'latter')
    unknown('spec names another mode', edit(mir, 'copied', ('mutparams 1 "s"', 'mutparams 1 "o"')), 'copied')
    unknown('repeated borrowed ID', edit(mir, 'project', (' borrowed 1 1', ' borrowed 2 1 1')), 'project')
    unknown('repeated source ID', edit(mir, 'project', (' from 1 1', ' from 2 1 1'), ('from 1 "c"', 'from 2 "c" "c"')), 'project')
    unknown('mode of a non-formal', edit(mir, 'project', (' mutborrowed 1 1', ' mutborrowed 2 1 0'),
                                         ('mutparams 1 "c"', 'mutparams 2 "c" ""')), 'project')
    unknown('two formals with one name', edit(mir, 'latter', ('user some "x"', 'user some "y"'), ('mutparams 2 "x"', 'mutparams 2 "y"')), 'latter')
    unknown('through source of a mutable result', edit(mir, 'project', (' from 1 1', ' from 1 1 fromthrough 1 1'),
                                                       ('from 1 "c"', 'from 1 "c" fromthrough 1 "c"')), 'project')

    # Original type evidence.
    unknown('wrong lifetime, same erased field', edit(mir, 'different', ('"right"', '"left"')), 'different')
    pair = '''named "Pair" 2 lifetime lparam "'a" lifetime lparam "'a"'''
    unknown('missing lifetime arguments', edit(mir, 'same', (pair, 'named "Pair" 0')), 'same')

    def returning(unit, formal, step, ty):
        places = 'returns some mutref ', 'return none mutref '
        return body(unit, 'same', [], [f'assign 0 borrowmut 1 1 {step}', 'return'],
                    (pair, formal), *((place + view("'a"), place + ty) for place in places))

    check('rebuilt body', returning(mir, pair, 'field "Pair" "right"', view("'a")), {'same': own('p', view("'a"))})
    scoped = 'lifetime lscoped'
    unknown('erased lifetime on both sides',
            returning(mir, f'named "Pair" 2 {scoped} {scoped}', 'field "Pair" "right"', f'named "View" 1 {scoped}'), 'same')
    # Completion builds the Cell<Int> layout from a later structured use.
    arms = [f'assign 0 borrowmut 1 1 {field}', 'return']
    check('structured instance', body(mir, 'arms', [], arms), {'arms': own('c')})
    erased = body(mir, 'arms', [], arms, ('"c" ' + cell, '"c" named "Cell<Int>" 0'))
    unknown('erased instance layout', erased, 'arms')
    package = re.search(r'\nlocal 1 user some "xs" (.*)', mir).group(1)
    unknown('erased package instance',
            edit(mir, 'copied', ('"o" named "Stats" 0', '"o" named "std$core$types$List<Int, ctx>" 0')), 'copied')
    check('structured package instance',
          edit(mir, 'latter', ('"x" int', '"x" ' + package.replace('rparam "ctx"', 'rsys'))), {'latter': own('y')})
    gone = erased.replace('struct "Cell" "Cell"', 'struct "Gone" "Gone"')
    assert gone != erased
    unknown('erased instance, no generic definition', gone, 'arms')
    gone = mir.replace('struct "Good" "Good"', 'struct "Gone" "Gone"')
    assert gone != mir
    unknown('type without a definition', gone, '<Good as Access>::slot')
    # Substitution under forall drops the lifetime, so an erased result would match.
    nested = mir.replace('''1 "v" lref "'a" int''', '''1 "v" forall 0 1 "U" fn 0 lref "'a" int''')
    assert nested != mir
    unknown('forall field', returning(nested, view("'a"), 'field "View" "v"', 'forall 0 1 "U" fn 0 ref int'), 'same')
    items = re.search(r'generic "Bag" .*', mir).group()
    for label, arguments in (('unresolved list region', '2 type int region rvar 7'), ('erased list region', '2 type int region rkind "Arena"'),
                             ('incomplete list arguments', '1 type int')):
        bad = items.replace('2 type int region rparam "$r"', arguments)
        assert bad != items
        unknown(label, mir.replace(items, bad), 'inside')
    unknown('index of another generic', body(mir, 'twin', [], ['assign 0 borrowmut 1 1 index const int 0', 'return']), 'twin')

    # Owned element against a stored reference. Source cannot spell List<&mut Int>.
    plain = 'type int region', 'type mutref int region'
    slot = [(place + 'mutref int', place + 'mutref mutref int') for place in ('returns some ', 'return none ')]
    check('owned element that is a reference', edit(mir, 'whole', plain, *slot), {'whole': own('xs', 'mutref int')})
    element = ['assign 20 borrowmut 1 1 index const int 0', 'assign 21 deref copy 20', 'assign 0 borrowmut 21 0', 'return']
    unknown('reference loaded from an element', body(mir, 'whole', ['mutref mutref int', 'mutref int'], element, plain), 'whole')
    unknown('reference loaded from a field', body(mir, 'twin', ['mutref mutref int'], [
        'assign 20 borrowmut 1 1 field "Cell<Int>" "link"', 'assign 0 deref copy 20', 'return']), 'twin')
    unknown('peek', edit(mir, 'reborrow', ('assign 2 borrowmut', 'peek 2 borrowmut')), 'reborrow')

    # Writes the analysis does not model.
    head = 'assign 0 borrowmut 1 1 index const int 0'
    swap = 'assign 21 listop swapRef 2 copy 1 move 20'
    check('read-only intrinsic', body(mir, 'whole', ['int'], [head, 'assign 20 listop satAdd 2 const int 1 const int 2', 'return']),
          {'whole': own('xs')})
    for label, rows in (('replaced referent', [swap]),
                        ('replaced through a reborrow', ['assign 22 borrowmut 1 0', swap.replace('copy 1', 'copy 22')]),
                        ('assigned referent', ['assignref 1 0 use copy 20']),
                        ('raw store', ['assign 23 listop rawStoreInt 2 const int 0 const int 0'])):
        unknown(label, body(mir, 'whole', [package, package, 'mutref ' + package, 'int'], [head, *rows, 'return']), 'whole')
    check('unreachable write', body(mir, 'whole', [package, package], [head, 'return', 'block 1', swap, 'return']), {'whole': own('xs')})

    # Moves. Lending a reference to a call keeps it; taking it does not.
    def project(local):
        return f'assign {local} borrowmut 1 1 {field}'

    check('moved reference keeps its origin',
          body(mir, 'twin', ['mutref int'], [project(20), 'assign 0 use move 20', 'return']), {'twin': own('c')})
    for label, ty, take in (
        ('moved result', 'mutref int', 'use move 0'),
        ('consumed result', 'mutref int', 'use copy 0'),
        ('result moved into a tuple', 'tuple 1 mutref int', 'maketuple 1 copy 0'),
        ('result moved into a struct', 'named "Holder" 0', 'makedata "Holder" 1 "r" copy 0'),
        ('formal moved', cell, 'use copy 1'),
        ('field taken', 'mutref int', 'takefield 1 "Cell<Int>" "link"'),
        ('tuple part taken', 'int', 'taketupleindex 1 0'),
    ):
        unknown(label, body(mir, 'twin', [ty], [project(0), f'assign 20 {take}', 'return']), 'twin')
    unknown('reference used after a move', body(mir, 'twin', ['mutref int', 'mutref int'], [
        project(20), 'assign 21 use copy 20', 'assign 0 use copy 20', 'return']), 'twin')
    for label, call, want in (('lent argument', '"take" 2 copy 20 const bool true', own('x')),
                              ('by-value argument', '"keep" 2 copy 21 copy 20', 'Unknown'),
                              ('moved lent argument', '"take" 2 move 20 const bool true', 'Unknown')):
        check(label, body(mir, 'pack', ['mutref int'] * 3, [
            'assign 20 borrowmut 1 0', 'assign 21 borrowmut 1 0', f'call const fn {call} 22 1',
            'block 1', 'assign 0 use copy 20', 'return']), {'pack': want})
    check('field read through a reference', body(mir, 'twin', [cell, 'int', 'int'], [
        project(0), load[0], 'assign 21 readfield copy 20 "Cell<Int>" "value"', 'assign 22 use copy 21', 'return']), {'twin': own('c')})
    unknown('referent moved out', body(mir, 'twin', [cell, cell], [project(0), load[0], 'assign 21 use copy 20', 'return']), 'twin')
    unknown('referent moved out of a match', body(mir, 'twin', ['match some "$match" ' + cell, cell], [
        project(0), 'assign 20 use copy 1', 'assign 21 use copy 20', 'return']), 'twin')
    unknown('part of the referent moved out', body(mir, 'twin', [cell, 'mutref int', 'mutref int'], [
        project(0), *load, 'assign 22 use copy 21', 'return']), 'twin')

    # Control flow. Both predecessor orders, then returns and loop edges.
    for yes, no in (1, 2), (2, 1):
        unknown('referent moved after a join', body(mir, 'arms', [cell, cell], [
            project(0), f'switch copy 2 {yes} {no}', 'block 1', load[0], 'goto 3', 'block 2', 'goto 3',
            'block 3', 'assign 21 use copy 20', 'return']), 'arms')
    bad = ['block 1', *load, 'assign 0 borrowmut 21 0', 'return']
    check('unreachable bad return', body(mir, 'arms', [cell, 'mutref int'], [project(0), 'return', *bad]), {'arms': own('c')})
    unknown('reachable bad return', body(mir, 'arms', [cell, 'mutref int'], [
        project(0), 'switch copy 2 1 2', *bad, 'block 2', 'return']), 'arms')
    unknown('reachable empty return', body(mir, 'arms', [], [
        'switch copy 2 1 2', 'block 1', project(0), 'return', 'block 2', 'return']), 'arms')
    for label, rows, want in (('loop call keeps the source', [project(22)], own('c')),
                              ('loop call overwrites with a stored reference', [*load, 'assign 22 borrowmut 21 0'], 'Unknown')):
        check(label, body(mir, 'arms', [cell, 'mutref int', 'mutref int', 'mutref int'], [
            project(23), 'goto 1', 'block 1', 'switch copy 2 2 4', 'block 2', *rows,
            'call const fn "via" 1 copy 22 23 3', 'block 3', 'goto 1', 'block 4', 'assign 0 use copy 23', 'return']), {'arms': want})

    # Same receiver and result on the direct edge, a known alias, two owned
    # targets, and a join containing a stored-reference target.
    types = ['mutref ' + cell, f'fn 1 mutref {cell} mutref int']
    arg, tail = 'assign 20 borrowmut 1 0', [' 1 copy 20 0 9', 'block 9', 'return']
    alias = 'assign 21 use const fn "twin"'
    check('direct call', body(mir, 'arms', types, [arg, 'call const fn "twin"' + tail[0], *tail[1:]]), {'arms': own('c')})
    unknown('known alias', body(mir, 'arms', types, [arg, alias, 'call copy 21' + tail[0], *tail[1:]]), 'arms')
    for other in 'reborrow', 'loaded':
        unknown(f'joined targets with {other}', body(mir, 'arms', types, [
            arg, 'switch copy 2 1 2', 'block 1', alias, 'goto 3', 'block 2', f'assign 21 use const fn "{other}"', 'goto 3',
            'block 3', 'call copy 21' + tail[0], *tail[1:]]), 'arms')

    print(f'{checked - len(wrong)}/{checked} summaries as expected')
    assert not wrong, '\n'.join(['unexpected summaries:', *wrong])


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='direct-provenance-') as root:
        main(Path(root))
