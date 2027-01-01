#!/usr/bin/env python3
"""Synchronization trust and static cost ledger. Bootstrap profiling is opt-in."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
from pprint import pformat

ROOT = Path(__file__).resolve().parents[2]
UNITS = ("compiler", "frontend", "emitter")
IR = (*UNITS, "tersus")
DRIVER = "alloc_workload"
CORPUS = "corpus_workload"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


PRINT_TABLES = False


# All six controls and the indirect injection share one validated compilation.
# The raw lock token paths preserve contention, parking and wakeup code.
FIXTURE = '''import std::sync::locks { Mutex, RwLock, unlockMutex, unlockRead, unlockWrite };
import std::arc { Arc };
import std::atomic { AtomicInt, Ordering };
fn controlMutex(m: &Mutex<Int>) -> Int ~ { return unlockMutex(m.rawLock()); };
fn controlRead(r: &RwLock<Int>) -> Int ~ { return unlockRead(r.rawReadLock()); };
fn controlWrite(r: &RwLock<Int>) -> Int ~ { return unlockWrite(r.rawWriteLock()); };
fn controlClone(p: Int) -> Int { return intrinsic::atomicRmw64(p, 1, 1, 0); };
fn controlDrop(p: Int) -> Int {
    old = intrinsic::atomicRmw64(p, 2, 1, 2);
    if old = 1 { d = intrinsic::atomicFence(1); };
    return old;
};
fn controlUpgrade(p: Int) -> Int {
    n = intrinsic::atomicLoad64(p, 1);
    if n = 0 { return 0; };
    return intrinsic::atomicCmpXchg64(p, n, n +% 1, 1, 1);
};
fn authority(p: Int) -> Int { return intrinsic::atomicLoad64(p, 1); };
fn relay(p: Int) -> Int { return authority(p); };
fn clean(p: Int) -> Int { return relay(p); };
fn installed(a: &AtomicInt) -> Int { return a.load(Ordering::Acquire); };
m = Mutex::new(0);
x = m.withLock(fn(v: &mut Int) -> Int => *v);
r = RwLock::new(0);
y = r.withRead(fn(v: &Int) -> Int => *v);
z = r.withWrite(fn(v: &mut Int) -> Int => *v);
a = Arc::new(0);
b = a.clone();
w = b.downgrade();
u = w.upgrade();
if !(u is Option::Some) { return 1; };
count = AtomicInt::new(1);
p = count.rawAddr();
if clean(p) != installed(&count) || controlClone(p) != 1 || controlDrop(p) != 2 { return 2; };
if controlUpgrade(p) != 1 || controlDrop(p) != 2 || controlDrop(p) != 1 { return 3; };
if controlUpgrade(p) != 0 { return 4; };
return x +% y +% z +% *b +% controlMutex(&m) +% controlRead(&r) +% controlWrite(&r);
'''


def reachable(edges, root):
    seen = set()
    todo = [root]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges.get(name, ()))
    return seen


LOCK = "std$sync$locks$"
ARC = "std$arc$arc$"
TARGETS = {
    f"<{LOCK}Mutex>::withLock": "controlMutex",
    f"<{LOCK}RwLock>::withRead": "controlRead",
    f"<{LOCK}RwLock>::withWrite": "controlWrite",
    f"<{ARC}Arc>::clone": "controlClone",
    f"<{ARC}Arc as std$core$ownership$Drop>::drop": "controlDrop",
    f"<{ARC}Weak>::upgrade": "controlUpgrade",
}
OPCODES = ("atomicrmw", "cmpxchg", "load atomic", "store atomic", "fence", "alloc", "call")


def llvm_name(name):
    # Closure numbers depend on every closure the whole program declares before this one.
    return re.sub(r'\$closure\$\d+', '$closure', name.strip('"'))


def flatten(table):
    return {(control, side, name): sites for control, pair in table.items()
            for side, rows in zip(('target', 'control'), pair) for name, sites in rows.items()}


def report_diff(what, actual, expected, review=False):
    """Exact per-body identity: a renamed, added, removed or recounted body fails."""
    problems = []
    for key in sorted(actual.keys() | expected.keys(), key=repr):
        if key not in expected:
            problems.append(f'  new {what} {key}: {actual[key]}')
        elif key not in actual:
            problems.append(f'  missing {what} {key}: {expected[key]}')
        elif actual[key] != expected[key]:
            problems.append(f'  changed {what} {key}: {expected[key]} -> {actual[key]}')
    if problems and review:
        print(f'{what} identities differ from the table:\n' + '\n'.join(problems))
        return
    require(not problems, f'{what} identities changed; review each and update the table:\n' + '\n'.join(problems))


def check_identity_gate():
    # An equal-count substitution (one trusted body's operations moved to another body) and a
    # recount inside one body must both fail, though every aggregate total stays the same.
    table = {'a': {'rawLoadInt': 1}, 'b': {'atomicLoad64': 1}}
    for swapped in ({'a': {'atomicLoad64': 1}, 'b': {'rawLoadInt': 1}},
                    {'a': {'rawLoadInt': 1}, 'c': {'atomicLoad64': 1}}):
        require(sum(map(Counter, swapped.values()), Counter()) == sum(map(Counter, table.values()), Counter()),
                'identity self-check is not an equal-count substitution')
        try:
            report_diff('self-check body', swapped, table)
        except SystemExit:
            continue
        raise SystemExit('the per-body identity gate accepted an equal-count substitution')


def runtime(ir):
    # Quoted symbols contain spaces, punctuation and instantiated type arguments.
    symbol = r'@("[^"]+"|[\w.$]+)\('
    functions = re.findall(r'^define [^@\n]*' + symbol + r'[^\n]*\n(.*?)^}', ir, re.M | re.S)
    edges, costs = defaultdict(set), {}
    for name, body in functions:
        counts = Counter()
        for op, args in re.findall(r'^\s*(?:%[\w.]+ = )?(atomicrmw|cmpxchg|load atomic|store atomic|fence|call)\b(.*)$', body, re.M):
            counts[op] += 1
            if op == 'call':
                callee = re.search(symbol, args)
                if callee:
                    dest = callee[1]
                    edges[name].add(dest)
                    if dest in ('tersus_addr_alloc', 'tersus_addr_resize', 'tersus_box_new', 'malloc', 'realloc'):
                        counts['alloc'] += 1
                else:
                    require(' asm ' in args, f'unresolved indirect LLVM call in {name}: {args}')
        costs[name] = counts

    def total(root):
        require(root in costs, f'missing LLVM root {root}')
        counts = Counter()
        for fn in reachable(edges, root):
            require(fn in costs or not fn.startswith(('"fn.', '"drop.')), f'missing helper {fn}')
            counts.update(costs.get(fn, {}))
        return tuple(counts[k] for k in OPCODES)

    def bodies(root):
        # Each reachable body with a synchronizing or allocating site, by name, so that
        # swapping one helper for another with the same counts still changes the ledger.
        out = {}
        for fn in sorted(reachable(edges, root)):
            ops = costs.get(fn, Counter())
            sites = tuple(ops[k] for k in OPCODES[:-1])
            if any(sites):
                name = llvm_name(fn)
                require(name not in out, f'two LLVM bodies normalize to {name}')
                out[name] = sites
        return out

    print('Static LLVM sites, unique reachable bodies:', ' / '.join(OPCODES))
    result = {}
    identity = {}
    for method, control in TARGETS.items():
        roots = [n for n in costs if re.fullmatch(r'"fn\.' + re.escape(method) + r'(?:<Int>|\[Int, \$closure\$\d+, Int\])"', n)]
        require(len(roots) == 1, f'expected one {method}, found {roots}')
        current, target = total(roots[0]), total(f'"fn.{control}"')
        print(f'{method}: {current} vs {target}')
        result[control] = (current, target)
        identity[control] = (bodies(roots[0]), bodies(f'"fn.{control}"'))
    if PRINT_TABLES:
        print('RUNTIME_BODIES = ' + pformat(identity, width=120, sort_dicts=True))
    report_diff('runtime body', flatten(identity), flatten(RUNTIME_BODIES), review=PRINT_TABLES)
    require(result == {
        'controlMutex': ((3, 3, 4, 0, 0, 0, 42), (3, 2, 3, 0, 0, 0, 25)),
        'controlRead': ((1, 2, 4, 0, 0, 0, 50), (1, 1, 3, 0, 0, 0, 25)),
        'controlWrite': ((0, 4, 4, 1, 0, 0, 51), (0, 3, 3, 1, 0, 0, 24)),
        'controlClone': ((0, 1, 1, 0, 0, 0, 13), (1, 0, 0, 0, 0, 0, 0)),
        'controlDrop': ((0, 1, 1, 0, 0, 0, 28), (1, 0, 0, 0, 1, 0, 0)),
        'controlUpgrade': ((0, 1, 1, 0, 0, 0, 14), (0, 1, 1, 0, 0, 0, 0)),
    }, 'sync IR changed; review the helper closure and update the ledger')


# Wire identities, not spellings found in comments, strings or diagnostics. Every MIR operation
# in the compiler's table (mirIntrinsicWord) is either a trust origin, reported under the name
# given here, or reviewed as carrying no authority of its own. An operation in neither set, or
# one that MIR uses and the table lacks, fails the audit instead of going uncounted.
BLOCK = {'blockAssume': 'Block::assumeRaw', 'blockResized': 'Block::assumeResized',
         'blockAssumeShared': 'Block::assumeShared', 'blockRetire': 'Block::retire'}
TRUST = {**BLOCK, **{k: k for k in (
    'rawLoadInt', 'rawStoreInt', 'rawLoadByte', 'rawStoreByte', 'addrCopy', 'addrFromInt', 'addrFillRaw',
    'refAddr', 'runtimeState', 'writeBytes', 'writeErrorBytes',
    *(f'atomic{op}{w}' for op in ('Load', 'Store', 'Rmw', 'CmpXchg') for w in (32, 64)), 'atomicFence',
    'atomicGhostDeposit', 'atomicGhostSwap', 'atomicGhostRead', *(f'syscall{i}' for i in range(7)),
    'threadSpawn', 'threadJoin', 'spawnTask', 'joinTask')}}
# addrResize and blockResized are trust origins only as Block::assumeResized; Addr::resize's own
# pair (addrResize, then blockResized of its result) is counted as one 'Addr::resize result'.
PLAIN = frozenset((
    'length', 'first', 'last', 'get', 'set', 'newArray', 'writeByte', 'writeError', 'readByte', 'argCount',
    'argByte', 'toByte', 'fromByte', 'addrNull', 'addrOffset', 'addrCast', 'addrToInt', 'addrAlloc', 'addrGet',
    'addrWrite', 'addrTake', 'addrDropValue', 'addrDropRange', 'addrResize', 'addrFree', 'addrGetRef',
    'addrGetAt', 'addrGetRefAt', 'uninitEmpty', 'uninitNew', 'uninitGet', 'uninitTake', 'uninitDiscard',
    'narrowI8', 'narrowI16', 'narrowI32', 'narrowU16', 'narrowU32', 'fromList', 'blockNew', 'blockTaken',
    'blockSplitLo', 'blockSplitHi', 'blockJoin', 'blockCast', 'blockShareLo', 'blockShareHi', 'blockUnshare',
    'blockFrac', 'blockFull', 'blockEmpty', 'blockDiscardEmpty', 'blockDisjoint', 'blockOrigin', 'bitAnd',
    'bitOr', 'bitXor', 'bitNot', 'shl', 'lshr', 'shr', 'ctlz', 'cttz', 'ctpop', 'bswap', 'rotl', 'rotr',
    'wrapAdd', 'wrapSub', 'wrapMul', 'wrapNeg', 'satAdd', 'satSub', 'satMul', 'intCast', 'intBitCast',
    'setMut', 'spinHint', 'replace', 'swapRef', 'slotSize', 'slotAlign', 'staticList', 'staticBytes',
    'staticRef', 'trap', 'cellNew', 'cellPermNew', 'cellBorrow', 'cellBorrowMut', 'cellReplace',
    'cellPermReplaced', 'cellIntoInner', 'cellPermShareLo', 'cellPermShareHi', 'cellPermUnshare', 'cellId',
    'cellPermFrac', 'cellPermFull', 'cellPermAt', 'cellPermEmpty', 'cellPermDiscardEmpty', 'cellPermDisjoint',
    'floatNeg', 'floatToBits', 'floatFromBits', 'floatToRaw', 'floatFromRaw', 'floatIsNan', 'floatIsInf',
    'floatIsFinite', 'floatAbs', 'floatSqrt', 'floatCast', 'dynRefToAddr', 'dynSharedWitnessNew',
    'dynCheckShared', 'witnessAddr', 'witnessTable', 'witnessType', 'witnessState', 'dynUpcastShared',
    'dynOwnFromAddr', 'dynOwnWitnessNew', 'dynOwnBorrow', 'dynOwnBorrowMut', 'dynUpcastOwned', 'dynDropOwned',
    'dynIsShared', 'dynIsOwned', 'dynIsMut', 'dynAsShared', 'dynAsMut', 'dynOwnToAddr', 'dynOwnToBlock',
    'dynMutToAddr', 'dynMutWitnessNew', 'dynCheckMut', 'dynMutAsShared', 'dynMutReborrow', 'dynUpcastMut',
    'dynAttachSharedLoan', 'dynQuery'))
WAKER = '<std$task$task$Waker>::fromRaw'
EFFECT_CLASS = {
    **{w: 'RawRead' for w in ('rawLoadInt', 'rawLoadByte')},
    **{w: 'RawWrite' for w in ('rawStoreInt', 'rawStoreByte', 'addrCopy', 'addrFillRaw')},
    **{f'atomicLoad{w}': 'AtomicRead' for w in (32, 64)},
    **{f'atomic{op}{w}': 'AtomicWrite' for op in ('Store', 'Rmw', 'CmpXchg') for w in (32, 64)},
    'atomicFence': 'Fence',
    **{w: 'AddressForge' for w in ('addrFromInt', 'refAddr', 'runtimeState')},
    **{w: 'ByteOutput' for w in ('writeBytes', 'writeErrorBytes')},
    **{w: 'Reconstruct' for w in BLOCK},
    **{f'syscall{i}': 'Syscall' for i in range(7)},
    **{w: 'RawThread' for w in ('threadSpawn', 'threadJoin')},
    **{w: 'Task' for w in ('spawnTask', 'joinTask')},
    **{w: 'GhostAtomic' for w in ('atomicGhostDeposit', 'atomicGhostSwap', 'atomicGhostRead')},
}
# The operation classes each sealed descriptor admits (lib/mir/verify/sealed sealedAllows), and whether it may hold
# an assume. A sealed body whose own operations leave its descriptor fails here as it fails admission.
ATOMIC_WORD = {'AtomicRead', 'AtomicWrite', 'Fence'}
SEALED_ALLOWS = {
    'admission': set(), 'raw_origin': set(),
    'lock': ATOMIC_WORD, 'lock_word': ATOMIC_WORD, 'invariant_word': ATOMIC_WORD | {'GhostAtomic'},
    'park': {'AtomicRead'}, 'syscall': {'Syscall', 'RawRead', 'RawWrite', 'AddressForge'},
    'memory': {'RawRead', 'RawWrite', 'AtomicRead', 'AtomicWrite', 'AddressForge'},
    'exit': ATOMIC_WORD | {'RawRead', 'RawThread', 'AddressForge'},
    'file_read': {'AddressForge', 'RawRead', 'Reconstruct'},
}


def check_classification():
    text = (ROOT / 'lib/data/intrinsics/intrinsics.tersus').read_text()
    table = text[text.index('fn mirIntrinsicWord('):text.index('fn mirIntrinsicFromStr')]
    pairs = re.findall(r'MirIntrinsic::(\w+) => \{ out = "(\w+)"; \}', table)
    words = [word for _, word in pairs]
    require(len(words) == len(set(words)), 'duplicate MIR operation words')
    require(not (TRUST.keys() & PLAIN), f'classified twice: {sorted(TRUST.keys() & PLAIN)}')
    require(set(words) == TRUST.keys() | PLAIN,
            f'unclassified MIR operations {sorted(set(words) - TRUST.keys() - PLAIN)}; '
            f'stale {sorted(TRUST.keys() | PLAIN - set(words))}')
    # Closed-world admission classifies with its own table (lib/mir/verify/intrinsics effectClassOf): every operation
    # in exactly one arm, the checked arm exactly the reviewed plain set, each trust origin in the class given here.
    verify = (ROOT / 'lib/mir/verify/intrinsics.tersus').read_text()
    match = verify[verify.index('fn effectClassOf('):]
    match = match[:match.index('\n};\n')]
    word_of = dict(pairs)
    classes = {}
    for arm, cls in re.findall(r'((?:\|?\s*MirIntrinsic::\w+\s*)+)=> \{ return EffectClass::(\w+); \}', match):
        for variant in re.findall(r'MirIntrinsic::(\w+)', arm):
            require(variant in word_of and word_of[variant] not in classes, f'effect table lists {variant} twice or unknown')
            classes[word_of[variant]] = cls
    require(set(classes) == set(words), f'effect table misses {sorted(set(words) - set(classes))}')
    require({w for w, c in classes.items() if c == 'Checked'} == PLAIN, 'effect table and PLAIN disagree')
    wrong = {w: c for w, c in classes.items() if w in TRUST and EFFECT_CLASS[w] != c}
    require(not wrong, f'effect table classes disagree: {wrong}')


class Audit:
    def __init__(self):
        self.sites = defaultdict(Counter)
        self.edges = defaultdict(set)
        self.generated = {}
        self.units = {}
        self.creators = defaultdict(set)
        self.sealed = {}
        self.sealed_text = {}

    def link(self):
        # An uninstantiated library has calls such as spawn[$closure$42]
        # but only a generic spawn definition. Prefer exact linked instances.
        for targets in self.edges.values():
            for target in tuple(targets):
                base, sep, _ = target.partition('[')
                if sep and target not in self.units and base in self.units:
                    targets.add(base)

    def origins(self, root):
        return {name: self.sites[name] for name in reachable(self.edges, root) if name in self.sites}

    def read(self, module, text):
        # Ghost statement references index the root StatementsCons list, not
        # the AST arena. Its trailer also contains copies of the same assumes.
        code, sep, data = text.partition('\ntersus-ast 2 mir\n')
        require(sep and 'tersus-mir 4\n' in code, f'missing proof MIR: {module}')
        nodes = data.split('\n')
        root = next(x for x in nodes if x.startswith('root '))
        idx = int(root.split()[1])
        statements = []
        while nodes[idx] != 'StatementsEnd':
            tag, node, prev = nodes[idx].split()
            require(tag == 'StatementsCons' and int(prev) < idx, f'invalid statement list: {module}')
            statements.append(nodes[int(node)])
            idx = int(prev)
        closures = set(re.findall(r'^def \d+ closure_struct "([^"]+)"', code, re.M))
        current = None
        body = []
        for line in code.splitlines():
            if current is not None:
                body.append(line)
            if line.startswith(('function ', 'main ')):
                current = line.split('"')[1]
                body = [line]
                # Imported stubs can precede their definitions in another unit.
                if current not in self.units or current not in self.sites:
                    self.units[current] = module
                resize = None
            elif line.startswith('assumes '):
                fields = line.split()
                for ref in fields[2:2 + int(fields[1])]:
                    row = statements[int(ref)]
                    if row.startswith('AxiomDef '):
                        self.sites[f'{module}:axiom:{ref}']['axiom'] += 1
                    else:
                        require(row.startswith(('ValidationStatement ', 'Return ')), f'unclassified assumption: {row}')
            elif line == 'end':
                if current in self.sealed and current not in self.sealed_text:
                    self.sealed_text[current] = body
                current = None
            elif current is not None:
                if line.startswith('fnmeta '):
                    sealed = re.findall(r'"sealed" str "(\w+)"', line)
                    if sealed:
                        require(len(sealed) == 1 and sealed[0] in SEALED_ALLOWS, f'malformed sealed descriptor: {line}')
                        self.sealed[current] = sealed[0]
                    gen = re.search(r'"\$(atomic|local)InvariantGen" ident "(\w+)"', line)
                    if gen:
                        self.generated[current] = gen.groups()
                        self.sites[current][gen[1] + '_invariant'] += 1
                    if '"$atomicInvariantPeek" str ' in line:
                        self.generated[current] = ('atomic', 'peek')
                        self.sites[current]['atomic_invariant'] += 1
                    if '"runtimeProvided" none' in line:
                        self.sites[current]['runtimeProvided'] += 1
                    if line.startswith('fnmeta kind extern '):
                        self.sites[current]['extern fn'] += 1
                elif line.startswith('ghost validation '):
                    stmt = statements[int(line.split()[-1])]
                    if stmt.startswith('ValidationStatement ') and nodes[int(stmt.split()[1])].startswith('Assume '):
                        self.sites[current]['assume'] += 1
                elif line.startswith('assignref '):
                    for kind in re.findall(r' listop (\w+) ', line):
                        require(kind in PLAIN, f'unclassified MIR operation {kind} in {current}')
                elif line.startswith(('assign ', 'call ')):
                    # Include address-taken callbacks as potential edges. A
                    # dynamic dispatch is itself a boundary, never an empty set.
                    closure = re.match(r'assign \d+ makedata "([^"]+)"', line)
                    if closure and closure[1] in closures:
                        self.edges[current].add(closure[1] + '$body')
                        self.creators[closure[1] + '$body'].add(current)
                    for dest in re.findall(r'\bconst fn "([^"]+)"', line):
                        self.edges[current].add(dest)
                        if dest == WAKER:
                            self.sites[current]['Waker::fromRaw'] += 1
                    if line.startswith('call ') and not line.startswith('call const fn '):
                        self.sites[current]['indirect call'] += 1
                    for kind in re.findall(r' listop (\w+) ', line):
                        require(kind in TRUST or kind in PLAIN, f'unclassified MIR operation {kind} in {current}')
                    op = re.match(r'assign (\d+) listop (\w+) ', line)
                    if op:
                        kind = op[2]
                        if kind == 'addrResize':
                            resize = op[1]
                        elif kind == 'blockResized' and resize and f' copy {resize} ' in line:
                            self.sites[current]['Addr::resize result'] += 1
                            resize = None
                        elif kind in TRUST:
                            self.sites[current][TRUST[kind]] += 1


def canonical(audit):
    """Name each body by a spelling that survives unrelated library edits: a closure body by the
    functions that build it and its rank among their closures, never by its global number."""
    names = {}
    groups = defaultdict(list)
    for body in audit.sites:
        if re.fullmatch(r'\$closure\$\d+\$body', body):
            makers = audit.creators.get(body)
            require(makers, f'closure body {body} has no defining function')
            groups[' & '.join(sorted(makers))].append(body)
        else:
            names[body] = body
    for makers, bodies in groups.items():
        for rank, body in enumerate(sorted(bodies, key=lambda b: int(b.split('$')[2]))):
            names[body] = f'{makers}::closure{rank}'
    require(len(set(names.values())) == len(names), 'two trust bodies share a canonical name')
    return names


def injection(mir):
    audit = Audit()
    audit.read('linked', mir)
    audit.link()
    require('\nassumes 0\n' in mir, 'unexpected reported assumptions in injection fixture')
    require({'clean', 'installed'} <= reachable(audit.edges, 'main'), 'unused injection')
    require(audit.origins('clean') == {'authority': {'atomicLoad64': 1}} and
            'relay' in audit.edges['clean'] and 'authority' in audit.edges['relay'],
            f"wrong injected origin: {audit.origins('clean')}")
    require(audit.origins('installed') == {'std$atomic$atomic$load64Ord': {'atomicLoad64': 3}},
            f"wrong installed origin: {audit.origins('installed')}")
    # Resolve the generic callback slots against the linked fixture. A missing
    # body must not make a target appear to have a smaller trust footprint.
    for method in TARGETS:
        instance, = [n for n in audit.units if n == method or n.startswith(method + '[')]
        closure = reachable(audit.edges, instance)
        require(closure <= audit.units.keys(), f'unresolved {method} calls: {closure - audit.units.keys()}')
        if instance != method:
            require(any(n.endswith('$body') for n in closure), f'missing callback in {instance}')
        for origin, sites in audit.origins(instance).items():
            require(not (sites.keys() & {'assume', 'extern fn', *BLOCK.values()}),
                    f'{method} acquired authority via {origin}: {sites}')
    print('PASS clean -> relay -> authority; installed -> AtomicInt::load -> load64Ord')


def std_cache(compiler):
    # Match compiler/stdcache.tersus. Never pick a cache by mtime: CI may
    # restore multiple generations with incompatible definitions.
    def sha(data):
        return hashlib.sha256(data).hexdigest()

    std = ROOT / 'lib/std'
    files = sorted(std.rglob('*.tersus'), key=lambda p: (p.parent, p.name))
    tree = ''.join(f'{p.relative_to(std)}:{sha(p.read_bytes())}\n' for p in files)
    key = sha(f'v2:{sha(tree.encode())}:{sha(compiler.read_bytes())}:tersus-mir 4'.encode())[:16]
    default = Path(os.getenv('XDG_CACHE_HOME') or Path.home() / '.cache') / 'tersus-native'
    cache = Path(os.getenv('TERSUS_CACHE_DIR') or default) / ('std-cache-v2-' + key)
    return cache, sorted({p.parent.name for p in files if p.parent != std})


def compiler_mir(compiler, cache, full):
    # Use the same unpruned F0 package protocol as compiler/capture. A normal
    # linked user program would lose the compiler's unused worker paths.
    dirs, files = {}, {}

    def names(items):
        return ' '.join([str(len(items)), *map(json.dumps, sorted(items))])

    def tree(path, mount):
        sub = [p.name for p in path.iterdir() if p.is_dir() and not p.name.startswith('.')]
        sources = {p.name: p.read_bytes() for p in path.glob('*.tersus')}
        dirs[mount] = names(sub) + ' ' + names(sources)
        for name, body in sources.items():
            files[mount + '/' + name] = body
        for name in sub:
            tree(path / name, mount + '/' + name)

    tree(ROOT / 'lib/std', '<std>')
    tree(ROOT / 'compiler', '/compiler')
    if full:
        for pkg in ('data', 'mir'):
            tree(ROOT / 'lib' / pkg, '/' + pkg)
        roots = '2 "data" "/data" "mir" "/mir"'
        entry = '"/compiler/compiler.tersus" file'
    else:
        roots = '1 "compiler" "/compiler"'
        entry = '"/audit.tersus" source'
        files['/audit.tersus'] = b'import compiler::os; return 0;'
    header = ['tersus-elaborate 2', 'load package', 'protocols 0', 'noPrelude false',
              'reserving false', 'roots ' + roots, 'std "<std>"', 'entry ' + entry,
              'canonical 4 "<std>" "<std>" "/compiler" "/compiler" "/data" "/data" "/mir" "/mir"',
              f'dirs {len(dirs)}']
    header.extend(f'dir "{k}" {v}' for k, v in sorted(dirs.items()))
    header.append(f'files {len(files)}')
    req = bytearray(('\n'.join(header) + '\n').encode())
    for path, body in sorted(files.items()):
        req.extend(f'file "{path}" {len(body)}\n'.encode() + body + b'\n')
    req.extend(b'sources 0\nbuiltins default\n')
    req.extend((cache / 'catalog-put.txt').read_bytes())
    req.extend(b'end-request\n')
    proc = subprocess.run([compiler, '__tersus_fe', 'worker'], input=req, capture_output=True,
                          cwd=ROOT, timeout=300, check=True)
    require(proc.stdout.endswith(b'\x1e0\n'), f'compiler inventory failed: {proc.stderr[-1000:]!r}')
    audit = Audit()
    for unit in proc.stdout.split(b'\nmodule ')[1:]:
        if unit.startswith(b'"compiler" '):
            audit.read('compiler', unit[unit.index(b'tersus-mir 4\n'):].decode())
    require('compiler$os$os$startInprocWorker' in audit.sites, 'missing compiler OS bodies')
    check_compiler_sources(audit, full)
    return audit


def check_compiler_sources(audit, full):
    # Check *all* files, including those outside the fast OS projection.
    # New authority in an unvisited module must force review, not disappear.
    direct = defaultdict(Counter)
    for path in (ROOT / 'compiler').rglob('*.tersus'):
        source = re.sub(r'//[^\n]*|"(?:[^"\\]|\\.)*"', '', path.read_text())
        require(not re.search(r'\b(?:assume|axiom|atomic_invariant|extern\s+fn|Block::assume\w+|Waker::fromRaw)\b', source),
                f'new compiler trust boundary: {path}')
        for part in re.split(r'(?m)(?=^fn\s+\w+)', source):
            for op in re.findall(r'\bintrinsic\s*::\s*(\w+)\s*\(', part):
                if op not in TRUST:
                    continue
                file = path.relative_to(ROOT / 'compiler').as_posix()
                require(file in ('os/os.tersus', 'pipeline.tersus'), f'new compiler origin in {file}: {op}')
                prefix = 'compiler$os$os$' if file == 'os/os.tersus' else ''
                name = re.match(r'fn\s+(\w+)', part)[1]
                direct[prefix + name][op] += 1
                if not full and not prefix:
                    # Only the two entry-unit sites are source projections in CI.
                    # The full F0 run checks this map against actual MIR bodies.
                    audit.sites[name][op] += 1
    require(direct == audit.sites, f'compiler authority changed; compare --full-compiler: {direct} vs {audit.sites}')
    compiler = {name: dict(sorted(ops.items())) for name, ops in direct.items()}
    if PRINT_TABLES:
        print('COMPILER_BODIES = ' + pformat(compiler, width=120, sort_dicts=True))
    report_diff('compiler trust body', compiler, COMPILER_BODIES, review=PRINT_TABLES)
    require(direct['maybeDumpPass'] == {'atomicRmw64': 1} and direct['callE0Direct'] == {'threadJoin': 1},
            'compiler entry projection changed')


def inventory(cache, modules, compiler_audit, verbose):
    audit = Audit()
    for module in modules:
        audit.read(module, (cache / 'mir' / (module + '.mir')).read_text())
    for name, edges in compiler_audit.edges.items():
        audit.edges[name].update(edges)
    audit.sites.update(compiler_audit.sites)
    for name in compiler_audit.units:
        audit.units.setdefault(name, 'compiler')
    audit.link()
    callers = defaultdict(set)
    for source, destinations in audit.edges.items():
        for dest in destinations:
            callers[dest].add(source)
    groups = defaultdict(Counter)
    transitive = defaultdict(set)
    bodies = Counter()
    for name, ops in sorted(audit.sites.items()):
        unit = audit.units.get(name)
        if name in compiler_audit.sites:
            group = 'compiler'
        elif unit in ('sync', 'atomic', 'arc', 'pool', 'thread', 'async', 'task'):
            group = 'synchronization'
        elif unit == 'alloc' or (unit == 'core' and 'Block::assumeRaw' in ops) or name.startswith('std$sys$alloc'):
            group = 'allocator'
        elif unit == 'sys':
            group = 'sys/' + name.split('$')[2] if name.split('$')[2] in ('mem', 'linux', 'exit') else 'runtime'
        else:
            group = 'other std'
        groups[group].update(ops)
        bodies[group] += 1
        affected = reachable(callers, name)
        transitive[group].update(affected)
        if verbose:
            print(group, name, dict(ops), f'({len(affected) - 1} transitive callers)')
    for group in sorted(groups):
        print(f'{group} ({bodies[group]} defining bodies, {len(transitive[group])} including callers): '
              f'{dict(sorted(groups[group].items()))}')
    total = sum(groups.values(), Counter())
    for key in ('axiom', 'extern fn', 'Block::assumeShared'):
        total.setdefault(key, 0)
    print(f'All origins ({sum(bodies.values())} bodies): {dict(sorted(total.items()))}')
    expected = sum((Counter(ops) for ops in (*LIBRARY_BODIES.values(), *COMPILER_BODIES.values())), Counter())
    for key in ('axiom', 'extern fn', 'Block::assumeShared'):
        expected.setdefault(key, 0)
    # The totals are a summary only. The gate is the exact operation set of each defining body:
    # moving an origin from one body to another, or swapping a body, changes the table.
    names = canonical(audit)
    library = {names[name]: dict(sorted(ops.items())) for name, ops in audit.sites.items()
               if name not in compiler_audit.sites}
    if PRINT_TABLES:
        print('LIBRARY_BODIES = ' + pformat(library, width=120, sort_dicts=True))
    report_diff('library trust body', library, LIBRARY_BODIES, review=PRINT_TABLES)
    require(dict(total) == dict(expected), 'trust totals disagree with the body tables')
    for key in ('assume', 'Block::assumeRaw', 'Block::assumeResized'):
        require(not groups['synchronization'][key], f'new synchronization authority: {key}')
    print('Generated roles:', dict(Counter(role for kind, role in audit.generated.values() if kind == 'atomic')))
    for name in (*TARGETS, '<std$async$block$Parker>::new', 'compiler$os$os$startInprocWorker'):
        origins = audit.origins(name)
        require(origins, f'unvisited trust root {name}')
        print(f'{name} reaches:', ', '.join(sorted(origins)))
    require('std$async$block$parkerDropFn' in audit.origins('<std$async$block$Parker>::new'), 'lost Waker callback')
    require('std$sys$linux$sysFutexWait' in audit.origins(f'<{LOCK}Mutex>::withLock'), 'lost imported wait')
    require('Block::assumeResized' in audit.sites['<std$core$ownership$System as std$core$ownership$Allocator>::resize'],
            'missing allocator reconstruction')
    check_sealed(audit, names)


def sealed_digest(lines):
    # Declaration numbers shift with unrelated edits to the module; the body's own text does not.
    text = '\n'.join(re.sub(r' def \d+$', '', llvm_name(line)) for line in lines)
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def check_sealed(audit, names):
    """The sealed runtime interface: each sealed body by name, descriptor and body digest, and its own trust
    operations inside what its descriptor admits. A new, removed, renamed or edited sealed body fails."""
    sealed = {}
    for name, word in audit.sealed.items():
        require(name in audit.sealed_text, f'sealed body without text: {name}')
        ops = audit.sites.get(name, Counter())
        for op in ops:
            if op.endswith('_invariant') or op == 'indirect call':
                continue
            if op == 'assume':
                require(word == 'file_read', f'{name} is sealed as {word} but holds an assume')
                continue
            wire = next((k for k, v in TRUST.items() if v == op), op)
            require(wire in EFFECT_CLASS, f'{name} is sealed as {word} but holds {op}')
            require(EFFECT_CLASS[wire] in SEALED_ALLOWS[word] | {'Task'}, f'{name} is sealed as {word} but uses {op}')
        sealed[names.get(name, name)] = (word, sealed_digest(audit.sealed_text[name]))
    if PRINT_TABLES:
        print('SEALED_BODIES = ' + pformat(sealed, width=120, sort_dicts=True))
    report_diff('sealed body', sealed, SEALED_BODIES, review=PRINT_TABLES)
    print(f'Sealed runtime interface: {len(sealed)} bodies, {dict(Counter(w for w, _ in sealed.values()))}')


# Reviewed per-body identities. Regenerate with --print-tables only after reviewing each change.
RUNTIME_BODIES = {'controlClone': ({'fn.<std$arc$arc$ArcInv>::cas<std$arc$arc$ArcInner<Int>, Int>': (0, 1, 0, 0, 0, 0),
                   'fn.<std$arc$arc$ArcInv>::load<std$arc$arc$ArcInner<Int>, Int>': (0, 0, 1, 0, 0, 0)},
                  {'fn.controlClone': (1, 0, 0, 0, 0, 0)}),
 'controlDrop': ({'fn.<std$arc$arc$ArcInv>::cas<std$arc$arc$ArcInner<Int>, Int>': (0, 1, 0, 0, 0, 0),
                  'fn.<std$arc$arc$ArcInv>::load<std$arc$arc$ArcInner<Int>, Int>': (0, 0, 1, 0, 0, 0)},
                 {'fn.controlDrop': (1, 0, 0, 0, 1, 0)}),
 'controlMutex': ({'fn.<std$sync$locks$MutexInv>::cas<Int>': (0, 1, 0, 0, 0, 0),
                   'fn.<std$sync$locks$MutexInv>::load<Int>': (0, 0, 1, 0, 0, 0),
                   'fn.std$sync$locks$mutexLockAddr': (2, 2, 1, 0, 0, 0),
                   'fn.std$sync$locks$unlockMutex': (1, 0, 0, 0, 0, 0),
                   'fn.std$sync$park$waitWordWith': (0, 0, 2, 0, 0, 0)},
                  {'fn.std$sync$locks$mutexLockAddr': (2, 2, 1, 0, 0, 0),
                   'fn.std$sync$locks$unlockMutex': (1, 0, 0, 0, 0, 0),
                   'fn.std$sync$park$waitWordWith': (0, 0, 2, 0, 0, 0)}),
 'controlRead': ({'fn.<std$sync$locks$RwLockInv>::cas<Int>': (0, 1, 0, 0, 0, 0),
                  'fn.<std$sync$locks$RwLockInv>::load<Int>': (0, 0, 1, 0, 0, 0),
                  'fn.std$sync$locks$rwReadLockAddr': (0, 1, 1, 0, 0, 0),
                  'fn.std$sync$locks$unlockRead': (1, 0, 0, 0, 0, 0),
                  'fn.std$sync$park$waitWordWith': (0, 0, 2, 0, 0, 0)},
                 {'fn.std$sync$locks$rwReadLockAddr': (0, 1, 1, 0, 0, 0),
                  'fn.std$sync$locks$unlockRead': (1, 0, 0, 0, 0, 0),
                  'fn.std$sync$park$waitWordWith': (0, 0, 2, 0, 0, 0)}),
 'controlUpgrade': ({'fn.<std$arc$arc$ArcInv>::cas<std$arc$arc$ArcInner<Int>, Int>': (0, 1, 0, 0, 0, 0),
                     'fn.<std$arc$arc$ArcInv>::load<std$arc$arc$ArcInner<Int>, Int>': (0, 0, 1, 0, 0, 0)},
                    {'fn.controlUpgrade': (0, 1, 1, 0, 0, 0)}),
 'controlWrite': ({'fn.<std$sync$locks$RwLockInv>::cas<Int>': (0, 1, 0, 0, 0, 0),
                   'fn.<std$sync$locks$RwLockInv>::load<Int>': (0, 0, 1, 0, 0, 0),
                   'fn.std$sync$locks$rwWriteLockAddr': (0, 3, 1, 0, 0, 0),
                   'fn.std$sync$locks$unlockWrite': (0, 0, 0, 1, 0, 0),
                   'fn.std$sync$park$waitWordWith': (0, 0, 2, 0, 0, 0)},
                  {'fn.std$sync$locks$rwWriteLockAddr': (0, 3, 1, 0, 0, 0),
                   'fn.std$sync$locks$unlockWrite': (0, 0, 0, 1, 0, 0),
                   'fn.std$sync$park$waitWordWith': (0, 0, 2, 0, 0, 0)})}
LIBRARY_BODIES = {'<std$alloc$alloc$Arena as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1, 'addrFromInt': 1},
 '<std$alloc$alloc$Arena as std$core$ownership$Allocator>::free': {'Block::retire': 1, 'rawLoadInt': 1},
 '<std$alloc$alloc$Arena as std$core$ownership$Allocator>::resize': {'Block::assumeResized': 2,
                                                                     'addrFromInt': 1,
                                                                     'rawLoadInt': 1,
                                                                     'rawStoreInt': 1},
 '<std$alloc$alloc$Arena as std$core$ownership$Drop>::drop': {'rawLoadInt': 2},
 '<std$alloc$alloc$Arena>::reset': {'rawLoadInt': 4},
 '<std$alloc$alloc$Arena>::rewind': {'rawLoadInt': 2},
 '<std$alloc$alloc$Arena>::withChunkSize': {'rawStoreInt': 2},
 '<std$alloc$alloc$Checked as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1, 'addrFromInt': 1},
 '<std$alloc$alloc$Checked as std$core$ownership$Allocator>::free': {'Block::retire': 1},
 '<std$alloc$alloc$Checked as std$core$ownership$Allocator>::resize': {'Block::assumeResized': 1, 'addrFromInt': 1},
 '<std$alloc$alloc$Fixed as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1,
                                                                    'addrFromInt': 1,
                                                                    'refAddr': 1},
 '<std$alloc$alloc$Fixed as std$core$ownership$Allocator>::free': {'Block::retire': 1},
 '<std$alloc$alloc$Fixed as std$core$ownership$Allocator>::resize': {'Block::assumeResized': 1,
                                                                     'addrFromInt': 1,
                                                                     'rawLoadInt': 1,
                                                                     'refAddr': 1},
 '<std$alloc$alloc$Fixed>::canAllocBytes': {'refAddr': 1},
 '<std$alloc$alloc$LocalHeap as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1, 'addrFromInt': 1},
 '<std$alloc$alloc$LocalHeap as std$core$ownership$Allocator>::free': {'Block::retire': 1},
 '<std$alloc$alloc$LocalHeap as std$core$ownership$Allocator>::resize': {'Block::assumeResized': 1, 'addrFromInt': 1},
 '<std$alloc$alloc$LocalHeap as std$core$ownership$Drop>::drop': {'rawLoadInt': 4},
 '<std$alloc$alloc$Pool as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1, 'addrFromInt': 1},
 '<std$alloc$alloc$Pool as std$core$ownership$Allocator>::free': {'Block::retire': 1},
 '<std$alloc$alloc$Pool as std$core$ownership$Allocator>::resize': {'Block::assumeResized': 2,
                                                                    'addrFromInt': 1,
                                                                    'rawLoadInt': 2,
                                                                    'rawStoreInt': 1},
 '<std$alloc$alloc$Pool as std$core$ownership$Drop>::drop': {'rawLoadInt': 4},
 '<std$alloc$alloc$Pool>::reset': {'rawLoadInt': 4},
 '<std$alloc$alloc$StatsAlloc as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1,
                                                                         'addrFromInt': 1,
                                                                         'rawStoreInt': 1},
 '<std$alloc$alloc$StatsAlloc as std$core$ownership$Allocator>::free': {'Block::retire': 1, 'rawLoadInt': 1},
 '<std$alloc$alloc$StatsAlloc as std$core$ownership$Allocator>::resize': {'Block::assumeResized': 1,
                                                                          'addrFromInt': 1,
                                                                          'rawLoadInt': 1,
                                                                          'rawStoreInt': 1},
 '<std$arc$arc$ArcInv as std$core$ownership$Drop>::drop': {'atomic_invariant': 1},
 '<std$arc$arc$ArcInv>::cas': {'atomicCmpXchg64': 1, 'atomicGhostSwap': 1, 'atomic_invariant': 1},
 '<std$arc$arc$ArcInv>::intoInner': {'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$arc$arc$ArcInv>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$arc$arc$ArcInv>::new': {'atomicGhostDeposit': 1, 'atomic_invariant': 1},
 '<std$async$block$Parker>::new': {'Waker::fromRaw': 1, 'addrFromInt': 1},
 '<std$async$block$ParkerSlot as std$core$ownership$Drop>::drop': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$async$block$ParkerSlot>::attachShared': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$async$block$ParkerSlot>::cas': {'atomicCmpXchg64': 1,
                                       'atomicGhostDeposit': 2,
                                       'atomicGhostSwap': 1,
                                       'atomic_invariant': 1},
 '<std$async$block$ParkerSlot>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$async$block$ParkerSlot>::new': {'atomicGhostDeposit': 2, 'atomic_invariant': 1},
 '<std$async$block$ParkerSlot>::rawWordAddr': {'atomic_invariant': 1},
 '<std$async$block$ParkerSlot>::share': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$atomic$atomic$AtomicInt>::fetchAnd': {'atomicRmw64': 5},
 '<std$atomic$atomic$AtomicInt>::fetchOr': {'atomicRmw64': 5},
 '<std$atomic$atomic$AtomicInt>::fetchXor': {'atomicRmw64': 5},
 '<std$atomic$atomic$AtomicInt>::swap': {'atomicRmw64': 5},
 '<std$atomic$atomic$AtomicU32>::fetchAnd': {'atomicRmw32': 5},
 '<std$atomic$atomic$AtomicU32>::fetchOr': {'atomicRmw32': 5},
 '<std$atomic$atomic$AtomicU32>::fetchSub': {'atomicRmw32': 5},
 '<std$atomic$atomic$AtomicU32>::fetchXor': {'atomicRmw32': 5},
 '<std$cell$cell$CellInv>::$localClose': {'atomicGhostDeposit': 1,
                                          'local_invariant': 1,
                                          'rawStoreInt': 1,
                                          'refAddr': 1},
 '<std$cell$cell$CellInv>::$localOpen': {'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$cell$cell$CellInv>::$localPeek': {'atomicGhostRead': 1, 'local_invariant': 1},
 '<std$cell$cell$CellInv>::intoInner': {'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$cell$cell$CellInv>::load': {'atomicGhostDeposit': 1, 'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$cell$cell$CellInv>::new': {'atomicGhostDeposit': 1, 'local_invariant': 1},
 '<std$cell$cell$RefCellInv>::$localClose': {'atomicGhostDeposit': 1,
                                             'local_invariant': 1,
                                             'rawStoreInt': 1,
                                             'refAddr': 1},
 '<std$cell$cell$RefCellInv>::$localOpen': {'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$cell$cell$RefCellInv>::$localPeek': {'atomicGhostRead': 1, 'local_invariant': 1},
 '<std$cell$cell$RefCellInv>::intoInner': {'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$cell$cell$RefCellInv>::load': {'atomicGhostDeposit': 1, 'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$cell$cell$RefCellInv>::new': {'atomicGhostDeposit': 1, 'local_invariant': 1},
 '<std$core$ownership$System as std$core$ownership$Allocator>::alloc': {'Block::assumeRaw': 1, 'Block::retire': 1},
 '<std$core$ownership$System as std$core$ownership$Allocator>::free': {'Block::assumeRaw': 1, 'Block::retire': 1},
 '<std$core$ownership$System as std$core$ownership$Allocator>::resize': {'Addr::resize result': 1,
                                                                         'Block::assumeRaw': 1,
                                                                         'Block::assumeResized': 1,
                                                                         'Block::retire': 1},
 '<std$pool$pool$DefaultIoPool as std$pool$pool$ThreadPool>::execute': {'indirect call': 2},
 '<std$pool$pool$FixedThreadPool as std$pool$pool$ThreadPool>::execute': {'indirect call': 2},
 '<std$pool$pool$InlinePool as std$pool$pool$ThreadPool>::execute': {'indirect call': 1},
 '<std$pool$pool$ResultSlot as std$core$ownership$Drop>::drop': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$pool$pool$ResultSlot>::attachShared': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$pool$pool$ResultSlot>::cas': {'atomicCmpXchg64': 1, 'atomicGhostSwap': 1, 'atomic_invariant': 1},
 '<std$pool$pool$ResultSlot>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$pool$pool$ResultSlot>::new': {'atomicGhostDeposit': 2, 'atomic_invariant': 1},
 '<std$pool$pool$ResultSlot>::rawWordAddr': {'atomic_invariant': 1},
 '<std$pool$pool$ResultSlot>::share': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$pool$pool$SpawnPerTaskPool as std$pool$pool$ThreadPool>::execute': {'indirect call': 1},
 '<std$pool$pool$TaskHandle>::join': {'atomicLoad32': 2},
 '<std$process$process$Command>::spawnImpl': {'rawLoadInt': 5, 'rawStoreByte': 1, 'rawStoreInt': 7},
 '<std$rc$rc$RcInv>::$localClose': {'atomicGhostDeposit': 1, 'local_invariant': 1, 'rawStoreInt': 1, 'refAddr': 1},
 '<std$rc$rc$RcInv>::$localOpen': {'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$rc$rc$RcInv>::$localPeek': {'atomicGhostRead': 1, 'local_invariant': 1},
 '<std$rc$rc$RcInv>::intoInner': {'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$rc$rc$RcInv>::load': {'atomicGhostDeposit': 1, 'local_invariant': 1, 'rawLoadInt': 1, 'refAddr': 1},
 '<std$rc$rc$RcInv>::new': {'atomicGhostDeposit': 1, 'local_invariant': 1},
 '<std$sync$channel$MpmcChannel>::close': {'atomicRmw32': 2},
 '<std$sync$channel$MpmcChannel>::recv': {'atomicLoad32': 1, 'atomicRmw32': 1},
 '<std$sync$channel$MpmcChannel>::recvTimeout': {'atomicLoad32': 1, 'atomicRmw32': 1},
 '<std$sync$channel$MpmcChannel>::send': {'atomicLoad32': 1, 'atomicRmw32': 1},
 '<std$sync$channel$MpmcChannel>::sendTimeout': {'atomicLoad32': 1, 'atomicRmw32': 1},
 '<std$sync$channel$MpmcChannel>::tryRecv': {'atomicRmw32': 1},
 '<std$sync$channel$MpmcChannel>::trySend': {'atomicRmw32': 1},
 '<std$sync$channel$MpmcRing as std$core$ownership$Drop>::drop': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$MpmcRing>::attachShared': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$MpmcRing>::cas': {'atomicCmpXchg64': 1, 'atomicGhostSwap': 1, 'atomic_invariant': 1},
 '<std$sync$channel$MpmcRing>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$MpmcRing>::new': {'atomicGhostDeposit': 2, 'atomic_invariant': 1},
 '<std$sync$channel$MpmcRing>::rawWordAddr': {'atomic_invariant': 1},
 '<std$sync$channel$MpmcRing>::share': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot as std$core$ownership$Drop>::drop': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot>::attachShared': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot>::cas': {'atomicCmpXchg64': 1, 'atomicGhostSwap': 1, 'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot>::new': {'atomicGhostDeposit': 2, 'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot>::rawWordAddr': {'atomic_invariant': 1},
 '<std$sync$channel$OneshotSlot>::share': {'atomicRmw64': 1, 'atomic_invariant': 1},
 '<std$sync$locks$CondVar>::wait': {'atomicRmw32': 1},
 '<std$sync$locks$CondVar>::waitTimeout': {'atomicRmw32': 1},
 '<std$sync$locks$Mutex>::tryWithLock': {'atomicCmpXchg32': 1},
 '<std$sync$locks$MutexInv as std$core$ownership$Drop>::drop': {'atomic_invariant': 1},
 '<std$sync$locks$MutexInv>::cas': {'atomicCmpXchg64': 1, 'atomicGhostSwap': 1, 'atomic_invariant': 1},
 '<std$sync$locks$MutexInv>::intoInner': {'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$sync$locks$MutexInv>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$sync$locks$MutexInv>::new': {'atomicGhostDeposit': 1, 'atomic_invariant': 1},
 '<std$sync$locks$RwLock>::tryWithRead': {'atomicCmpXchg32': 1, 'atomicLoad32': 1},
 '<std$sync$locks$RwLock>::tryWithWrite': {'atomicCmpXchg32': 1},
 '<std$sync$locks$RwLockInv as std$core$ownership$Drop>::drop': {'atomic_invariant': 1},
 '<std$sync$locks$RwLockInv>::cas': {'atomicCmpXchg64': 1, 'atomicGhostSwap': 1, 'atomic_invariant': 1},
 '<std$sync$locks$RwLockInv>::intoInner': {'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$sync$locks$RwLockInv>::load': {'atomicGhostDeposit': 1, 'atomicLoad64': 1, 'atomic_invariant': 1},
 '<std$sync$locks$RwLockInv>::new': {'atomicGhostDeposit': 1, 'atomic_invariant': 1},
 '<std$sync$thread$OsThread>::join': {'threadJoin': 2},
 '<std$task$task$Waker as std$core$ownership$Clone>::clone': {'indirect call': 1},
 '<std$task$task$Waker as std$core$ownership$Drop>::drop': {'indirect call': 1},
 '<std$task$task$Waker>::wake': {'indirect call': 1},
 '<std$task$task$Waker>::wakeByRef': {'indirect call': 1},
 '<std$thread$thread$JoinHandle as std$core$ownership$Drop>::drop': {'joinTask': 1},
 '<std$thread$thread$JoinHandle>::join': {'joinTask': 1},
 '<std$thread$thread$JoinHandle>::spawn': {'spawnTask': 1},
 '<std$thread$thread$Thread>::join': {'joinTask': 1},
 '<std$thread$thread$Thread>::spawn': {'spawnTask': 1},
 '<std$thread$thread$Thread>::tryJoin': {'joinTask': 1},
 '<std$thread$thread$Thread>::trySpawn': {'spawnTask': 1},
 '<std$time$time$Instant>::now': {'rawLoadInt': 2},
 'std$alloc$alloc$arenaAllocRaw': {'rawStoreInt': 4},
 'std$alloc$alloc$checkedReqSize': {'rawLoadInt': 1},
 'std$alloc$alloc$fixedTryAllocRaw': {'rawStoreInt': 1},
 'std$alloc$alloc$localHeapAllocRaw': {'rawLoadInt': 2, 'rawStoreInt': 12, 'refAddr': 1},
 'std$alloc$alloc$localHeapFreeRaw': {'rawLoadInt': 7, 'rawStoreInt': 4, 'refAddr': 1},
 'std$alloc$alloc$localHeapResizeRaw': {'rawLoadInt': 3, 'rawStoreInt': 1},
 'std$alloc$alloc$poolAllocRaw': {'rawLoadInt': 1, 'rawStoreInt': 12},
 'std$alloc$alloc$poolFreeRaw': {'rawLoadInt': 4, 'rawStoreInt': 3},
 'std$arc$arc$peekArcInv': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$async$block$parkerDropFn': {'addrFromInt': 1},
 'std$async$block$peekParkerSlot': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$async$block$peekParkerSlotWord': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$async$timer$attachTimerQueue': {'addrFromInt': 3},
 'std$atomic$atomic$cmpxchg32Raw': {'atomicCmpXchg32': 9},
 'std$atomic$atomic$cmpxchg64Raw': {'atomicCmpXchg64': 9},
 'std$atomic$atomic$fence': {'atomicFence': 4},
 'std$atomic$atomic$load32Ord': {'atomicLoad32': 3},
 'std$atomic$atomic$load64Ord': {'atomicLoad64': 3},
 'std$atomic$atomic$rmw32Add': {'atomicRmw32': 5},
 'std$atomic$atomic$rmw32Xchg': {'atomicRmw32': 5},
 'std$atomic$atomic$rmw64Add': {'atomicRmw64': 5},
 'std$atomic$atomic$rmw64Sub': {'atomicRmw64': 5},
 'std$atomic$atomic$store32Ord': {'atomicStore32': 3},
 'std$atomic$atomic$store64Ord': {'atomicStore64': 3},
 'std$core$storage$listByteFillFrom': {'addrFillRaw': 1, 'indirect call': 1},
 'std$core$storage$listWriteBytes': {'writeBytes': 1},
 'std$core$storage$listWriteBytesRange': {'writeBytes': 1},
 'std$core$storage$listWriteErrorBytes': {'writeErrorBytes': 1},
 'std$core$storage$sliceWriteBytes': {'writeBytes': 1},
 'std$core$storage$sliceWriteErrorBytes': {'writeErrorBytes': 1},
 'std$env$env$arg': {'rawLoadInt': 1},
 'std$env$env$copyRawBytesToString': {'rawLoadByte': 1},
 'std$env$env$programName': {'rawLoadInt': 1},
 'std$env$env$var': {'rawLoadByte': 2, 'rawLoadInt': 2},
 'std$env$env$vars': {'rawLoadByte': 1, 'rawLoadInt': 2},
 'std$fs$fs$copyRawName': {'rawLoadByte': 1},
 'std$fs$fs$parseStatBuf': {'rawLoadInt': 3},
 'std$fs$fs$readDir': {'rawLoadByte': 4},
 'std$fs$fs$readFileWithHint': {'Block::assumeRaw': 1, 'addrFromInt': 1, 'assume': 2, 'rawLoadByte': 1, 'refAddr': 1},
 'std$fs$fs$removeDirFdContents': {'rawLoadByte': 4},
 'std$fs$fs$writeAtomicOpen': {'atomicRmw64': 1},
 'std$os$linux$fdLen': {'rawLoadInt': 1},
 'std$os$linux$raiseStackLimit': {'rawLoadInt': 2, 'rawStoreInt': 2},
 'std$pool$pool$attachIoPoolQueue': {'addrFromInt': 3},
 'std$pool$pool$peekResultSlot': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$pool$pool$peekResultSlotWord': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$pool$pool$poolWorkerLoop': {'indirect call': 1},
 'std$pool$pool$resultSlotAbortLocked': {'atomicLoad32': 1},
 'std$pool$pool$resultSlotCancelLocked': {'atomicLoad32': 1},
 'std$pool$pool$slotSpinLock': {'atomicCmpXchg32': 1},
 'std$pool$pool$slotSpinUnlock': {'atomicStore32': 1},
 'std$pool$pool$spawnOneShotTask::closure0': {'indirect call': 1},
 'std$process$process$appendBufBytes': {'rawLoadByte': 1},
 'std$process$process$childRaiseStackLimit': {'rawLoadInt': 2, 'rawStoreInt': 2},
 'std$process$process$loadU16': {'rawLoadByte': 2},
 'std$process$process$rawEnvMatchesKey': {'rawLoadByte': 2},
 'std$process$process$storeI16': {'rawStoreByte': 2},
 'std$process$process$storeI32': {'rawStoreByte': 4},
 'std$process$process$writeCString': {'rawStoreByte': 2},
 'std$process$process$writeEnvEntry': {'rawStoreByte': 4},
 'std$sync$channel$peekMpmcRing': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$sync$channel$peekMpmcRingWord': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$sync$channel$peekOneshotSlot': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$sync$channel$peekOneshotSlotWord': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$sync$locks$mutexLockAddr': {'atomicCmpXchg32': 2, 'atomicLoad32': 1, 'atomicRmw32': 2},
 'std$sync$locks$mutexTryLockAddr': {'atomicCmpXchg32': 1},
 'std$sync$locks$peekMutexInv': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$sync$locks$peekRwLockInv': {'atomicGhostRead': 1, 'atomic_invariant': 1},
 'std$sync$locks$rwReadLockAddr': {'atomicCmpXchg32': 1, 'atomicLoad32': 1},
 'std$sync$locks$rwTryReadAddr': {'atomicCmpXchg32': 1, 'atomicLoad32': 1},
 'std$sync$locks$rwTryWriteAddr': {'atomicCmpXchg32': 1},
 'std$sync$locks$rwWriteLockAddr': {'atomicCmpXchg32': 3, 'atomicLoad32': 1},
 'std$sync$locks$unlockMutex': {'atomicRmw32': 1},
 'std$sync$locks$unlockRead': {'atomicRmw32': 1},
 'std$sync$locks$unlockWrite': {'atomicStore32': 1},
 'std$sync$park$waitWordTimeoutWith': {'atomicLoad32': 2},
 'std$sync$park$waitWordWith': {'atomicLoad32': 2},
 'std$sync$thread$spawnWithBackend': {'indirect call': 1, 'threadSpawn': 2},
 'std$sys$alloc$allocThreadCache': {'rawStoreInt': 5},
 'std$sys$alloc$allocThreadExit': {'atomicLoad64': 3, 'atomicRmw64': 3, 'rawLoadInt': 5, 'rawStoreInt': 3},
 'std$sys$alloc$checkedFree': {'atomicCmpXchg64': 1, 'atomicRmw64': 1, 'rawLoadInt': 4},
 'std$sys$alloc$checkedLiveBlocks': {'atomicLoad64': 1},
 'std$sys$alloc$checkedResize': {'rawLoadInt': 4},
 'std$sys$alloc$checkedTryAlloc': {'atomicRmw64': 1, 'rawStoreInt': 6},
 'std$sys$alloc$drainThreadBin': {'rawLoadInt': 5, 'rawStoreInt': 3},
 'std$sys$alloc$recordGlobalAlloc': {'atomicLoad64': 4, 'atomicRmw64': 4, 'atomicStore64': 4},
 'std$sys$alloc$recordGlobalFree': {'atomicLoad64': 1, 'atomicRmw64': 1, 'atomicStore64': 1},
 'std$sys$alloc$refillThreadBin': {'rawLoadInt': 5, 'rawStoreInt': 9},
 'std$sys$alloc$slabAllLink': {'rawStoreInt': 3},
 'std$sys$alloc$slabAllUnlink': {'rawLoadInt': 2, 'rawStoreInt': 4},
 'std$sys$alloc$slabAvailLink': {'rawLoadInt': 1, 'rawStoreInt': 4},
 'std$sys$alloc$slabAvailUnlink': {'rawLoadInt': 3, 'rawStoreInt': 5},
 'std$sys$alloc$slabCreateLocked': {'rawStoreInt': 4},
 'std$sys$alloc$slabPopOneLocked': {'rawLoadInt': 10, 'rawStoreInt': 8},
 'std$sys$alloc$slabReturnOneLocked': {'rawLoadInt': 7, 'rawStoreInt': 9},
 'std$sys$alloc$systemFreeTls': {'atomicLoad64': 1, 'atomicStore64': 1, 'rawLoadInt': 5, 'rawStoreInt': 3},
 'std$sys$alloc$systemLiveSlabBytes': {'rawLoadInt': 2},
 'std$sys$alloc$systemReleaseChunks': {'rawLoadInt': 4, 'rawStoreInt': 1},
 'std$sys$alloc$systemTrimHeap': {'rawLoadInt': 5, 'rawStoreInt': 7},
 'std$sys$alloc$systemTryAllocTls': {'atomicLoad64': 4, 'atomicStore64': 4, 'rawLoadInt': 4, 'rawStoreInt': 6},
 'std$sys$alloc$systemTryResizeTls': {'rawLoadInt': 3, 'rawStoreInt': 4},
 'std$sys$alloc$unmapSlabList': {'rawLoadInt': 2},
 'std$sys$alloc$verifyCanary': {'rawLoadByte': 1},
 'std$sys$alloc$warmSlabTake': {'rawLoadInt': 4, 'rawStoreInt': 4},
 'std$sys$alloc$workerStatsCache': {'atomicStore64': 1, 'rawLoadInt': 1},
 'std$sys$allocstats$rtAllocStatsInterval': {'atomicLoad64': 1},
 'std$sys$allocstats$rtAllocStatsLargeBytes': {'atomicLoad64': 1},
 'std$sys$allocstats$rtAllocStatsLargeCalls': {'atomicLoad64': 1},
 'std$sys$allocstats$rtAllocStatsReset': {'atomicCmpXchg64': 1, 'atomicStore64': 9, 'rawLoadInt': 1},
 'std$sys$allocstats$rtAllocStatsTotal': {'atomicLoad64': 2, 'rawLoadInt': 1},
 'std$sys$allocstats$rtSetAllocStats': {'atomicCmpXchg64': 1, 'atomicRmw64': 1, 'atomicStore64': 1},
 'std$sys$allocstats$rtWorkerEpoch': {'atomicLoad64': 1},
 'std$sys$allocstats$rtWorkerSlot': {'atomicStore64': 1, 'syscall2': 1},
 'std$sys$allocstats$rtWorkerStat': {'atomicLoad64': 3},
 'std$sys$console$ioAppendByte': {'rawLoadInt': 2, 'rawStoreByte': 1, 'rawStoreInt': 1},
 'std$sys$console$ioAppendRange': {'rawLoadInt': 2, 'rawStoreInt': 1},
 'std$sys$console$ioBufGrow': {'rawLoadInt': 3, 'rawStoreInt': 10},
 'std$sys$console$ioHasWorkerBanner': {'rawLoadByte': 16, 'rawLoadInt': 2},
 'std$sys$console$putAscii': {'rawStoreByte': 1},
 'std$sys$console$putIntAscii': {'rawLoadByte': 1, 'rawStoreByte': 1},
 'std$sys$console$rtInprocWorkerExited': {'atomicLoad32': 1, 'atomicStore32': 1},
 'std$sys$console$rtReadByte': {'rawLoadByte': 2},
 'std$sys$console$rtReadByteIo': {'atomicLoad32': 3,
                                  'atomicStore32': 3,
                                  'rawLoadByte': 2,
                                  'rawLoadInt': 5,
                                  'rawStoreInt': 4},
 'std$sys$console$rtWriteByte': {'rawStoreByte': 1},
 'std$sys$console$rtWriteError': {'rawStoreByte': 1},
 'std$sys$directory$directoryNameLength': {'rawLoadByte': 1},
 'std$sys$directory$readDirectoryBatch': {'syscall3': 2},
 'std$sys$exit$ioPoolWorkerIndex': {'atomicLoad64': 2},
 'std$sys$exit$isIoPoolWorkerThread': {'atomicLoad64': 1, 'atomicRmw64': 2},
 'std$sys$exit$rtShutdownDefaultIoPool': {'atomicCmpXchg32': 1,
                                          'atomicCmpXchg64': 1,
                                          'atomicLoad64': 6,
                                          'atomicRmw32': 3,
                                          'atomicStore64': 3,
                                          'threadJoin': 1},
 'std$sys$exit$rtShutdownDefaultTimerDriver': {'atomicCmpXchg32': 1,
                                               'atomicCmpXchg64': 2,
                                               'atomicLoad64': 5,
                                               'atomicRmw32': 4,
                                               'atomicStore64': 2,
                                               'threadJoin': 1},
 'std$sys$exit$sysLinuxThreadJoin': {'atomicLoad32': 2, 'atomicLoad64': 2, 'atomicStore64': 1, 'rawLoadInt': 4},
 'std$sys$exit$waitIoPoolIdle': {'atomicLoad64': 2},
 'std$sys$io$rtArgByte': {'rawLoadByte': 1, 'rawLoadInt': 1},
 'std$sys$io$rtArgByteIo': {'atomicLoad32': 1},
 'std$sys$io$rtArgCountIo': {'atomicLoad32': 1},
 'std$sys$io$rtInitFromStack': {'rawLoadInt': 1},
 'std$sys$linux$pageAlloc': {'syscall6': 1},
 'std$sys$linux$pageFree': {'syscall2': 1},
 'std$sys$linux$pageProtect': {'syscall3': 1},
 'std$sys$linux$pageRemap': {'syscall4': 1},
 'std$sys$linux$rtLockAcquire': {'atomicCmpXchg32': 3, 'atomicRmw32': 1},
 'std$sys$linux$rtLockRelease': {'atomicRmw32': 1, 'atomicStore32': 2},
 'std$sys$linux$sysArchSetFs': {'syscall2': 1},
 'std$sys$linux$sysChdir': {'syscall1': 1},
 'std$sys$linux$sysClockGettime': {'syscall2': 1},
 'std$sys$linux$sysClockNanosleep': {'syscall4': 1},
 'std$sys$linux$sysClose': {'syscall1': 1},
 'std$sys$linux$sysDup2': {'syscall2': 2},
 'std$sys$linux$sysExecve': {'syscall3': 1},
 'std$sys$linux$sysExecveat': {'syscall5': 1},
 'std$sys$linux$sysExit': {'syscall1': 1},
 'std$sys$linux$sysFchmod': {'syscall2': 2},
 'std$sys$linux$sysFcntl': {'syscall3': 1},
 'std$sys$linux$sysFdatasync': {'syscall1': 2},
 'std$sys$linux$sysFork': {'syscall0': 1},
 'std$sys$linux$sysFstat': {'syscall2': 1},
 'std$sys$linux$sysFstatat': {'syscall4': 1},
 'std$sys$linux$sysFsync': {'syscall1': 2},
 'std$sys$linux$sysFtruncate': {'syscall2': 2},
 'std$sys$linux$sysFutexWait': {'syscall6': 1},
 'std$sys$linux$sysFutexWaitShared': {'syscall6': 1},
 'std$sys$linux$sysFutexWaitTimeout': {'syscall6': 1},
 'std$sys$linux$sysFutexWakeAll': {'syscall6': 1},
 'std$sys$linux$sysFutexWakeOne': {'syscall6': 1},
 'std$sys$linux$sysGetPid': {'syscall0': 1},
 'std$sys$linux$sysGetcwd': {'syscall2': 1},
 'std$sys$linux$sysGettid': {'syscall0': 1},
 'std$sys$linux$sysKill': {'syscall2': 1},
 'std$sys$linux$sysLseek': {'syscall3': 1},
 'std$sys$linux$sysMemfdCreate': {'syscall2': 1},
 'std$sys$linux$sysMkdir': {'syscall3': 1},
 'std$sys$linux$sysOpenAt': {'syscall4': 2},
 'std$sys$linux$sysOpenAtDir': {'syscall4': 2},
 'std$sys$linux$sysPipe2': {'syscall2': 1},
 'std$sys$linux$sysPoll': {'syscall3': 1},
 'std$sys$linux$sysPread': {'syscall4': 2},
 'std$sys$linux$sysPrlimit64': {'syscall4': 1},
 'std$sys$linux$sysPwrite': {'syscall4': 2},
 'std$sys$linux$sysRead': {'syscall3': 2},
 'std$sys$linux$sysReadlink': {'syscall3': 1},
 'std$sys$linux$sysRename': {'syscall4': 1},
 'std$sys$linux$sysRtSigpending': {'syscall2': 1},
 'std$sys$linux$sysRtSigprocmask': {'syscall4': 1},
 'std$sys$linux$sysRtSigtimedwait': {'syscall4': 2},
 'std$sys$linux$sysSchedYield': {'syscall0': 1},
 'std$sys$linux$sysStat': {'syscall2': 1},
 'std$sys$linux$sysSymlink': {'syscall3': 1},
 'std$sys$linux$sysUnlink': {'syscall3': 1},
 'std$sys$linux$sysUnlinkAt': {'syscall3': 1},
 'std$sys$linux$sysWait4': {'syscall4': 2},
 'std$sys$linux$sysWait4Once': {'syscall4': 1},
 'std$sys$linux$sysWrite': {'syscall3': 2},
 'std$sys$linux$sysWriteNoSigpipe': {'rawLoadInt': 2, 'rawStoreInt': 5},
 'std$sys$mem$cstrLen': {'rawLoadByte': 1},
 'std$sys$mem$memCopy': {'rawLoadByte': 2, 'rawLoadInt': 6, 'rawStoreByte': 2, 'rawStoreInt': 6},
 'std$sys$mem$memSet': {'rawStoreByte': 1, 'rawStoreInt': 5},
 'std$sys$mem$rtActiveThreads': {'atomicLoad64': 1},
 'std$sys$mem$rtHasActiveThreads': {'atomicLoad64': 1},
 'std$sys$mem$rtLoadWord': {'rawLoadInt': 1, 'runtimeState': 1},
 'std$sys$mem$rtMarkThreadExited': {'atomicRmw64': 1},
 'std$sys$mem$rtMarkThreadsStarted': {'atomicRmw64': 1, 'atomicStore64': 1},
 'std$sys$mem$rtScratchBuf': {'runtimeState': 1},
 'std$sys$mem$rtStderrBuf': {'runtimeState': 1},
 'std$sys$mem$rtStdinBuf': {'runtimeState': 1},
 'std$sys$mem$rtStdoutBuf': {'runtimeState': 1},
 'std$sys$mem$rtStoreWord': {'rawStoreInt': 1, 'runtimeState': 1},
 'std$sys$mem$rtWordAddr': {'runtimeState': 1},
 'std$sys$runtime$rtEntryFinish': {'runtimeProvided': 1},
 'std$sys$runtime$rtEntryFinishNoExit': {'runtimeProvided': 1},
 'std$sys$runtime$rtEntryStart': {'runtimeProvided': 1},
 'std$sys$runtime$rtGetArgc': {'runtimeProvided': 1},
 'std$sys$runtime$rtGetArgv': {'runtimeProvided': 1},
 'std$sys$runtime$rtSetArgs': {'runtimeProvided': 1},
 'std$sys$runtime$rtSetCheckedMode': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymAddrAllocTls': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymAddrFreeTls': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymAddrResizeTls': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymAllocThreadExit': {'rawLoadInt': 1, 'rawStoreInt': 2, 'runtimeProvided': 1},
 'std$sys$runtime$rtSymArgByteIo': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymArgCountIo': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymBoxFreeTls': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymBoxNewTls': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymFmodF32': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymFmodF64': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymInprocWorkerExited': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymLinuxThreadAllocStack': {'atomicStore32': 1, 'rawStoreInt': 6, 'runtimeProvided': 1},
 'std$sys$runtime$rtSymLinuxThreadFreeStack': {'rawLoadInt': 2, 'runtimeProvided': 1},
 'std$sys$runtime$rtSymLinuxThreadJoin': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymMarkThreadExited': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymMarkThreadsStarted': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymPrintF32Io': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymPrintF64Io': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymReadByteIo': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymUdiv128': {'rawStoreInt': 3, 'runtimeProvided': 1},
 'std$sys$runtime$rtSymWriteByteIo': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymWriteBytesIo': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymWriteErrorBytesIo': {'runtimeProvided': 1},
 'std$sys$runtime$rtSymWriteErrorIo': {'runtimeProvided': 1},
 'std$sys$sha256$readBe32Raw': {'rawLoadByte': 4},
 'std$sys$sha256$sha256CompressWith': {'rawLoadInt': 5, 'rawStoreInt': 2},
 'std$sys$sha256$sha256UpdateByteWith': {'rawStoreByte': 1},
 'std$sys$sha256$sha256UpdateRawWith': {'rawLoadByte': 1},
 'std$sys$sha256$writeWordHex': {'rawStoreByte': 1},
 'std$testing$tempdir$tempDir': {'atomicRmw64': 1}}
SEALED_BODIES = {}

COMPILER_BODIES = {'callE0Direct': {'threadJoin': 1},
 'compiler$os$os$bufToString': {'rawLoadByte': 1},
 'compiler$os$os$callDirectOneShot': {'atomicStore32': 1, 'rawLoadInt': 5, 'rawStoreInt': 8, 'threadJoin': 1},
 'compiler$os$os$callInprocWorkerRaw': {'atomicCmpXchg32': 1,
                                        'atomicLoad32': 3,
                                        'atomicStore32': 1,
                                        'rawLoadByte': 2,
                                        'rawLoadInt': 5,
                                        'rawStoreInt': 9},
 'compiler$os$os$findWorkerStdoutEndRaw': {'rawLoadByte': 2},
 'compiler$os$os$freeMailboxBuffers': {'rawLoadInt': 4, 'rawStoreInt': 6},
 'compiler$os$os$parseSmallDecRaw': {'rawLoadByte': 1},
 'compiler$os$os$pathIdentity': {'rawLoadInt': 2},
 'compiler$os$os$poisonInprocMailbox': {'atomicStore32': 1},
 'compiler$os$os$startInprocWorker': {'atomicLoad32': 2,
                                      'atomicStore32': 2,
                                      'rawStoreInt': 1,
                                      'threadJoin': 1,
                                      'threadSpawn': 1},
 'compiler$os$os$teardownWorkerHandles': {'atomicStore32': 1, 'threadJoin': 1},
 'maybeDumpPass': {'atomicRmw64': 1}}
def limits(budgets):
    """Flatten the schema so an absent measurement cannot look like a zero."""
    require(budgets["schema_version"] == 2, "unexpected performance schema")
    require(set(budgets["ir_units"]) == set(IR), "unexpected IR units")
    driver, corpus = budgets[DRIVER], budgets[CORPUS]
    require((driver['command'], driver['target']) == ('llvm', 'lib/validation/driver.tersus'),
            'driver workload changed')
    require(corpus['workers'] == 1 and corpus['args'] == ['test', '--shard', '1/16', 'tests/corpus/control.tests'],
            'corpus workload changed')
    require(set(driver['phases']) == {
        'fe_pkg_decls', 'fe_elaborate:validation', 'fe_lower:validation', 'link_merge', 'link_copies',
        'link_prune', 'emit_mono', 'emit_prune', 'opt_index', 'opt_borrow', 'opt_inline', 'opt_arith', 'ir_helpers',
    }, 'driver phases changed')
    require(set(corpus['phases']) == {
        'fe_pkg_decls', 'fe_elaborate', 'fe_lower', 'link_merge', 'link_copies', 'emit_mono',
    }, 'corpus phases changed')
    rows = {}
    for metric in ("rss_kb", "val_run_s"):
        caps = budgets["bootstrap_max_" + metric]
        require(set(caps) == set(UNITS), f"unexpected {metric} units")
        for unit, cap in caps.items():
            rows[f"{unit}.{metric}"] = (None, cap)
    for group, phases, metrics in (
        ("ir", budgets["ir_units"], ("bytes", "memcpy")),
        (DRIVER, budgets[DRIVER]["phases"], ("allocs", "bytes", "large")),
        (CORPUS, budgets[CORPUS]["phases"], ("allocs_per_inv", "bytes_per_inv")),
    ):
        require(phases, f"empty {group}")
        for name, fields in phases.items():
            require(set(fields) == {prefix + m for prefix in ("baseline_", "max_") for m in metrics},
                    f"unexpected metrics for {group}.{name}")
            for m in metrics:
                base = fields["baseline_" + m]
                require(type(base) is int and base >= 0, f"invalid baseline for {name}.{m}")
                rows[f"{group}.{name}.{m}"] = (base, fields["max_" + m])
    for key, (base, cap) in rows.items():
        require(type(cap) is int and cap >= (base or 0), f"invalid ceiling for {key}")
    return rows


def measure(compiler, budgets, rows, out):
    sys.path.insert(0, str(ROOT / "scripts"))
    import perf_guard

    out.mkdir(parents=True, exist_ok=True)
    actual = {}
    failures = []

    def guard(label, *args):
        with (out / (label + ".log")).open("w") as log:
            run = subprocess.run([sys.executable, ROOT / "scripts/perf_guard.py", *args],
                                 cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, timeout=1800)
        if run.returncode:
            failures.append(label)

    paths = [out / (unit + ".ll") for unit in IR]
    for unit, path in zip(UNITS, paths):
        print(f"Profiling {unit}...", flush=True)
        profile = out / f"prof-{unit}.log"
        with tempfile.TemporaryDirectory(dir=out) as cache, profile.open("w") as log:
            env = dict(os.environ, TERSUS_PROFILE="1", TERSUS_CACHE_DIR=cache, LC_ALL="C")
            subprocess.run(["/usr/bin/time", "-v", compiler, "bootstrap", "--emit-unit", unit, path],
                           cwd=ROOT, env=env, stderr=log, timeout=1800, check=True)
        guard("summary-" + unit, "summarize-unit", unit, profile)
        phases, rss = perf_guard.parse_prof_output(profile.read_text())
        require(rss and "val_run" in phases, f"missing profile counters in {profile}")
        actual[unit + ".rss_kb"] = rss
        actual[unit + ".val_run_s"] = phases["val_run"]["ms"] / 1000

    subprocess.run([compiler, "bootstrap", "--combine-seed", *paths], cwd=ROOT, check=True, timeout=300)
    guard("check-ir", "check-ir", *paths)
    for unit, path in zip(IR, paths):
        actual[f"ir.{unit}.bytes"] = path.stat().st_size
        actual[f"ir.{unit}.memcpy"] = perf_guard.count_memcpy(path)
    stats = out / "alloc.json"
    stats.unlink(missing_ok=True)
    guard("check-alloc", "check-alloc", compiler, "--stats-json", stats)
    totals = json.loads(stats.read_text())
    for group in (DRIVER, CORPUS):
        for phase in budgets[group]["phases"]:
            counts = totals[group][phase]
            for m in ("allocs", "bytes", "large"):
                if group == DRIVER:
                    actual[f"{group}.{phase}.{m}"] = counts[m]
                elif m != "large":
                    actual[f"{group}.{phase}.{m}_per_inv"] = counts[m] // counts["count"]
    report = {}
    for key, (_, cap) in rows.items():
        value = actual[key]
        gap = round(cap - value, 3)
        report[key] = dict(measured=value, ceiling=cap, remaining=gap)
        print(f"{key}: {value} / {cap}, remaining {gap}")
        if gap < 0:
            failures.append(key)
    (out / "headroom.json").write_text(json.dumps(report, indent=2) + "\n")
    require(not failures, f"performance guard failed: {failures}; see {out}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--measure-bootstrap", action="store_true", help="run the separate cold bootstrap ledger")
    parser.add_argument("--full-compiler", action="store_true", help="elaborate the entire compiler including the entry unit")
    parser.add_argument("--verbose", action="store_true", help="show each defining body")
    parser.add_argument("--print-tables", action="store_true",
                        help="print the measured body tables for review instead of failing on a difference")
    parser.add_argument("--out", type=Path, help="bootstrap reports directory (default: a new temporary directory)")
    args = parser.parse_args()
    global PRINT_TABLES
    PRINT_TABLES = args.print_tables
    compiler = args.compiler.resolve(strict=True)
    budgets = json.loads((ROOT / "bootstrap/perf_budgets.json").read_text())
    rows = limits(budgets)
    if args.measure_bootstrap:
        out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix='sync-baseline-'))
        print(f'Bootstrap ledger: {out}')
        measure(compiler, budgets, rows, out)
        return
    # The worker entry bypasses the CLI's raiseSelfStack().
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    stack = 256 << 20
    if hard != resource.RLIM_INFINITY:
        stack = min(stack, hard)
    if soft != resource.RLIM_INFINITY and soft < stack:
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
    print('Compiler: full F0' if args.full_compiler else 'Compiler: OS F0 + entry-site source projection')
    cache, modules = std_cache(compiler)
    with ThreadPoolExecutor(max_workers=1) as pool, tempfile.TemporaryDirectory() as tmp:
        # In CI the std catalog is prewarmed. On a cold run llvm creates it.
        worker = None
        if (cache / 'READY').is_file():
            worker = pool.submit(compiler_mir, compiler, cache, args.full_compiler)
        proc = subprocess.run([compiler, 'llvm', '-'], input=FIXTURE, cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, check=True, timeout=300,
                              env=dict(os.environ, TERSUS_DUMP_PASS_DIR=tmp))
        # A cold validator build can leave additional pass dumps.
        linked = [p for p in Path(tmp).glob('*_em_check-spawns.req')
                  if b'\nfunction "clean" params ' in p.read_bytes()]
        require(len(linked) == 1, f'expected one linked injection MIR, got {linked}')
        check_classification()
        check_identity_gate()
        injection(linked[0].read_text())
        runtime(proc.stdout)
        require((cache / 'READY').is_file(), f'missing active std cache: {cache}')
        result = worker.result() if worker else compiler_mir(compiler, cache, args.full_compiler)
        inventory(cache, modules, result, args.verbose)
    print(f"Historical gaps ({budgets['baseline_commit']}); NOT measured headroom")
    for key, (base, cap) in rows.items():
        print(f"{key}: ceiling={cap}, gap={cap - base if base is not None else 'n/a'}")


if __name__ == "__main__":
    main()
