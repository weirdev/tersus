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

ROOT = Path(__file__).resolve().parents[2]
UNITS = ("compiler", "frontend", "emitter")
IR = (*UNITS, "tersus")
DRIVER = "alloc_workload"
CORPUS = "corpus_workload"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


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

    print('Static LLVM sites, unique reachable bodies:', ' / '.join(OPCODES))
    result = {}
    for method, control in TARGETS.items():
        roots = [n for n in costs if re.fullmatch(r'"fn\.' + re.escape(method) + r'(?:<Int>|\[Int, \$closure\$\d+, Int\])"', n)]
        require(len(roots) == 1, f'expected one {method}, found {roots}')
        current, target = total(roots[0]), total(f'"fn.{control}"')
        print(f'{method}: {current} vs {target}')
        result[control] = (current, target)
    require(result == {
        'controlMutex': ((3, 3, 4, 0, 0, 0, 42), (3, 2, 3, 0, 0, 0, 25)),
        'controlRead': ((1, 2, 4, 0, 0, 0, 50), (1, 1, 3, 0, 0, 0, 25)),
        'controlWrite': ((0, 4, 4, 1, 0, 0, 51), (0, 3, 3, 1, 0, 0, 24)),
        'controlClone': ((0, 1, 1, 0, 0, 0, 13), (1, 0, 0, 0, 0, 0, 0)),
        'controlDrop': ((0, 1, 1, 0, 0, 0, 28), (1, 0, 0, 0, 1, 0, 0)),
        'controlUpgrade': ((0, 1, 1, 0, 0, 0, 14), (0, 1, 1, 0, 0, 0, 0)),
    }, 'sync IR changed; review the helper closure and update the ledger')


# Wire identities, not spellings found in comments, strings or diagnostics.
BLOCK = {'blockAssume': 'Block::assumeRaw', 'blockResized': 'Block::assumeResized',
         'blockAssumeShared': 'Block::assumeShared', 'blockRetire': 'Block::retire'}
INTRINSIC = re.compile(r'raw(?:Load|Store)\w+|atomic(?:Load|Store|CmpXchg|Rmw)\d+|atomicFence|'
                       r'atomicGhost\w+|syscall[0-6]|refAddr|addrFromInt|addrFillRaw|runtimeState|'
                       r'threadSpawn|threadJoin|spawnTask|joinTask')
WAKER = '<std$task$task$Waker>::fromRaw'


class Audit:
    def __init__(self):
        self.sites = defaultdict(Counter)
        self.edges = defaultdict(set)
        self.generated = {}
        self.units = {}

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
        for line in code.splitlines():
            if line.startswith(('function ', 'main ')):
                current = line.split('"')[1]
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
                current = None
            elif current is not None:
                if line.startswith('fnmeta '):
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
                elif line.startswith(('assign ', 'call ')):
                    # Include address-taken callbacks as potential edges. A
                    # dynamic dispatch is itself a boundary, never an empty set.
                    closure = re.match(r'assign \d+ makedata "([^"]+)"', line)
                    if closure and closure[1] in closures:
                        self.edges[current].add(closure[1] + '$body')
                    for dest in re.findall(r'\bconst fn "([^"]+)"', line):
                        self.edges[current].add(dest)
                        if dest == WAKER:
                            self.sites[current]['Waker::fromRaw'] += 1
                    if line.startswith('call ') and not line.startswith('call const fn '):
                        self.sites[current]['indirect call'] += 1
                    op = re.match(r'assign (\d+) listop (\w+) ', line)
                    if op:
                        kind = op[2]
                        if kind == 'addrResize':
                            resize = op[1]
                        elif kind == 'blockResized' and resize and f' copy {resize} ' in line:
                            self.sites[current]['Addr::resize result'] += 1
                            resize = None
                        elif kind in BLOCK or INTRINSIC.fullmatch(kind):
                            self.sites[current][BLOCK.get(kind, kind)] += 1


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
                if not INTRINSIC.fullmatch(op):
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
    expected = {
        'assume': 2, 'axiom': 0, 'extern fn': 0, 'Block::assumeRaw': 10, 'Block::assumeShared': 0,
        'Block::assumeResized': 9, 'Block::retire': 9, 'Addr::resize result': 1,
        'rawLoadByte': 57, 'rawLoadInt': 206, 'rawStoreByte': 23, 'rawStoreInt': 215,
        'addrFillRaw': 1, 'addrFromInt': 21, 'refAddr': 18, 'Waker::fromRaw': 1,
        'atomicLoad32': 33, 'atomicLoad64': 56, 'atomicStore32': 18, 'atomicStore64': 32,
        'atomicRmw32': 53, 'atomicRmw64': 60, 'atomicCmpXchg32': 28, 'atomicCmpXchg64': 22,
        'atomicFence': 5, 'atomic_invariant': 54, 'local_invariant': 18, 'atomicGhostDeposit': 29,
        'atomicGhostRead': 14, 'atomicGhostSwap': 7, 'indirect call': 14, 'runtimeProvided': 31,
        'runtimeState': 7, 'spawnTask': 3, 'joinTask': 4, 'threadSpawn': 3, 'threadJoin': 8,
        **{f'syscall{i}': n for i, n in enumerate((4, 7, 17, 16, 19, 1, 6))},
    }
    require(dict(total) == expected, 'trust inventory changed; inspect --verbose --full-compiler')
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
    parser.add_argument("--out", type=Path, help="bootstrap reports directory (default: a new temporary directory)")
    args = parser.parse_args()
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
