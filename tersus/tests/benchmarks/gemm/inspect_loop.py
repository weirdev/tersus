"""Check the flat-list tile update in LLVM's post-vectorizer function dumps."""
import re


LABEL = r'(?:[\w.$-]+|"[^"\n]+")'
VALUE = r'%[\w.$-]+'
FP = r'(?:double|<[0-9]+ x double>)'


def dependencies(start, definitions):
    seen = set()
    todo = [start]
    while todo:
        value = todo.pop()
        if value not in seen:
            seen.add(value)
            todo.extend(re.findall(VALUE, definitions.get(value, '')))
    return seen


def tile_update(text, counter):
    """Follow C = C + A[k] * B[k] from the store, not just opcode counts."""
    defs = dict(re.findall(rf'({VALUE}) = (.+)', text))

    def load(value, ty):
        match = re.match(rf'load {ty}, ptr ({VALUE})', defs.get(value, ''))
        return match[1] if match else None

    def operands(value, op, ty):
        match = re.match(rf'{op} {ty} ({VALUE}), ({VALUE})', defs.get(value, ''))
        if match:
            yield match[1], match[2]
            yield match[2], match[1]

    def scalar_input(value, ty):
        if ty == 'double':
            return load(value, ty)
        shuffle = re.match(rf'shufflevector {ty} ({VALUE}), .*zeroinitializer', defs.get(value, ''))
        if shuffle:
            insert = re.match(rf'insertelement {ty} (?:poison|undef), double ({VALUE}), i\d+ 0',
                              defs.get(shuffle[1], ''))
            if insert:
                return load(insert[1], 'double')
        return None

    found = set()
    for ty, result, dest in re.findall(rf'store ({FP}) ({VALUE}), ptr ({VALUE})', text):
        if counter in dependencies(dest, defs):
            continue
        for old, product in operands(result, 'fadd', ty):
            if load(old, ty) != dest:
                continue
            for x, y in operands(product, 'fmul', ty):
                a, b = scalar_input(x, ty), load(y, ty)
                if a and b and a != b and all(counter in dependencies(p, defs) for p in (a, b)):
                    found.add(ty)
    return found


def control_flow(blocks):
    # Ignore dead arms of constant branches, including LLVM's vector epilogue test.
    edges, conditions = {}, {}
    for label, body in blocks.items():
        targets = re.findall(rf'label %({LABEL})', body)
        branch = re.search(r'br i1 ([^,]+),', body)
        if branch and branch[1] in ('true', 'false'):
            targets = [targets[branch[1] == 'false']]
        elif branch:
            conditions[label] = branch[1]
        edges[label] = targets
    # Keep only live edges. Without the backedges a scalar sibling can't reach
    # the vector preheader by going around an enclosing tile loop.
    preds = {b: set() for b in blocks}
    forward = {b: set() for b in blocks}
    active, visited = set(), set()

    def visit(block):
        visited.add(block)
        active.add(block)
        for dst in edges[block]:
            preds[dst].add(block)
            if dst not in active:
                forward[dst].add(block)
            if dst not in visited:
                visit(dst)
        active.remove(block)

    visit(next(iter(blocks)))
    return edges, preds, forward, {b: c for b, c in conditions.items() if b in visited}


def ancestors(start, preds, stop=None):
    seen = {stop} if stop is not None else set()
    todo = [start]
    while todo:
        block = todo.pop()
        if block not in seen:
            seen.add(block)
            todo.extend(preds[block])
    return seen


def counted_loops(blocks, edges, preds, conditions, defs):
    for latch, condition in conditions.items():
        test = re.fullmatch(rf'icmp (?:eq|ne) i64 ({VALUE}), 32', defs.get(condition, ''))
        if not test:
            continue
        step = re.fullmatch(rf'add (?:nuw |nsw )*i64 ({VALUE}), [1-9]\d*', defs.get(test[1], ''))
        if not step:
            continue
        for header in edges[latch]:
            phi = defs.get(step[1], '')
            if not phi.startswith('phi i64 ') or f'{step[1]} = {phi}' not in blocks[header]:
                continue
            if not re.search(rf'\[ {re.escape(test[1])}, %{re.escape(latch)} \]', phi):
                continue
            loop = ancestors(latch, preds, header)
            if len(loop.intersection(edges[latch])) == 1:
                yield header, latch, loop, step[1]


def overlap_checks(header, loop, edges, forward, conditions, defs):
    # A versioning check can select the vector preheader from outside kk.
    path = ancestors(header, forward)
    for block, cond in conditions.items():
        if block not in loop and not (block in path and len(path.intersection(edges[block])) == 1):
            continue
        # A size/overflow precheck may legitimately lead to a guarded fallback.
        # Pointer ranges and pointer distances instead select on aliasing.
        if any(re.match(r'icmp u\w+ ptr |ptrtoint ptr ', defs.get(v, ''))
               for v in dependencies(cond, defs)):
            yield block


def inspect_loops(dump):
    results = []
    for function, body in re.findall(r'^define [^\n]*?@(' + LABEL + r')\(.*?\{\n(.*?)^}', dump, re.M | re.S):
        if not re.fullmatch(r'(?:fn\.gemm|fn\.mainBench|tersus_main)(?:\.llvm\.\d+)?', function.strip('"')):
            continue
        parts = re.split(r'^(' + LABEL + r'):', body, flags=re.M)
        blocks = dict(zip(parts[1::2], parts[2::2]))
        if parts[0].strip():
            blocks = {'<entry>': parts[0], **blocks}
        defs = dict(re.findall(rf'({VALUE}) = (.+)', body))
        edges, preds, forward, conditions = control_flow(blocks)
        loops = list(counted_loops(blocks, edges, preds, conditions, defs))
        for header, latch, loop, counter in loops:
            updates = tile_update('\n'.join(blocks[b] for b in loop), counter)
            if not updates:
                continue
            packed = any(ty not in ('double', '<1 x double>') for ty in updates)
            latches = {end for _, end, inner, _ in loops if inner <= loop}
            guards = sorted((loop & conditions.keys()) - latches)
            overlap = sorted(overlap_checks(header, loop, edges, forward, conditions, defs))
            results.append(dict(function=function, header=header, packed=packed,
                                overlap_checks=overlap, extra_branches=guards,
                                fast=packed and not overlap and not guards))
    if not results:
        raise ValueError('could not identify a GEMM update in the ThinLTO vectorizer dump')
    return results
