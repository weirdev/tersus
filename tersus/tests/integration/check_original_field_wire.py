#!/usr/bin/env python3
"""Check F0's original fields and the real package handoff, finish, writer and reader.

From tersus/, build original_field_wire.tersus with --package-root for compiler,
data and mir. Pass the compiler and that helper as arguments. For an isolated
frontend build, --frontend takes the standalone lib/elaborate/elaborate.tersus.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from check_bound_region_sites import invoke, only, require


def probe(reply, helper, field, tmp):
    lines = reply.decode().splitlines()
    row = only([line for line in lines if line.startswith('originalfields ')], field)
    match = re.fullmatch(
        rf'originalfields 1 1 (\d+) 0 "{field}" (\d+) closed named "std\$core\$types\$List" 2 type int region rsys', row)
    require(match, f'{field}: unexpected original field: {row}')
    decl, owner = match.groups()
    user = lines[lines.index('module "app" none' if field == 'nums' else 'module "" none'):]
    name = only([m[1] for line in user if (m := re.match(rf'def {decl} closure_struct "(\$closure\$\d+)" ', line))], field)
    require(any(line.startswith(f'def {owner} fn "run" ') for line in user), f'{field}: wrong enclosing definition')
    require(f'struct "{name}" 1 "{field}" named "std$core$types$List" 1 type int' in user,
            f'{field}: missing compact field declaration')
    if field == 'nums':
        require(f'instance "app$jobs$jobs$makeJob[{name}]" "app$jobs$jobs$makeJob" 1 type named "{name}" 0' in user,
                'wrong cross-module closure argument')
    else:
        require(f'function "{name}$body" params 1 1 returns some int sizeparams 0 typeparams 0 borrowed 1 1' in user,
                'not the shared receiver')
    path = tmp / 'reply'
    path.write_bytes(reply)
    checked = subprocess.run([helper, path], capture_output=True, timeout=60)
    require(checked.returncode == 0 and checked.stdout == (row + '\n').encode(),
            f'{field}: round-trip failed: {checked.returncode}: {checked.stderr!r} {checked.stdout!r}')
    suffix = row.split(' ', 3)[3]
    for bad in (row.replace('fields 1 1', 'fields 2 1'), row.replace('fields 1 1', 'fields 1 2'),
                row.replace('fields 1 1', 'fields 1 2') + ' ' + suffix, row + ' trailing',
                row.replace(f' {decl} 0 "', f' {owner} 0 "'), row.replace(f' 0 "{field}"', f' 1 "{field}"'),
                row.replace(f'"{field}"', '"other"'), row.replace(' closed ', ' unknown '),
                row.replace('2 type int region rsys', '1 type int'), row.replace('type int', 'type bool'),
                row.replace('region rsys', 'region rparam "r"')):
        require(bad != row, 'ineffective negative fixture')
        path.write_bytes(reply.replace(row.encode(), bad.encode()))
        rejected = subprocess.run([helper, path], capture_output=True, timeout=60)
        require(rejected.returncode == 3 and b'could not read lowered proof MIR' in rejected.stderr,
                f'{field}: not rejected by the proof reader: {bad}: {rejected.stderr!r}')
    print(f'{field}: {row}; framed handoff, finish, read/write, stripping and malformed cases passed')


def check(args, tmp, field):
    corpus = Path('tests/corpus/send_closure_once.tests').read_bytes()
    if field == 'nums':
        case = corpus.split(b'CASE SendClosureOnce / generic producer and queue', 1)[1].split(b'\nEND', 1)[0]
        for m in re.finditer(rb'^FILE (app/[\w/.]+) (\d+)\n', case, re.M):
            path = tmp / m[1].decode()
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(case[m.end():m.end() + int(m[2])])
        cmd = ('--package-root', f'app={tmp}/app', 'mir', tmp / 'app/main.tersus')
        marker = b'makeJob(move fn'
    else:
        case = corpus.split(b'CASE SendClosureOnce / thin function and owned shared', 1)[1]
        m = re.search(rb'^SOURCE (\d+)\n', case, re.M)
        path = tmp / 'shared.tersus'
        path.write_bytes(case[m.end():m.end() + int(m[1])])
        cmd = ('mir', path)
        marker = b'let shared:'
    dump = tmp / 'passes'
    dump.mkdir()
    mir = invoke(args.compiler, '0', cmd, dump=dump)
    require(b'originalfields ' not in mir.stdout, 'original fields escaped into regular MIR')
    request = only([p for p in dump.glob('*_fe_elaborate.req') if marker in p.read_bytes()], field)
    if args.frontend:
        out = subprocess.run([args.frontend, 'worker'], input=request.read_bytes() + b'end-request\n',
                             capture_output=True, check=True, timeout=120).stdout
        require(out.startswith(b'tersus-worker 1\n') and out.endswith(b'\x1e0\n'), 'bad worker framing')
        reply = out[len(b'tersus-worker 1\n'):-3]
    else:
        reply = invoke(args.compiler, '0', ('replay-pass', 'fe', request, '-o', '-')).stdout
    probe(reply, args.helper, field, tmp)
    if args.check_linked:
        proof_cmd = (*cmd[:-1], '--ghost-data', cmd[-1])
        for mode in ('0', '1'):
            proof = invoke(args.compiler, mode, proof_cmd).stdout.decode()
            proof_file = tmp / 'linked-proof.req'
            proof_file.write_text('pass link\nenvironments\n' + proof)
            parsed = invoke(args.compiler, mode, ('replay-pass', 'em', proof_file, '-o', '-')).stdout
            require(b'originalfields ' in parsed, f'{field}: mode {mode}: linked field failed proof-MIR readback')
            linked = only([line for line in proof.splitlines() if line.startswith('originalfields ')],
                          f'{field}: mode {mode}: linked field')
            m = re.fullmatch(
                rf'originalfields 1 1 (\d+) 0 "{field}" (\d+) closed named "std\$core\$types\$List" 2 type int region rsys',
                linked)
            require(m, f'{field}: mode {mode}: unexpected linked field: {linked}')
            decl, owner = m.groups()
            require(re.search(rf'^def {decl} closure_struct "\$closure\$\d+" ', proof, re.M)
                    and re.search(rf'^def {owner} fn "run" ', proof, re.M),
                    f'{field}: mode {mode}: linked definition mismatch')
            require(b'originalfields ' not in invoke(args.compiler, mode, cmd).stdout,
                    f'{field}: mode {mode}: original fields leaked into ordinary MIR')
        print(f'{field}: original field survived both link/copy routes', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', type=Path)
    parser.add_argument('helper', type=Path)
    parser.add_argument('--frontend', type=Path)
    parser.add_argument('--check-linked', action='store_true')
    args = parser.parse_args()
    args.compiler = args.compiler.resolve()
    args.helper = args.helper.resolve()
    for field in ('nums', 'xs'):
        with tempfile.TemporaryDirectory() as tmp:
            check(args, Path(tmp), field)
