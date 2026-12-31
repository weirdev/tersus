#!/usr/bin/env python3
"""Opt-in checked F0 printer / C1 handoff round trip, without changing source eligibility."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / 'tests/integration'
HEADER = b'tersus-elaborated 1\n'


def frames(output):
    if not output.endswith(b'end\n0\n'):
        raise RuntimeError(f'F0 fixture failed: {output[-200:]!r}')
    pieces = output[:-2].split(HEADER)
    if len(pieces) != 15 or pieces[0]:
        raise RuntimeError('expected four cases from three printers, then two output refusals')
    replies = []
    for start in range(1, 13, 3):
        cached, stream, mapped = pieces[start:start + 3]
        if cached != stream or cached != mapped:
            raise RuntimeError(f'F0 printers disagree on case {len(replies)}')
        replies.append(HEADER + cached)
    if pieces[-2] != pieces[-1]:
        raise RuntimeError('streaming output refusals disagree')
    replies.append(HEADER + pieces[-1])
    ordinary, synthetic, refused, absent, late = replies
    ast = ordinary.split(b'\nownership\n', 1)[1]
    count, data = ast.split(b'\n', 1)
    if count != f'data {len(data.splitlines()) - 1}'.encode() or not data.endswith(b'end\n'):
        raise RuntimeError('ordinary ownership frame changed')
    for failure in (refused, late):
        if b'\nmir refused ' not in failure or not failure.endswith(b'\nownership\n' + ast):
            raise RuntimeError('lowering refusal changed ordinary ownership')
    if absent != ordinary.split(b'\nownership\n', 1)[0] + b'\nend\n':
        raise RuntimeError('missing and checked facts must differ')
    trailer = (b'\nownership\n' + count + b' dropif 2\n' + data[:-4] +
               b'"app$caps$types$Cart" dropif 2 0 1\n"app$caps$types$Shell" dropif 1 0\nend\n')
    if not synthetic.endswith(trailer):
        raise RuntimeError('incorrect conditions or changed ownership AST')
    return replies


def main():
    compiler = Path(sys.argv[1] if len(sys.argv) > 1 else './tersus').resolve()
    common = [compiler, '-O1', '--freestanding-checked', '--package-root', f'data={ROOT}/lib/data']
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        overlay = tmp / 'elaborate'
        shutil.copytree(ROOT / 'lib/elaborate', overlay)
        module = overlay / 'elaborate.tersus'
        before, marker, _ = module.read_text().partition('if argCount() < 0 { dKeepF0')
        if not marker:
            raise RuntimeError('missing F0 CLI entry')
        module.write_text(before)
        shutil.copyfile(TESTS / 'impl_header_fixture.tersus', overlay / 'implheaderfixture.tersus')
        shutil.copyfile(TESTS / 'drop_producer.tersus', overlay / 'main.tersus')
        raw = subprocess.check_output(common + ['--package-root', f'parser={ROOT}/lib/parser',
                                                '--package-root', f'elaborate={overlay}',
                                                'run', overlay / 'main.tersus'], cwd=ROOT)
        inputs = []
        for index, reply in enumerate(frames(raw)):
            path = tmp / f'{index}.reply'
            path.write_bytes(reply)
            inputs.append(path)
        result = subprocess.check_output(common + ['--package-root', f'mir={ROOT}/lib/mir',
                                                   '--package-root', f'compiler={ROOT}/compiler',
                                                   'run', TESTS / 'drop_producer_handoff.tersus', *inputs], cwd=ROOT)
        if result != b'0\n':
            raise RuntimeError(f'C1 rejected the expected transport behavior: {result!r}')
    print('PASS: three F0 paths agree; C1 retained both synthetic conditions and blocked execution')


if __name__ == '__main__':
    main()
