#!/usr/bin/env python3
"""Opt-in E0 overlay: replay a real writer's MIR through the direct dispatcher."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile


SOURCE = '''struct Parcel<T> { value: T };
impl<U> Drop for Parcel<U> {
    fn drop(self: Self) -> Int { writeByte(68); return 0; };
};
fn release<T>(p: Parcel<T>) -> Int { return 42; };
return release(Parcel<Int> { value: 7 });
'''

# Importing emit.tersus as a library is not allowed: replace only its CLI entry.
IMPORTS = '''import mir::full::read { readFullMetadata };
import mir::full::handoff { e0ReqProgram };
'''
ENTRY = '''let Option::Some { value: rows } = readEmitterInput().out else { return 11; };
let Option::Some { value: p } = readFullMetadata(&rows, 2, true).out else { return 12; };
res = runE0DirectDispatch(e0ReqProgram(1, p));
if res.ok && res.code = 0 { return 0; };
if !res.ok && res.code = 1 && res.error.eqStr("unsupported ownership extension in direct MIR request") { return 1; };
res.error.printError();
return 13;
'''


def main():
    compiler = str(Path(sys.argv[1] if len(sys.argv) > 1 else './tersus').resolve())
    root = Path.cwd()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source = tmp / 'source.tersus'
        source.write_text(SOURCE)
        dump = tmp / 'dump'
        dump.mkdir()
        result = subprocess.check_output([compiler, '--freestanding-checked', 'run', source],
                                         env=dict(os.environ, TERSUS_DUMP_PASS_DIR=str(dump)))
        if result != b'D42\n':
            raise RuntimeError(f'ordinary custom Drop did not run exactly once: {result!r}')
        (legacy,) = [p.read_text() for p in dump.glob('*_em_finish-lowered.req')
                     if '\ngeneric "Parcel" ' in p.read_text()]
        lines = legacy.splitlines()
        owner, = [i for i, line in enumerate(lines) if line.startswith('owned "Parcel" ')]
        drops, = [i for i, line in enumerate(lines) if line.startswith('drops ')]
        if lines[drops].count(' "Parcel"') != 1:
            raise RuntimeError('missing nominal Drop in control')
        tag, count, values = lines[drops].split(' ', 2)
        lines[drops] = (f'{tag} {int(count) - 1} {values}').replace(' "Parcel"', '')
        lines[owner] += ' dropif 1 0'
        candidate = '\n'.join(lines) + '\n'
        mir = tmp / 'mir'
        shutil.copytree(root / 'lib/mir', mir)
        entry = mir / 'emit/emit.tersus'
        before, marker, _ = entry.read_text().partition('\nif argCount() < 0 {')
        if not marker:
            raise RuntimeError('emitter CLI entry not found')
        entry.write_text(IMPORTS + before + '\n' + ENTRY)
        binary = tmp / 'dispatch'
        subprocess.run([compiler, '-O1', '--package-root', f'data={root}/lib/data',
                        '--package-root', f'mir={mir}', '--freestanding-checked',
                        'build', entry, '-o', binary], check=True)
        for text, expected in [(legacy, b'0\n'), (candidate, b'1\n')]:
            got = subprocess.check_output([binary], input=text.encode())
            if got != expected:
                raise RuntimeError(f'dispatch result {got!r}, expected {expected!r}')
        print('PASS: ordinary D42, producer MIR accepted, conditional metadata decoded but direct E0 refused')


if __name__ == '__main__':
    main()
