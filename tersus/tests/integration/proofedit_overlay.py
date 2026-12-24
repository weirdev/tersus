#!/usr/bin/env python3
"""Run the source overlay test without importing the compiler CLI entry as a module."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


REPO = Path(__file__).resolve().parents[2]


def main():
    binary = Path(sys.argv[1]).resolve()
    compiler = REPO / 'compiler'
    fixture = Path(__file__).with_suffix('.tersus').resolve()
    # Importing a flat compiler module requires a package without compiler.tersus,
    # because that file has top-level entry-point statements rather than only declarations.
    with tempfile.TemporaryDirectory(prefix='tersus-proofedit-') as tmp:
        package = Path(tmp)
        for file in ('package.tersus', 'proofedit.tersus'):
            shutil.copyfile(compiler / file, package / file)
        for directory in ('capture', 'os'):
            shutil.copytree(compiler / directory, package / directory)
        subprocess.run([
            str(binary), '--repo-root', str(REPO),
            '--package-root', f'data={REPO / "lib" / "data"}',
            '--package-root', f'compiler={package}',
            '--freestanding-checked', 'run', str(fixture),
        ], cwd=REPO, check=True)


if __name__ == '__main__':
    main()
