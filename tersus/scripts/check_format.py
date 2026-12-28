#!/usr/bin/env python3
import argparse
import os
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description='Check the Tersus files changed since BASE.')
    parser.add_argument('formatter', type=Path)
    parser.add_argument('base')
    args = parser.parse_args()

    root = Path(os.fsdecode(subprocess.check_output(['git', 'rev-parse', '--show-toplevel']).rstrip(b'\n')))
    formatter = args.formatter.resolve()
    changed = subprocess.check_output(
        ['git', 'diff', '--no-ext-diff', '--no-renames', '--name-only', '--diff-filter=AMT',
         '-z', args.base, 'HEAD', '--', '*.tersus'], cwd=root)
    paths = [os.fsdecode(path) for path in changed.split(b'\0') if path]
    failures = 0
    for path in paths:
        source = root / path
        if source.is_symlink() or not source.is_file():
            print(f'fmt: expected a regular file: {path!r}', file=sys.stderr)
            failures += 1
        elif subprocess.run([formatter, 'fmt', '--check', '--', path], cwd=root).returncode:
            failures += 1
    if failures:
        print(f'Formatting failed for {failures} of {len(paths)} changed Tersus files. '
              'Run tersus fmt --write on files that need formatting.', file=sys.stderr)
        return 1
    print(f'Formatting passed for {len(paths)} changed Tersus files.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
