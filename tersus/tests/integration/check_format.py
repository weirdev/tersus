#!/usr/bin/env python3
from pathlib import Path
import subprocess
import sys
import tempfile


CHECK = Path(__file__).resolve().parents[2] / 'scripts' / 'check_format.py'


def test_changed_files(compiler, root):
    def git(*args):
        return subprocess.check_output(['git', '-C', root, *args], text=True)

    def commit():
        git('add', '-A')
        git('-c', 'user.name=Format Test', '-c', 'user.email=fmt@example.com', 'commit', '-qm', 'test')
        return git('rev-parse', 'HEAD').strip()

    def check(base, expected_code, count):
        result = subprocess.run([sys.executable, CHECK, compiler, base], cwd=root / 'pkg',
                                capture_output=True, timeout=20)
        assert result.returncode == expected_code, result
        assert f'{count} changed Tersus files' in (result.stdout + result.stderr).decode(), result
        return result

    git('init', '-q')
    (root / 'pkg').mkdir()
    unformatted = b'return 1;// comment\n'
    formatted = b'return 1;  // comment\n'
    (root / 'unchanged.tersus').write_bytes(unformatted)
    (root / 'delete.tersus').write_bytes(unformatted)
    (root / 'rename.tersus').write_bytes(unformatted)
    (root / 'modify.tersus').write_bytes(b'return 0;\n')
    base = commit()
    check(base, 0, 0)

    (root / 'delete.tersus').unlink()
    git('mv', 'rename.tersus', 'renamed.tersus')
    (root / 'modify.tersus').write_bytes(unformatted)
    added = root / '-new line\n.tersus'
    added.write_bytes(unformatted)
    (root / 'pkg' / 'package.tersus').write_bytes(b'noPrelude = true;// marker\n')
    (root / 'example.tests').write_bytes(unformatted)
    commit()
    result = check(base, 1, 4)
    assert b'failed for 4 of 4' in result.stderr, result
    assert added.read_bytes() == unformatted

    for path in (root / 'renamed.tersus', root / 'modify.tersus', added):
        path.write_bytes(formatted)
    (root / 'pkg' / 'package.tersus').write_bytes(b'noPrelude = true;  // marker\n')
    formatted_head = commit()
    check(base, 0, 4)

    added.unlink()
    added.symlink_to('unchanged.tersus')
    (root / 'unsupported.tersus').write_bytes(b'{\n')
    commit()
    result = check(formatted_head, 1, 2)
    assert b'expected a regular file' in result.stderr, result
    assert b'skipped unsupported source' in result.stderr, result

    missing_base = subprocess.run([sys.executable, CHECK, compiler, '0' * 40], cwd=root,
                                  capture_output=True, timeout=20)
    assert missing_base.returncode != 0, missing_base


if __name__ == '__main__':
    compiler = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix='tersus-format-check-') as directory:
        test_changed_files(compiler, Path(directory))
    print('PASS check_format')
