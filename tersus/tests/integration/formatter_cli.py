#!/usr/bin/env python3
import os
import resource
import signal
import stat
import subprocess
import sys
import tempfile
from pathlib import Path


def test_formatter_cli(tersus, directory):
    missing = directory / 'missing-toolchain'
    cache = directory / 'unused-cache'
    env = {**os.environ, 'TERSUS_SEED_FILE': str(missing), 'TERSUS_RUNTIME_SEED_FILE': str(missing)}

    def fmt(*args, stdin=None, code=0, stdout=b'', diagnostic=b'', preexec=None):
        proc = subprocess.run(
            [tersus, '--repo-root', missing, '--std-root', missing, '--cache-dir', cache, 'fmt', *args],
            cwd=directory, env=env, input=stdin, capture_output=True, timeout=15, preexec_fn=preexec,
        )
        assert proc.returncode == code, (args, proc.returncode, proc.stderr)
        assert proc.stdout == stdout, (args, proc.stdout, stdout)
        if diagnostic:
            assert diagnostic in proc.stderr, (args, proc.stderr)
        else:
            assert proc.stderr == b'', (args, proc.stderr)
        assert not cache.exists(), 'fmt initialized the toolchain cache'

    source = directory / 'entry.tersus'
    raw = b'return 1;// hello\n'
    canonical = b'return 1;  // hello\n'
    source.write_bytes(raw)
    source.chmod(0o751)
    fmt(source, stdout=canonical)
    fmt('--check', source, code=1, diagnostic=b'needs formatting')
    assert source.read_bytes() == raw
    fmt(source, '--write')
    assert source.read_bytes() == canonical
    assert stat.S_IMODE(source.stat().st_mode) == 0o751
    fmt(source, '--check')
    before = source.stat()
    fmt('--write', source)
    after = source.stat()
    assert (before.st_ino, before.st_mtime_ns) == (after.st_ino, after.st_mtime_ns)
    fmt('-', stdin=raw, stdout=canonical)
    fmt('--check', '-', stdin=canonical)
    fmt('-', '--check', stdin=raw, code=1, diagnostic=b'needs formatting')

    # Both directions cross pipe capacity; protocol-looking bytes belong to the source.
    comment = '青'.encode() + b'\x1e0\n// ' + b'x' * 160_000
    fmt('-', '--package', 'team\n青', stdin=b'return 1;// ' + comment,
        stdout=b'return 1;  // ' + comment)

    package = directory / 'team'
    child = package / 'child'
    child.mkdir(parents=True)
    marker = package / 'package.tersus'
    marker.write_bytes(b'noPrelude = true;// not source\n')
    package_source = child / 'entry.tersus'
    imports = b'import team::values;\nimport vendor::values;\n\nreturn 0;\n'
    grouped = b'import vendor::values;\n\nimport team::values;\n\nreturn 0;\n'
    package_source.write_bytes(imports)
    fmt('team/child/entry.tersus', stdout=grouped)
    fmt('-', '--package', 'team', stdin=imports, stdout=grouped)
    fmt('-', stdin=imports, stdout=imports)

    for skipped in (b'return 1;// editable\n`unsupported;\n', b'return 1; // \xff\n',
                    b'fn f() -> I64 { reject test "nested" { ( } expect parse "err"; };\n',
                    b'reject test "bad stage" { ( } expect runtime "err";\n'):
        source.write_bytes(skipped)
        fmt(source, code=1, stdout=skipped, diagnostic=b'skipped unsupported source')
        fmt('-', stdin=skipped, code=1, stdout=skipped, diagnostic=b'skipped unsupported source')
        fmt('--check', source, code=1, diagnostic=b'skipped unsupported source')
        fmt('--write', source, code=1, diagnostic=b'skipped unsupported source')
        assert source.read_bytes() == skipped

    test_decls_raw = (
        b'fn f() -> I64 { return 0; }; test "one" { return f(); }; '
        b'proof test "two" (n: I64) { affirm n = n; }; '
        b'reject test "paren" { fn bad(x: I64 { return x; }; } expect parse "expected )";\n'
        b'test "body" {\n'
        b'    x = 1;// fmt\n'
        b'    y = if true {\n        1\n    } else { 2 };\n'
        b'    a = 1; return a;\n'
        b'};\n'
        b'proof test "proof body" (n: I64) {\n'
        b'    y = if n > 0 {\n        n\n    } else { 0 };// proof\n'
        b'    affirm y >= 0;\n'
        b'};\n'
        b'reject test "lex" {\n    z = `bad;//keep\n    w = [1, 2;\n} expect parse "err";// after\n'
        b'x = 1; test(x);\nx = 1; reject = 2;\n'
    )
    test_decls_canonical = (
        b'fn f() -> I64 { return 0; };\n'
        b'test "one" { return f(); };\n'
        b'proof test "two" (n: I64) { affirm n = n; };\n'
        b'reject test "paren" { fn bad(x: I64 { return x; }; } expect parse "expected )";\n'
        b'test "body" {\n'
        b'    x = 1;  // fmt\n'
        b'    y = if true { 1 } else { 2 };\n'
        b'    a = 1;\n'
        b'    return a;\n'
        b'};\n'
        b'proof test "proof body" (n: I64) {\n'
        b'    y = if n > 0 { n } else { 0 };  // proof\n'
        b'    affirm y >= 0;\n'
        b'};\n'
        b'reject test "lex" {\n    z = `bad;//keep\n    w = [1, 2;\n} expect parse "err";  // after\n'
        b'x = 1; test(x);\nx = 1; reject = 2;\n'
    )
    source.write_bytes(test_decls_raw)
    fmt(source, stdout=test_decls_canonical)
    fmt('--check', source, code=1, diagnostic=b'needs formatting')
    assert source.read_bytes() == test_decls_raw
    fmt('--write', source)
    assert source.read_bytes() == test_decls_canonical
    fmt('--check', source)
    before = source.stat()
    fmt('--write', source)
    after = source.stat()
    assert (before.st_ino, before.st_mtime_ns) == (after.st_ino, after.st_mtime_ns)
    fmt('-', stdin=test_decls_raw, stdout=test_decls_canonical)
    fmt('--check', '-', stdin=test_decls_canonical)
    marker_raw = 'noPrelude = true;// 青  \r\ncore = root::nested, core;\t// EOF  '.encode()
    marker_canonical = 'noPrelude = true;  // 青  \r\ncore = root::nested, core;  // EOF  '.encode()
    marker.write_bytes(marker_raw)
    fmt(marker, stdout=marker_canonical)
    fmt('--check', marker, code=1, diagnostic=b'needs formatting')
    assert marker.read_bytes() == marker_raw
    fmt('--write', marker)
    assert marker.read_bytes() == marker_canonical
    fmt('--check', marker)

    for unchanged in (b'', b'\n', b'noPrelude = true;\ncore = core;\n', marker_canonical):
        marker.write_bytes(unchanged)
        before = marker.stat()
        fmt(marker, stdout=unchanged)
        fmt('--check', marker)
        fmt('--write', marker)
        after = marker.stat()
        assert marker.read_bytes() == unchanged
        assert (before.st_ino, before.st_mtime_ns) == (after.st_ino, after.st_mtime_ns)

    for unsupported in (b'noPrelude = true;// editable\nfuture = opaque;\n',
                        b'core = root::;\n', b'noPrelude = true; // \xff\n'):
        marker.write_bytes(unsupported)
        before = marker.stat()
        fmt(marker, stdout=unsupported, code=1, diagnostic=b'skipped unsupported source')
        fmt('--check', marker, code=1, diagnostic=b'skipped unsupported source')
        fmt('--write', marker, code=1, diagnostic=b'skipped unsupported source')
        after = marker.stat()
        assert marker.read_bytes() == unsupported
        assert (before.st_ino, before.st_mtime_ns) == (after.st_ino, after.st_mtime_ns)

    marker_prefix = b'noPrelude=true;//'
    oversized_result = marker_prefix + b'x' * (16 * 1024 * 1024 - len(marker_prefix))
    marker.write_bytes(oversized_result)
    fmt('--write', marker, code=1, diagnostic=b'skipped unsupported source')
    assert marker.read_bytes() == oversized_result

    deeply_nested = b'x = if ' + b'(' * 300 + b'true' + b')' * 300 + b' { 1 } else { 2 };\n'
    fmt('-', stdin=deeply_nested, code=1, stdout=deeply_nested, diagnostic=b'skipped unsupported source')

    source.write_bytes(raw)
    symlink = directory / 'link.tersus'
    symlink.symlink_to(source)
    fmt('--write', symlink, code=1, diagnostic=b'expected a regular file')
    assert symlink.is_symlink() and source.read_bytes() == raw
    fmt(missing, code=1, diagnostic=b'could not open file')
    big = directory / 'large.tersus'
    with big.open('wb') as f:
        f.truncate(16 * 1024 * 1024 + 1)
    fmt('--write', big, code=1, diagnostic=b'file exceeds 16 MiB')
    assert big.stat().st_size == 16 * 1024 * 1024 + 1

    def fail_staged_write():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (8, 8))

    fmt('--write', source, code=1, diagnostic=b'could not replace file', preexec=fail_staged_write)
    assert source.read_bytes() == raw
    assert not list(directory.glob('.entry.tersus.tmp.*'))

    for args in [(), ('--write', '-'), ('--check', '--write', source), ('--package',),
                 ('--package', 'team', source), (source, source), ('--unknown', source)]:
        fmt(*args, code=2, diagnostic=b'fmt')
    assert source.read_bytes() == raw
    dash = directory / '-entry.tersus'
    dash.write_bytes(canonical)
    fmt('--check', '--', dash.name)

    complete = subprocess.run([tersus, '__tersus_fe', 'fmt'],
                              input=f'source 0 {len(raw)}\n'.encode() + raw,
                              capture_output=True, timeout=15)
    assert (complete.returncode, complete.stdout, complete.stderr) == (0, b'c' + canonical + b'!', b''), complete

    for frame in (b'source 0 0', b'source 0 0\ntrailing', b'source 1 2\nab',
                  b'source 0 16777217\n'):
        proc = subprocess.run([tersus, '__tersus_fe', 'fmt'], input=frame, capture_output=True, timeout=15)
        # The unified frontend entry prints a returned error value; only s/u/c are fmt replies.
        assert (proc.returncode, proc.stdout, proc.stderr) == (0, b'1\n', b''), (frame, proc)


if __name__ == '__main__':
    tersus = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix='tersus-formatter-cli-') as temp:
        test_formatter_cli(tersus, Path(temp))
    print('PASS formatter_cli')
