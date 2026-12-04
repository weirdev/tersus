#!/usr/bin/env python3
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


VALID = b"define i32 @seed_probe() {\n  ret i32 7\n}\n"
INVALID = b"not LLVM IR\n"


def test(driver, clang, root):
    valid, invalid = root / "valid", root / "invalid"
    valid.write_bytes(VALID)
    invalid.write_bytes(INVALID)
    good = hashlib.sha256(VALID).hexdigest()
    bad = hashlib.sha256(INVALID).hexdigest()
    strace = shutil.which("strace")
    readelf = shutil.which("readelf")
    assert strace and readelf, "requires strace and readelf"
    env = {"PATH": "/nonexistent", "HOME": str(root), "TMPDIR": str(root), "LC_ALL": "C"}

    def run(name, digest, source, child, code, launched=False, incumbent=None, inject=None):
        work, trace = root / name, root / f"{name}.trace"
        work.mkdir(mode=0o700)
        if incumbent:
            (work / incumbent).write_bytes(b"incumbent")
        command = [strace, "-f", "-qq", "--kill-on-exit", "-e", "trace=execve,execveat,unlinkat,%network", "-o", str(trace)]
        if inject:
            command += ["-e", f"inject={inject}"]
        result = subprocess.run(command + [driver, digest, str(source), "--snapshot", child], cwd=work,
                                env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
        assert (result.returncode, result.stdout) == (code, b""), (name, result)
        events = trace.read_text()
        calls = re.findall(r'execve\("([^"\n]+)"', events)
        assert calls == [driver] + ([child] if launched else []) and "execveat(" not in events, (name, calls)
        assert not re.search(r'\b(socket|connect|sendto|sendmsg)\(', events), name
        if incumbent:
            assert list(work.iterdir()) == [work / incumbent]
            assert (work / incumbent).read_bytes() == b"incumbent"
        elif code == 0:
            assert list(work.iterdir()) == [work / "seed.o"]
            elf = subprocess.check_output([readelf, "-W", "-h", "-s", work / "seed.o"], env=env)
            assert b"REL (Relocatable file)" in elf and b"ABS tersus.ll" in elf and b"seed_probe" in elf
        elif inject:
            assert list(work.iterdir()) == [work / "tersus.ll"]
            assert (work / "tersus.ll").read_bytes() == VALID
        else:
            assert not list(work.iterdir()), name
        if name == "invalid-ir":
            assert b"error:" in result.stderr, result.stderr
        print(f"PASS {name}: exit {code}")

    run("valid-ir", good, valid, clang, 0, launched=True)
    run("invalid-ir", bad, invalid, clang, 1, launched=True)
    run("wrong-pin", good, invalid, clang, 1)
    run("missing-seed", good, root / "absent", clang, 2)
    run("missing-clang", good, valid, str(root / "absent-clang"), 127, launched=True)
    for name in ("tersus.ll", "seed.o"):
        run(f"collision-{name}", good, valid, clang, 2, incumbent=name)
    run("failed-cleanup", good, valid, clang, 2, launched=True, inject="unlinkat:error=EACCES:when=1")


if __name__ == "__main__":
    if len(sys.argv) != 3 or not all(os.path.isabs(path) for path in sys.argv[1:]):
        raise SystemExit("usage: test-seed-object.py /absolute/seed-verify /absolute/clang")
    with tempfile.TemporaryDirectory(prefix="tersus-seed-object-") as directory:
        test(*sys.argv[1:], Path(directory))
    assert not Path(directory).exists()
