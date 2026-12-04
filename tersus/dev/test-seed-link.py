#!/usr/bin/env python3
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


PROGRAM = b"declare void @observe(i64)\ndefine void @program() { call void @observe(i64 42) ret void }\n"
RUNTIME = b'''@answer = private constant [3 x i8] c"42\\0A"
define void @observe(i64 %n) {
    %ok = icmp eq i64 %n, 42
    %len = select i1 %ok, i64 3, i64 0
    %written = call i64 asm sideeffect "syscall", "={rax},{rax},{rdi},{rsi},{rdx},~{rcx},~{r11},~{memory}"(i64 1, i64 1, ptr @answer, i64 %len)
    ret void
}
'''
ENTRY = b'''declare void @program()
define void @_start() noreturn {
    call void @program()
    call void asm sideeffect "syscall", "{rax},{rdi},~{rcx},~{r11},~{memory}"(i64 60, i64 0)
    unreachable
}
'''


def test(driver, clang, root):
    strace, readelf = shutil.which("strace"), shutil.which("readelf")
    assert strace and readelf, "requires strace and readelf"
    inputs = [root / name for name in ("program.ll", "runtime.ll", "entry.ll")]
    pins = []
    for path, data in zip(inputs, (PROGRAM, RUNTIME, ENTRY)):
        path.write_bytes(data)
        pins.append(hashlib.sha256(data).hexdigest())
    env = {"PATH": "/nonexistent", "HOME": str(root), "TMPDIR": str(root), "LC_ALL": "C"}

    def run(name, sources, digests, code, clang_calls=0, incumbent=None):
        work = root / name
        work.mkdir(mode=0o700)
        output = work / "seed.elf"
        trace = root / f"{name}.trace"
        if incumbent:
            output.write_bytes(incumbent)
        args = [driver, digests[0], sources[0], "--link-seed", digests[1], sources[1], digests[2], sources[2], clang]
        result = subprocess.run([strace, "-f", "-qq", "--kill-on-exit", "-e", "trace=execve,execveat,%network",
                                 "-o", trace, *args], cwd=work, env=env, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=20)
        assert (result.returncode, result.stdout) == (code, b""), (name, result)
        events = trace.read_text()
        calls = re.findall(r'execve\("([^"\n]+)"', events)
        assert calls[:1] == [driver] and calls.count(clang) == clang_calls and "execveat(" not in events, (name, calls)
        helpers = [path for path in calls[1:] if path != clang]
        assert (len(helpers) == 1 and Path(helpers[0]).name in ("ld", "ld.bfd", "ld.lld", "ld.gold")) if clang_calls else not helpers, calls
        assert not re.search(r'\b(socket|connect|sendto|sendmsg)\(', events), name
        assert list(work.iterdir()) == ([output] if code == 0 or incumbent else []), (name, list(work.iterdir()))
        if incumbent:
            assert output.read_bytes() == incumbent
        if code == 0:
            elf = subprocess.check_output([readelf, "-W", "-l", "-d", output], env=env)
            assert b"INTERP" not in elf and b"(NEEDED)" not in elf
            executed = subprocess.run([output], env=env, capture_output=True, timeout=5)
            assert (executed.returncode, executed.stdout, executed.stderr) == (0, b"42\n", b""), executed
        if name == "link-refusal":
            assert b"undefined reference" in result.stderr or b"undefined symbol" in result.stderr, result.stderr
        print(f"PASS {name}: exit {code}")

    run("link-and-run", inputs, pins, 0, 4)
    wrong = root / "wrong.ll"
    wrong.write_bytes(b"define void @another() { ret void }\n")
    run("wrong-runtime-pin", [inputs[0], wrong, inputs[2]], pins, 1)
    run("missing-shim", [*inputs[:2], root / "missing"], pins, 2)
    run("output-collision", inputs, pins, 2, incumbent=b"incumbent")
    run("link-refusal", [wrong, *inputs[1:]], [hashlib.sha256(wrong.read_bytes()).hexdigest(), *pins[1:]], 1, 4)


if __name__ == "__main__":
    if len(sys.argv) != 3 or not all(os.path.isabs(path) for path in sys.argv[1:]):
        raise SystemExit("usage: test-seed-link.py /absolute/seed-verify /absolute/clang")
    with tempfile.TemporaryDirectory(prefix="tersus-seed-link-") as directory:
        test(*sys.argv[1:], Path(directory))
