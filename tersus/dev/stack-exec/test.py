import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile


fallback = 65532 * 1024
unlimited = resource.RLIM_INFINITY


def run(trampoline, args, limits, trace=None, inject=None):
    def setup():
        resource.setrlimit(resource.RLIMIT_STACK, limits)
        fd = os.open(os.devnull, os.O_RDONLY)
        try:
            os.dup2(fd, 8, inheritable=True)
            os.dup2(fd, 9, inheritable=False)
        finally:
            if fd not in (8, 9):
                os.close(fd)

    prefix = []
    if trace is not None:
        prefix = [shutil.which("strace"), "-f", "-o", trace, "-e",
                  "trace=%process,prlimit64,fcntl,dup,dup2,dup3,close,close_range"]
        if inject is not None:
            prefix += ["-e", f"inject=prlimit64:error=EPERM:when={inject}"]
    env = {b"PATH": b"/nonexistent", b"RAW": b"space ' \n\xff", b"EMPTY": b""}
    argv = [os.fsencode(arg) for arg in args]
    with subprocess.Popen([*prefix, trampoline, *argv], env=env, close_fds=False,
                          preexec_fn=setup, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        try:
            out, err = proc.communicate(b"i\0n\n", timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise
    expected_bytes = b"\0".join(argv + [k + b"=" + v for k, v in env.items()]) + b"\0"
    return proc.returncode, out, err, proc.pid, expected_bytes


def expect_target(result, soft, hard, same_pid=True):
    code, out, err, launcher_pid, expected_bytes = result
    assert (code, err) == (23, b"target stderr\n"), result
    header, raw = out.split(b"\n", 1)
    pid, actual_soft, actual_hard = map(int, header.split())
    kernel_limit = lambda limit: (1 << 64) - 1 if limit == unlimited else limit
    assert (actual_soft, actual_hard) == (kernel_limit(soft), kernel_limit(hard)), header
    assert raw == expected_bytes, (raw, expected_bytes)
    if same_pid:
        assert pid == launcher_pid, (pid, launcher_pid)


def main(trampoline):
    trampoline = Path(trampoline).resolve(strict=True)
    segments = subprocess.check_output(["readelf", "-lW", trampoline])
    dynamic = subprocess.check_output(["readelf", "-dW", trampoline])
    assert b"INTERP" not in segments and b"DYNAMIC" not in segments, segments
    assert b"NEEDED" not in dynamic, dynamic
    assert not subprocess.check_output(["nm", "-u", trampoline])
    print("PASS: static ELF, no interpreter or undefined symbols")

    with tempfile.TemporaryDirectory(prefix="stack exec ") as tmp:
        target = Path(tmp) / "prepared target"
        subprocess.run(["clang", "-Wall", "-Wextra", "-Werror",
                        Path(__file__).with_name("target.c"), "-o", target],
                       check=True, timeout=15)
        argv = [target, b"", b"two words", b"'\"$*\n\xff"]
        mib = 1024 * 1024
        for soft, hard, expected in [(mib, 8 * mib, 8 * mib),
                                     (mib, 128 * mib, fallback),
                                     (96 * mib, 128 * mib, 96 * mib),
                                     (mib, unlimited, unlimited),
                                     (unlimited, unlimited, unlimited)]:
            expect_target(run(trampoline, argv, (soft, hard)), expected, hard)
            print(f"PASS: stack {soft}/{hard} -> {expected}/{hard}; PID, argv/env, stdio, FDs, exit 23")

        trace = Path(tmp) / "strace"
        limits = (mib, 8 * mib)
        expect_target(run(trampoline, argv, limits, trace), limits[1], limits[1], same_pid=False)
        calls = trace.read_text()
        execs = [line for line in calls.splitlines() if " execve(" in line]
        assert len(execs) == 2 and str(trampoline) in execs[0] and str(target) in execs[1], calls
        assert not any(f" {name}(" in calls for name in ("clone", "clone3", "fork", "vfork", "execveat")), calls
        lines = calls.splitlines()
        trampoline_calls = lines[lines.index(execs[0]) + 1:lines.index(execs[1])]
        assert not any(f" {name}(" in line for line in trampoline_calls
                       for name in ("fcntl", "dup", "dup2", "dup3", "close", "close_range")), calls
        assert execs[0].split()[0] == execs[1].split()[0], calls
        print("PASS: one direct target execve, no fork/clone/child shell or descriptor rewrites")

        assert run(trampoline, [], limits)[:3] == (64, b"", b"")
        missing = Path(tmp) / "missing"
        text = Path(tmp) / "not an executable format"
        text.write_text("exit 42\n")
        text.chmod(0o700)
        for path, errno in [(missing, "ENOENT"), (text, "ENOEXEC")]:
            assert run(trampoline, [path], limits, trace)[:3] == (127, b"", b"")
            calls = trace.read_text()
            assert calls.count(" execve(") == 2 and f"= -1 {errno}" in calls, calls
        for inject, status in [(1, 125), (2, 126)]:
            assert run(trampoline, argv, limits, trace, inject)[:3] == (status, b"", b"")
            calls = trace.read_text()
            assert calls.count(" execve(") == 1 and "EPERM" in calls and "INJECTED" in calls, calls
        print("PASS: missing target 64; ENOENT/ENOEXEC 127; injected get/set EPERM 125/126, no fallback")


if __name__ == "__main__":
    main(sys.argv[1])
