#!/usr/bin/env python3
"""Check the persistent F0/E0 text protocol without the compiler's frame decoder."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import re
import signal
import subprocess


BANNER = b"tersus-worker 1\n"
ERR_END = b"\x1e\n"
OK = b"\x1e0\n"
ERROR = b"\x1e1\n"
F0_HEADER = b"tersus-elaborate 2\n"
GRAPH = (
    b"load graph\nprotocols 0\nnoPrelude true\nreserving false\nroots 0\nstd none\n"
    b'entry "/wire.tersus" source\ncanonical 0\ndirs 0\nfiles 1\n'
    b'file "/wire.tersus" 10\nreturn 7;\n\nsources 0\nbuiltins default\nend-request\n'
)
VERIFY = (
    b"pass verify\n"
    b"tersus-mir 1\n"
    b'storage "" ""\n'
    b"ownership 0\n"
    b'main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
    b"fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n"
    b"local 0 return none int\n"
    b"block 0\n"
    b"assign 0 use const int 7\n"
    b"return\n"
    b"end\n"
)
VERIFY_FRAME = b"mir-records 11\n" + VERIFY


def expect(stream, expected):
    actual = stream.read(len(expected))
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


def send(proc, request):
    proc.stdin.write(request)
    proc.stdin.flush()


def timeout(signum, frame):
    raise TimeoutError("worker did not finish within 30 seconds")


@contextmanager
def worker(binary, unit, label):
    cmd = [binary, f"__tersus_{unit}", "worker"]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        # Bound even blocking pipe reads while the worker still has stdin open.
        signal.alarm(30)
        try:
            expect(proc.stdout, BANNER)
            yield proc
            # Only EOF cases close stdin. A fatal frame must terminate on its own.
            for name, stream in (("stdout", proc.stdout), ("stderr", proc.stderr)):
                extra = stream.read1(1024)
                if extra:
                    raise AssertionError(f"unexpected {name} after last reply: {extra!r}")
            if proc.wait() != 0:
                raise AssertionError(f"unexpected exit status {proc.returncode}")
        except Exception as exc:
            raise SystemExit(f"{binary} {unit} {label}: {exc}") from exc
        finally:
            signal.alarm(0)
            if proc.poll() is None:
                proc.kill()


def check_graph(proc):
    send(proc, F0_HEADER + GRAPH)
    expect(proc.stdout, (
        b'tersus-elaborated 1\npackage "/" "" "/wire.tersus" "" none\n'
        b'modules 1\nmodule "" none true 1 0\nfile "wire.tersus" "wire" "/wire.tersus" 0 0\n'
    ))
    # Exercise a successful load, not a framed notLoaded. AST nodes may evolve.
    expect(proc.stdout, b"data ")
    count_line = proc.stdout.readline(16)
    if not re.fullmatch(rb"[1-9][0-9]*\n", count_line):
        raise AssertionError(f"invalid AST record count line {count_line!r}")
    count = int(count_line)
    if not 3 <= count <= 1024:
        raise AssertionError(f"unexpected AST record count {count}")
    expect(proc.stdout, b"tersus-ast 2 parsed\n")
    for _ in range(count - 1):
        record = proc.stdout.readline(4096)
        if not record.endswith(b"\n") or b"\x1e" in record:
            raise AssertionError(f"invalid AST record {record!r}")
    expect(proc.stdout, b'sources 1 "/wire.tersus"\npolicies 1\npolicy "" "/" true\n' + OK)
    expect(proc.stderr, ERR_END)


def expect_refusal(proc):
    # F0's top-level return prints 1 after the failure frame, not exit(1).
    expect(proc.stdout, ERROR + b"1\n")
    expect(proc.stderr, b"not an elaboration request\n" + ERR_END)


def check_f0(binary):
    with worker(binary, "fe", "graph then EOF") as proc:
        check_graph(proc)
        proc.stdin.close()
    with worker(binary, "fe", "same graph with wrong version") as proc:
        check_graph(proc)
        send(proc, b"tersus-elaborate 1\n" + GRAPH)
        expect_refusal(proc)
    with worker(binary, "fe", "invalid header byte") as proc:
        send(proc, b"\x1e\n")
        expect_refusal(proc)
    for label, request in (
        ("EOF after header", F0_HEADER),
        ("missing end-request", F0_HEADER + GRAPH.removesuffix(b"end-request\n")),
    ):
        with worker(binary, "fe", label) as proc:
            send(proc, request)
            proc.stdin.close()
            expect_refusal(proc)


def expect_verified(proc):
    expect(proc.stdout, b"OK\n" + OK)
    expect(proc.stderr, ERR_END)


def check_e0(binary):
    # Read both streams before sending the next request so flushing only on EOF
    # cannot pass. A complete but untokenizable frame must not stop the loop.
    with worker(binary, "em", "verify and recover from errors") as proc:
        send(proc, VERIFY_FRAME)
        expect_verified(proc)
        send(proc, b'mir-records 1\n"unterminated\n')
        expect(proc.stdout, ERROR)
        expect(proc.stderr, b"the input is not the MIR as data: a bad name\n" + ERR_END)
        send(proc, VERIFY_FRAME)
        expect_verified(proc)

        # Verification after ownership reports 2, not a generic parse failure.
        ill_typed = VERIFY_FRAME.replace(
            b"pass verify\ntersus-mir 1\n", b"pass ownership-emit verify\ntersus-mir 2\n"
        ).replace(b"const int 7", b"const bool true")
        send(proc, ill_typed)
        expect(proc.stdout, b"\x1e2\n")
        expect(proc.stderr, b"In main: bb0: is ill typed: the constant is not Int\n" + ERR_END)

        send(proc, b"mir-records 011\n" + VERIFY)
        expect_verified(proc)
        proc.stdin.close()

    # Owned MIR made elsewhere says what it keeps too.
    with worker(binary, "em", "kept functions of owned MIR") as proc:
        send(proc, VERIFY_FRAME.replace(
            b"pass verify\ntersus-mir 1\n", b"pass ownership-emit verify with-functions\ntersus-mir 2\n"
        ))
        expect(proc.stdout, b'functions 1\n"main" ""\n')
        proc.stdin.close()
        assert proc.stdout.read().endswith(OK)
        expect(proc.stderr, ERR_END)

    with worker(binary, "em", "last record ends at EOF") as proc:
        send(proc, VERIFY_FRAME[:-1])
        proc.stdin.close()
        expect_verified(proc)

    # Each bad header has a full valid body. A wrapping count parser would
    # accept 2**64 + 11 as 11; a parser waiting for more records would hang.
    for count in (b"-1", b"+11", b'"11"', b"18446744073709551627"):
        with worker(binary, "em", f"refuse count {count!r}") as proc:
            send(proc, b"mir-records " + count + b"\n" + VERIFY)
    with worker(binary, "em", "wrong tag") as proc:
        send(proc, b"mir-record 11\n" + VERIFY)
    with worker(binary, "em", "invalid record byte") as proc:
        send(proc, b"mir-records 1\n\x1e\n")
    with worker(binary, "em", "one record short") as proc:
        send(proc, b"mir-records 12\n" + VERIFY)
        proc.stdin.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    signal.signal(signal.SIGALRM, timeout)
    for unit in ("fe", "em"):
        with worker(binary, unit, "clean EOF") as proc:
            proc.stdin.close()
    check_f0(binary)
    check_e0(binary)
    print(f"{binary}: F0 and E0 text worker framing passed")
