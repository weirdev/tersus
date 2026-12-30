"""Build a native reporting client; parse its stdout with independent readers."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from test_selection import path_id


def exercise(binary, root):
    def run(mode, arg, code=0, data=b""):
        p = subprocess.run([binary, mode, arg], input=data, capture_output=True)
        assert p.returncode == code and not p.stderr, (mode, arg, p)
        return p.stdout.decode("utf-8")

    result = run("mixed", "jsonl", 1)
    assert result == run("mixed", "json", 1)
    rows = [json.loads(line) for line in result.splitlines()]
    assert [r["status"] for r in rows] == ["pass", "skip", "fail", "timeout", "crash", "error"]
    assert rows[2] == dict(name="wrong", status="fail", elapsedMs=1500,
                           detail="output: wrong", rerun="run wrong")
    assert run("empty", "jsonl") == ""
    assert "unknown report format" in run("green", "yaml", 2)
    assert "1 passed, 0 failed, 1 skipped" in run("green", "text")
    text = run("mixed", "text", 1)
    assert "output: wrong\n  rerun: run wrong" in text
    assert text.endswith("1 passed, 4 failed, 1 skipped\nSlowest:\n  2005 ms hung\n  1500 ms wrong\n")

    suite = ET.fromstring(run("mixed", "junit", 1))
    assert suite.tag == "testsuite" and len(suite) == 6
    assert [suite.get(k) for k in ("tests", "failures", "errors", "skipped")] == ["6", "1", "3", "1"]
    assert [case.get("name") for case in suite] == [r["name"] for r in rows]
    assert suite[0].findtext("system-out") == "output: ok\nrerun: run ok"
    assert suite[1].find("skipped").get("message") == "output: ignored"
    assert suite[2].findtext("failure") == "output: wrong"
    assert suite[3].get("time") == "2.005"
    assert [e.get("type") for e in suite.findall("testcase/error")] == ["timeout", "crash", "error"]
    assert ET.fromstring(run("empty", "junit")).get("tests") == "0"

    valid = "<&'\"\\>]]>\t\r\n café 中 🚀"
    bad = b'\xff\xc0\x80\xed\xa0\x80\xf4\x90\x80\x80\xe2"\xf0\x9f'
    payload = valid.encode() + b"\0\x1b" + bad
    assert "  first\n  second\n" in run("bytes", "text", 1, b"first\nsecond")
    payload += "\x85\u2028\u2029".encode()
    line, = run("bytes", "jsonl", 1, payload).splitlines()
    row = json.loads(line)
    expected = payload.decode("utf-8", "backslashreplace")
    assert row["name"] == row["rerun"] == row["detail"] == expected
    case = ET.fromstring(run("bytes", "junit", 1, payload))[0]
    expected = expected.replace("\0\x1b", r"\x00\x1b")
    assert case.get("name") == case.findtext("failure") == expected
    assert case.findtext("system-out") == "rerun: " + expected
    raw = bytes(range(256)) + "\ufffe\uffff".encode()
    ET.fromstring(run("bytes", "junit", 1, raw))
    assert json.loads(run("bytes", "jsonl", 1, raw))["name"] == raw.decode("utf-8", "backslashreplace")
    assert "\x1b" not in run("bytes", "text", 1, raw)

    path = root / "history"
    assert "cannot read" in run("read", path, 3)
    run("save", root / "missing" / "history", 4)
    target = root / "target"
    target.write_bytes(b"original")
    path.symlink_to(target)
    run("save", path, data=b"two words")
    assert not path.is_symlink() and target.read_bytes() == b"original"
    saved = "wrong\nhung\ndied\nsetup\ntwo words\n"
    assert path.read_bytes() == saved.encode() and run("read", path) == saved
    for invalid in (b"a\nb", b"a\rb"):
        run("save", path, 4, invalid)
        assert path.read_bytes() == saved.encode()
    run("clear", path)
    assert path.read_bytes() == b"" and run("read", path) == ""
    for invalid in (b"a\na\n", b"a\nb\na", b"a\r\n", b"a\n\nb", b"\n"):
        path.write_bytes(invalid)
        assert run("read", path, 3)
    path.write_bytes(b"first\nlast")
    assert run("read", path) == "first\nlast\n"


def exercise_output_errors(compiler, binary, root):
    env = os.environ.copy()
    env.pop("TERSUS_INTEGRATION_WORKER_ACTIVE", None)
    cache = root / "cache"
    cache.mkdir()
    if original := env.get("TERSUS_CACHE_DIR"):
        for entry in Path(original).resolve().iterdir():
            if entry.name.startswith(("validator-", "std-cache-")) or entry.suffix == ".o":
                (cache / entry.name).symlink_to(entry)
    env["TERSUS_CACHE_DIR"] = str(cache)
    suite = root / "sample.tests"
    command = [compiler, "--cache-dir", cache, "test"]
    suite.write_text("CASE one\nKIND check-pass\nSOURCE 9\nreturn x;\nEND\n")
    failed = subprocess.run([*command, suite], env=env, capture_output=True, timeout=300)
    assert failed.returncode == 1, failed
    history, = cache.glob("failed-tests-*")
    previous = f"{path_id(suite)}::one\n".encode()
    assert history.read_bytes() == previous
    suite.write_text("CASE one\nKIND check-pass\nSOURCE 9\nreturn 0;\nEND\n")

    def full(args, data=b""):
        with open("/dev/full", "wb") as sink:
            p = subprocess.run(args, env=env, input=data, stdout=sink, stderr=subprocess.PIPE, timeout=300)
        assert p.returncode == 2 and b"cannot write test output" in p.stderr, p
        assert history.read_bytes() == previous, args

    for fmt in ("text", "jsonl", "junit"):
        full([binary, "green", fmt])
    # A large write bypasses print's buffer; checking only the final flush misses it.
    full([binary, "bytes", "jsonl"], b"x" * 8192)
    full([*command, "--list", suite])
    full([*command, "--filter", "nothing-matches", "--allow-empty", suite])
    full([*command, "--internal-batch", suite], previous)
    full([*command, suite])
    full([*command, "--format", "jsonl", suite])
    full([*command, "-j", "1", "--list", suite])


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        binary = root / "reports"
        compiler = [sys.argv[1], "--package-root", f"testrun={Path.cwd()}/tools/test",
                    "--freestanding-checked"]
        fixture = "tests/fixtures/test_reports.tersus"
        subprocess.run([*compiler, "check", fixture], check=True)
        subprocess.run([*compiler, "build", fixture, "-o", binary], check=True)
        exercise(binary, root)
        exercise_output_errors(sys.argv[1], binary, root)
    print("test reports and failure history: passed")
