#!/usr/bin/env python3
"""Exercise the diagnostic through the source CLI on both E0 transports."""
import os
from pathlib import Path
import re
import subprocess
import sys


SOURCE = b"""\
fn packageJob<T: NoRef + Send>(x: T) -> SendClosureOnce<fn() -> T> {
    let task: SendClosureOnce<fn() -> T> = move fn(self) -> T => x;
    return task;
};
first = packageJob(19);
second = packageJob(true);
let entryJob: SendClosureOnce<fn() -> Int> = move fn(self) -> Int => 23;
extra = entryJob();
if second() { return first() + extra; };
return first();
"""


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def only(pattern, text):
    matches = list(re.finditer(pattern, text, re.MULTILINE))
    require(len(matches) == 1, f"expected one linked MIR match for {pattern!r}, got {len(matches)}")
    return matches[0]


def expected_origins(linked):
    # Read IDs from the linked definitions, and use the fixture's known local and pack shapes.
    root = only(r'^def (\d+) fn "packageJob" .*$', linked)[1]
    expected = []
    for spelling, ty in (("Bool", "bool"), ("Int", "int")):
        fn = f"packageJob[{spelling}]"
        name = re.escape(fn)
        leaf = only(rf'^def (\d+) fn "{name}" .* origin {root}$', linked)[1]
        body = only(rf'^function "{name}" [^\n]*\n([\s\S]*?)^end$', linked)[1]
        thunk = only(rf'^assign 3 packclosure move 2 const fn "(\$closure\$\d+)\$body\[{spelling}\]"$', body)
        capture = f'local 2 temp none named "{thunk[1]}" 1 type {ty}'
        destination = f'local 3 user some "task" sendclosureonce fn 0 {ty}'
        require(capture in body.splitlines() and destination in body.splitlines(), f"unexpected operands in {fn}")
        require("block 0" in body.splitlines(), f"unexpected block in {fn}")
        expected.append(f"pack-origin {fn} def {leaf} def {root} block 0 {thunk[0]} | {capture} | {destination}")
    only(r'^def \d+ entry "main" "main" "" "" "<source>" 0 0 .*$', linked)
    entry = only(r'^main "main" [^\n]*\n([\s\S]*?)^end$', linked)[1]
    require(any(" packclosure " in row for row in entry.splitlines()), "fixture lost its unanchored entry pack")
    return sorted(expected)


def invoke(binary, mode, trace, *command):
    env = dict(os.environ, TERSUS_INPROC_WORKERS=mode, TERSUS_TRACE_PACK_ORIGINS=trace, TERSUS_PROFILE="1")
    env.pop("TERSUS_DUMP_PASS_DIR", None)
    return subprocess.run([binary, *command, "-"], input=SOURCE, capture_output=True, env=env)


def main():
    binary = str(Path(sys.argv[1]).resolve())
    for mode in ("1", "0"):
        linked = invoke(binary, mode, "0", "mir", "--ghost-data")
        require(linked.returncode == 0, f"mode {mode} linked MIR failed: {linked.stderr!r}")
        expected = expected_origins(linked.stdout.decode())
        for command in ("llvm", "owned", "run"):
            off = invoke(binary, mode, "0", command)
            on = invoke(binary, mode, "1", command)
            label = f"mode {mode}, {command}"
            require(off.returncode == on.returncode == 0, f"{label}: exit status {off.returncode}/{on.returncode}: {on.stderr!r}")
            require(off.stdout == on.stdout, f"{label}: tracing changed stdout")
            off_diag, on_diag = off.stderr.decode().splitlines(), on.stderr.decode().splitlines()
            require(not any(line.startswith("pack-origin ") for line in off_diag), f"{label}: trace emitted while disabled")
            replay_prefix = "[PROF] pack_origin_replay: "
            require(not any(line.startswith(replay_prefix) for line in off_diag), f"{label}: replay ran while tracing was disabled")
            actual = sorted(line for line in on_diag if line.startswith("pack-origin "))
            require(actual == expected, f"{label}: expected origins {expected!r}, got {actual!r}")
            require(sum(line.startswith(replay_prefix) for line in on_diag) == 1, f"{label}: expected one replay profile span")
            if command == "run":
                require(on.stdout == b"42\n", f"{label}: unexpected native output {on.stdout!r}")
        print(f"pack origins: mode {mode} exact origin set and unchanged stdout/status (llvm, owned, run)")


if __name__ == "__main__":
    main()
