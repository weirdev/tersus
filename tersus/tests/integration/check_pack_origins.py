#!/usr/bin/env python3
"""Exercise the pack-origin diagnostic through the source CLI on both E0 transports,
and the proof dispatch of a pack bound on two instantiations of one trait."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


SOURCE = b"""\
fn packageJob<T: NoRef + Send>(x: T) -> SendClosureOnce<fn() -> T> {
    let task: SendClosureOnce<fn() -> T> = move fn(self) -> T => x;
    return task;
};
first = packageJob(19);
second = packageJob(true);
let entryJob: SendClosureOnce<fn() -> Int> = move fn(self) -> Int => 23;
extra = entryJob();
if second() { return first() +| extra; };
return first();
"""

LATE_JOB = b"""\
fn lateJob<T>(marker: &T, x: Int) -> SendClosureOnce<fn() -> Int> {
    let task: SendClosureOnce<fn() -> Int> = move fn(self) -> Int => x;
    return task;
};
"""
LATE_SOURCE = LATE_JOB + b"""\
a = lateJob(true, 19);
b = lateJob(false, 23);
return a() +| b();
"""
COALESCED_SOURCE = b"ghost struct Note { value: Int };\n" + LATE_JOB + b"""\
plain = (19,);
annotated = (ghost Note { value: 5 }, 23);
a = lateJob(&plain, 19);
b = lateJob(&annotated, 23);
return a() +| b();
"""
TUPLE_SOURCE = LATE_JOB + b"""\
plain = (19,);
a = lateJob(&plain, 19);
b = lateJob(&plain, 23);
return a() +| b();
"""
UNTYPED_INT_SOURCE = LATE_JOB + b"""\
a = lateJob(7, 19);
b = lateJob(8, 23);
return a() +| b();
"""

BOUND_SOURCE = b"""\
trait Tr<E> { fn w(self: &Self, k: E) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; impl Tr<Int> for Int { }; impl Tr<Bool> for Int { fn w(self: &Self, k: Bool) -> Int [{ }] [{ affirm return >= 0; }] { return 4; }; }; impl Tr<Int> for Bool { fn w(self: &Self, k: Int) -> Int [{ }] [{ affirm return >= 0; }] { return 5; }; }; impl Tr<Bool> for Bool { }; fn f<..T: Tr<Int> + Tr<Bool>>(args: &..T) -> Int { for i in 0..size(args) { define a = Tr::w(get(args, i), 0); define b = Tr::w(get(args, i), true); for c in args { affirm a >= 0; affirm b >= 0; }; }; t = 0; for x in args { t = t *| 100 +| Tr::w(x, 0) *| 10 +| Tr::w(x, true); }; return t; }; return f(5, true);
"""

PROOF_CALLEES = {
    "a in iteration 0": "Tr::$default::w[Int, Int]",
    "a in iteration 1": "Tr<Int> for Bool::w",
    "b in iteration 0": "Tr<Bool> for Int::w",
    "b in iteration 1": "Tr::$default::w[Bool, Bool]",
}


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


def invoke(binary, mode, trace, *command, source=SOURCE, dump_dir=None):
    env = dict(os.environ, TERSUS_INPROC_WORKERS=mode, TERSUS_TRACE_PACK_ORIGINS=trace, TERSUS_PROFILE="1")
    if dump_dir is None:
        env.pop("TERSUS_DUMP_PASS_DIR", None)
    else:
        env["TERSUS_DUMP_PASS_DIR"] = str(dump_dir)
    return subprocess.run([binary, *command, "-"], input=source, capture_output=True, env=env)


def traces(output):
    return [line for line in output.stderr.decode().splitlines() if line.startswith("pack-origin")]


def check_late_origins(binary, mode):
    decisions = []
    for source, coalesced in ((LATE_SOURCE, False), (COALESCED_SOURCE, True)):
        linked = invoke(binary, mode, "0", "mir", "--ghost-data", source=source)
        require(linked.returncode == 0, f"mode {mode}: linked late fixture failed: {linked.stderr!r}")
        mir = linked.stdout.decode()
        root = only(r'^def (\d+) fn "lateJob" .*$', mir)[1]
        template = only(r'^function "lateJob" [^\n]*typeparams 1 "T"[^\n]*\n([\s\S]*?)^end$', mir)[1]
        pack = only(r'^assign (\d+) packclosure move (\d+) const fn "([^"\n]+)"$', template)
        require(not re.search(r'^function "lateJob[<\[]', mir, re.MULTILINE), "fixture was already specialized in linked MIR")
        require('sendclosureonce fn 0 int' in only(rf'^local {pack[1]} (.*)$', template)[1], "fixture lacks typed destination")
        if coalesced:
            only(r'^local \d+ user some "plain" tuple 1 int$', mir)
            only(r'^local \d+ user some "annotated" tuple 2 (?:[^\n]+) int$', mir)
        capture = only(rf'^local {pack[2]} .+$', template)[0]
        destination = only(rf'^local {pack[1]} .+$', template)[0]
        results = []
        for command in ("check", "llvm", "owned", "run"):
            off = invoke(binary, mode, "0", command, source=source)
            on = invoke(binary, mode, "1", command, source=source)
            label = f"late pack; mode {mode}, {command}, coalesced={coalesced}"
            require(off.returncode == on.returncode == 0, f"{label}: exit status {off.returncode}/{on.returncode}: {on.stderr!r}")
            require(off.stdout == on.stdout, f"{label}: tracing changed stdout")
            require(not traces(off), f"{label}: emitted a disabled trace")
            if command == "check":
                require(not traces(on), f"{label}: the diagnostic must not reach check")
                continue
            found = traces(on)
            require(len(found) == 1, f"{label}: expected one origin decision, got {found!r}")
            if coalesced:
                require(found[0].startswith("pack-origin-unavailable lateJob<"), f"{label}: merged substitutions got an origin: {found!r}")
            else:
                expected = rf'pack-origin-late lateJob<Bool> linked-def {root} block 0 {re.escape(pack[0])} \| {re.escape(capture)} \| {re.escape(destination)} \| function args \[ \(bool\)\] \| thunk args \[\]'
                require(re.fullmatch(expected, found[0]), f"{label}: unexpected typed origin: {found!r}")
            if command == "owned":
                only(r'^function "lateJob<[^"\n]+>" .*$', on.stdout.decode())
            if command == "run":
                require(on.stdout == b"42\n", f"{label}: wrong native result: {on.stdout!r}")
            results.extend(found)
        require(len(set(results)) == 1, f"mode {mode}: native paths disagree on origin: {results!r}")
        decisions.append(results[0])
    tuple_job = invoke(binary, mode, "1", "llvm", source=TUPLE_SOURCE)
    only(r'^pack-origin-late lateJob<&\(Int,\)> linked-def \d+ .+\| function args \[ \(ref tuple 1 int\)\] \| thunk args \[\]$', tuple_job.stderr.decode())
    missing = invoke(binary, mode, "1", "llvm", source=UNTYPED_INT_SOURCE)
    require(tuple_job.returncode == missing.returncode == 0, f"mode {mode}: control fixture failed")
    require(traces(missing) == ["pack-origin-unavailable lateJob<Int> block 0 target 4"], f"mode {mode}: lossy literal got an origin: {traces(missing)!r}")
    decisions.extend(traces(tuple_job) + traces(missing))
    print(f"pack origins: mode {mode} late specialization, coalescence refusal, and unchanged CLI behavior")
    return [re.sub(r' linked-def \d+|(?<=\$closure\$)\d+', '', line) for line in decisions]


def check_dump_isolation(binary):
    with TemporaryDirectory(prefix="tersus-pack-dump-") as tmp:
        root = Path(tmp)
        dump = root / "traced"
        off = invoke(binary, "1", "0", "llvm", source=LATE_SOURCE, dump_dir=root / "untraced")
        on = invoke(binary, "1", "1", "llvm", source=LATE_SOURCE, dump_dir=dump)
        require(off.returncode == on.returncode == 0, f"trace with pass dumping failed: {on.stderr!r}")
        require(off.stdout == on.stdout and not traces(off), "trace with pass dumping changed CLI output")
        found = traces(on)
        require(len(found) == 1 and found[0].startswith("pack-origin-late lateJob<Bool> "), f"missing trace with pass dumping: {found!r}")
        require(not any(line.startswith(b"tersus-mir ") for line in on.stderr.splitlines()), "trace printed the linked witness")
        require(any(dump.glob("*_em_mono-ownership-emit.req")), "production emitter request was not dumped")
        require(not any(dump.glob("*pack-origin-replay*")), "diagnostic replay request was dumped")
        for path in dump.glob("*.req"):
            with path.open("rb") as request:
                require(not request.readline().startswith(b"pass pack-origin-replay"), f"linked witness in {path.name}")
    print("pack origins: trace works with pass dumping without dumping the linked witness")


def arena_nodes(linked):
    lines = linked.splitlines()
    head = lines.index("tersus-ast 2 mir")
    count = int(only(r"^data (\d+)$", linked)[1])
    return lines[head + 1:head + 1 + count]


def name_at(nodes, i):
    m = re.fullmatch(r'NamePart "([^"]*)" \d+', nodes[i])
    require(m is not None, f"node {i} is not a name: {nodes[i]!r}")
    return m[1]


def check_pack_bound_dispatch(binary):
    ran = subprocess.run([binary, "--freestanding-checked", "run", "-"], input=BOUND_SOURCE, capture_output=True)
    require(ran.returncode == 0 and ran.stdout == b"3453\n", f"pack bound dispatch: run gave {ran.stdout!r} {ran.stderr!r}")
    mir = subprocess.run([binary, "mir", "--ghost-data", "-"], input=BOUND_SOURCE, capture_output=True)
    require(mir.returncode == 0, f"pack bound dispatch: linked MIR failed: {mir.stderr!r}")
    linked = mir.stdout.decode()
    stub = only(r'^function "Tr for \$Self::w" [^\n]*\nfnmeta kind trait_stub .* dispatch (\d+) (.*) def \d+$', linked)
    targets = sorted(re.findall(r'"([^"]*)"', stub[2]))
    require(int(stub[1]) == len(targets) and targets == sorted(PROOF_CALLEES.values()), f"pack bound dispatch: stub targets {targets!r}")
    nodes = arena_nodes(linked)
    callees = {}
    for row in nodes:
        m = re.fullmatch(r"AssignProofVar (\d+) (\d+)", row)
        if m is None:
            continue
        var = name_at(nodes, int(m[1]))
        if var not in PROOF_CALLEES:
            continue
        call = re.fullmatch(r"F (\d+) \d+", nodes[int(m[2])])
        fn = re.fullmatch(r"Var (\d+)", nodes[int(call[1])]) if call else None
        require(fn is not None, f"pack bound dispatch: {var} is not a direct call")
        require(var not in callees, f"pack bound dispatch: {var} assigned twice")
        callees[var] = name_at(nodes, int(fn[1]))
    require(callees == PROOF_CALLEES, f"pack bound dispatch: proof callees {callees!r}")
    print("pack bound dispatch: each instantiation's proof calls reach its own impl")


def main():
    binary = str(Path(sys.argv[1]).resolve())
    check_dump_isolation(binary)
    check_pack_bound_dispatch(binary)
    direct = None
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
        normalized = check_late_origins(binary, mode)
        if direct is None:
            direct = normalized
        else:
            require(direct == normalized, f"worker transports disagree on late origin evidence: {direct!r} / {normalized!r}")


if __name__ == "__main__":
    main()
