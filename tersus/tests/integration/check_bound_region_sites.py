#!/usr/bin/env python3
"""Probe bounded-call region sites using only the ordinary CLI and pass replays.

Usage: python3 tests/integration/check_bound_region_sites.py /path/to/tersus
       [--baseline /path/to/d2a-tersus] [--typed-finish /path/to/typed-helper]
       [--typed-link /path/to/typed-link-helper]
Run from tersus/ (or set TERSUS_ROOT) with the usual runtime/toolchain env.
"""

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


WRAP = b"""\
fn wrap<T: NoRef + Send>(value: T) -> SendClosureOnce<fn() -> T> {
    let task: SendClosureOnce<fn() -> T> = move fn(self) -> T => value;
    return task;
};
"""
COMBINED = WRAP + b"""\
a = wrap([19]);
b = wrap("abc".toString());
xs = a();
s = b();
return size(&xs) + size(&s.bytes) + 38;
"""
LIST_NAME = 'std$core$types$List'
STRING_NAME = 'std$string$string$String'
LIST = f'wrap[{LIST_NAME}<Int>]'
STRING = f'wrap[{STRING_NAME}]'
NESTED = f'wrap[{LIST_NAME}<{LIST_NAME}<Int>>]'
TRAIT_LIST = f'RegionProbe::$default::byValue[{LIST_NAME}<Int>]'
TRAIT_DEFAULT = b"""\
trait RegionProbe { fn byValue(self: Self) -> Self { return self; }; };
impl RegionProbe for List<Int> { };
xs = RegionProbe::byValue([19]);
return size(&xs) + 41;
"""
# The live outer reference forces the ref trial; the match exposes it in F0's profile.
LOOP_BODY = WRAP + b"""\
left = 1;
r = &left;
n = 0;
for i in 0..2 {
    task = wrap([19]);
    xs = task();
    add = match i { 1 => 40, _ => 39 };
    n = size(&xs) +| add;
};
return n +| *r;
"""
REGION_TYPES = {
    LIST: (1, f'named "{LIST_NAME}" 2 type int region rsys'),
    STRING: (0, f'named "{STRING_NAME}" 1 region rsys'),
}
FIXTURES = (
    ("combined", COMBINED, (LIST, STRING), (LIST, STRING)),
    ("list-only", WRAP + b"a = wrap([19]);\nxs = a();\nreturn size(&xs) + 41;\n", (LIST,), (LIST,)),
    ("string-only", WRAP + b'b = wrap("abc".toString());\ns = b();\nreturn size(&s.bytes) + 39;\n',
     (STRING,), (STRING,)),
    ("duplicate", WRAP + b"a = wrap([19]);\nb = wrap([23]);\nxs = a();\nys = b();\n"
     b"return size(&xs) + size(&ys) + 40;\n", (LIST, LIST), (LIST, LIST)),
    ("nested", WRAP + b"a = wrap([[19]]);\nrows = a();\nreturn size(&rows) + 41;\n", (NESTED,), ()),
    ("borrowed", b"fn wrap<T: NoRef + Send>(value: &T) -> Int { return 42; };\n"
     b"xs = [19];\nreturn wrap(&xs);\n", (LIST,), ()),
    ("trait-default", TRAIT_DEFAULT, (TRAIT_LIST,), ()),
    ("loop-body", LOOP_BODY, (LIST,), (LIST,)),
)

POSITION = re.compile(r'(?m)^ghost (?:position|continuation) ')
BOUND_SUFFIX = re.compile(r'(?m)^fnmeta [^\n]* boundregions(?= |$).*$')
SITE = re.compile(
    r'(\d+) (\d+) (\d+) (\d+) "wrap" fn '
    r'(named "[^"\n]+" [0-9]+(?: type int)? region rsys) unlinked (\d+) '
)
LINKED_SITE = re.compile(
    r'(\d+) (\d+) (\d+) (\d+) "wrap" fn '
    r'(named "[^"\n]+" [0-9]+(?: type int)? region rsys) linked (\d+) (\d+) (\d+) "([^"\n]+)" (\d+) '
)
CALL = re.compile(r'call const fn "([^"]+)"(?: |$)')


def require(condition, message):
    if not condition:
        raise SystemExit(f"bound-region sites: {message}")


def only(items, label):
    require(len(items) == 1, f"{label}: expected one match, got {len(items)}")
    return items[0]


def invoke(binary, mode, args, source=None, dump=None):
    env = dict(os.environ, TERSUS_INPROC_WORKERS=mode, TERSUS_PROFILE="1", TERSUS_TRACE_PACK_ORIGINS="0")
    env.pop("TERSUS_DUMP_PASS_DIR", None)
    if dump is not None:
        env["TERSUS_DUMP_PASS_DIR"] = str(dump)
    result = subprocess.run([binary, *args], input=source, env=env, capture_output=True, timeout=300)
    label = f"{binary.name}, transport {mode}, {' '.join(map(str, args))}"
    require(result.returncode == 0, f"{label}: exit {result.returncode}:\n{result.stderr.decode(errors='replace')[-6000:]}")
    return result


def check_route(result, mode, label):
    route = b"typed" if mode == "1" else b"subprocess"
    require(b"[PROF] val_e0_" + route + b":" in result.stderr, f"{label}: missing {route.decode()} E0 route marker")
    phases = (b"[PROF] f0_parse:", b"[PROF] link_parse:")
    require(all((phase in result.stderr) == (mode == "0") for phase in phases), f"{label}: unexpected parse route")
    require(all(phase in result.stderr for phase in (b"[PROF] finish_lowered_e0:", b"[PROF] e0_link:")),
            f"{label}: missing finish/link profile spans")


def counted_mir(lines, index, count, label):
    count = int(count)
    mir = lines[index:index + count]
    require(count > 0 and len(mir) == count and mir[0] == "tersus-mir 4", f"{label}: missing/truncated proof MIR")
    return "\n".join(mir) + "\n"


def user_mir(reply, label):
    lines = reply.decode().split("\n")
    require(lines[0] == "tersus-elaborated 1" and lines[-2:] == ["end", ""], f"{label}: malformed F0 reply")
    i = only([i for i, line in enumerate(lines) if line == 'module "" none'], f"{label}: stdin module") + 1
    require(lines[i].startswith("lowering ") and lines[i + 1] == "accepted", f"{label}: stdin module not accepted")
    i += 2
    if lines[i] == "interface":
        header = re.fullmatch(r'data (\d+)', lines[i + 1])
        require(header, f"{label}: missing interface count")
        i += 2 + int(header[1])
    else:
        require(lines[i] == "interface none", f"{label}: missing interface header")
        i += 1
    header = re.fullmatch(r'mir (\d+)', lines[i])
    require(header, f"{label}: missing MIR count")
    return counted_mir(lines, i + 1, header[1], label)


def check_sites(mir, expected_calls, expected_sites, label, *, loop_body=False):
    entry = only(re.findall(r'^main "main" [^\n]*\n([\s\S]*?)^end$', mir, re.MULTILINE), f"{label}: entry")
    families = tuple(name.partition("[")[0] + "[" for name in set(expected_calls))
    calls = {}
    for block, body in re.findall(r'^block (\d+)\n([\s\S]*?)(?=^block |\Z)', entry, re.MULTILINE):
        last = body.splitlines()[-1]
        call = CALL.match(last)
        if call and call[1].startswith(families):
            calls[int(block)] = (call[1], last.split())
    require(Counter(name for name, _ in calls.values()) == Counter(expected_calls), f"{label}: wrong fixture calls: {calls}")
    if loop_body:
        body = only(re.findall(r'^loop \d+ body (\d+) ', entry, re.MULTILINE), f"{label}: loop body")
        require(set(calls) == {int(body)}, f"{label}: wrap is not the loop body's call")
    rows = BOUND_SUFFIX.findall(mir)
    if not expected_sites:
        require(not rows, f"{label}: out-of-scope call acquired evidence: {rows}")
        return {}
    row = only(rows, f"{label}: boundregions fnmeta")
    require(row in entry.splitlines(), f"{label}: evidence was not attached to the caller")
    suffix = row.split(" boundregions ", 1)[1].split()
    require(suffix[:2] == ["1", str(len(expected_sites))], f"{label}: wrong version/count: {row}")
    sites = {}
    blocks = set()
    for _ in expected_sites:
        site = SITE.match(" ".join(suffix[2:]))
        require(site, f"{label}: malformed or linked site: {row}")
        sid, block, type_arg, region_arg = map(int, site.groups()[:4])
        tokens = int(site[6])
        start = 2 + len(site[0].split())
        call = suffix[start:start + tokens]
        require(block in calls and call == calls[block][1], f"{label}: site {sid} does not match block {block}'s terminator")
        name = calls[block][0]
        require(type_arg == 0 and REGION_TYPES.get(name) == (region_arg, site[5]), f"{label}: wrong original type/indices: {site[0]}")
        require(sid not in sites and block not in blocks, f"{label}: duplicate site/block: {sid}/{block}")
        sites[sid] = (block, name, tuple(call))
        blocks.add(block)
        suffix = suffix[:2] + suffix[start + tokens:]
    require(len(suffix) == 2 and Counter(s[1] for s in sites.values()) == Counter(expected_sites),
            f"{label}: wrong site multiset or extra tokens: {row}")
    return sites


def check_linked_sites(mir, source_sites, label):
    rows = BOUND_SUFFIX.findall(mir)
    if not source_sites:
        require(not rows, f"{label}: unproved site survived link")
        return
    entry = only(re.findall(r'^main "main" [^\n]*\n([\s\S]*?)^end$', mir, re.MULTILINE), f"{label}: linked entry")
    row = only(rows, f"{label}: linked fnmeta evidence")
    require(row in entry.splitlines(), f"{label}: evidence moved to a different caller")
    caller = re.search(r' def (\d+) boundregions ', row)
    require(caller, f"{label}: caller has no definition ID before decoding the site")
    defs = {int(i): key for i, key in re.findall(r'^def (\d+) [^ ]+ "([^"\n]+)" ', mir, re.MULTILINE)}
    terms = {int(b): body.splitlines()[-1] for b, body in
             re.findall(r'^block (\d+)\n([\s\S]*?)(?=^block |\Z)', entry, re.MULTILINE)}
    suffix = row.split(" boundregions ", 1)[1].split()
    require(suffix[:2] == ["1", str(len(source_sites))], f"{label}: wrong linked count")
    used_sites, used_blocks = set(), set()
    for _ in source_sites:
        site = LINKED_SITE.match(" ".join(suffix[2:]))
        require(site, f"{label}: unlinked or malformed output site: {row}")
        sid, block, type_arg, region_arg = map(int, site.groups()[:4])
        require(sid in source_sites and sid not in used_sites and block not in used_blocks,
                f"{label}: lost or duplicate site {sid}/{block}")
        require(type_arg == 0 and REGION_TYPES[source_sites[sid][1]] == (region_arg, site[5]),
                f"{label}: original binding changed for {sid}")
        call = CALL.match(terms.get(block, ""))
        start = 2 + len(site[0].split())
        end = start + int(site[10])
        require(call and suffix[start:end] == terms[block].split(), f"{label}: stale linked call at {block}")
        require(int(site[6]) == int(caller[1]) and defs.get(int(site[6])) == "main"
                and defs.get(int(site[7])) == "wrap" and defs.get(int(site[8])) == call[1],
                f"{label}: mismatched linked caller, template or target definition: {site[0]}")
        target = re.escape(call[1])
        header = re.search(r'^function "' + target + r'" [^\n]+$', mir, re.MULTILINE)
        sizeparams = re.search(r' sizeparams \d+ (.*?)typeparams ', header[0]) if header else None
        require(sizeparams and sizeparams[1].split().count(f'"@{site[9]}"') == 1,
                f"{label}: allocator formal {site[9]} is not uniquely declared by the target")
        used_sites.add(sid)
        used_blocks.add(block)
        suffix = suffix[:2] + suffix[end:]
    require(len(suffix) == 2, f"{label}: trailing linked-site tokens")


def inspect(binary, source, expected_calls, expected_sites, dump, label, typed_finish=None, typed_link=None):
    # Dumping changes E0 dispatch; live typed acceptance is tested separately.
    linked = invoke(binary, "0", ("mir", "--ghost-data", "-"), source, dump)
    check_route(linked, "0", label)
    fe = only(sorted(dump.glob("*_fe_elaborate.req")), f"{label}: F0 request")
    f0 = invoke(binary, "0", ("replay-pass", "fe", fe, "-o", "-"))
    raw = user_mir(f0.stdout, label)
    loop_body = source == LOOP_BODY
    if loop_body:
        # Match the stdin module's profile, rather than a trial from loading std.
        require(re.search(rb'^\[PROF:F0\] pattern coverage rounds=[1-9]\d* checks=[1-9]\d* hits=\d+\n'
                          rb'\[PROF:F0\] fe_elaborate::', f0.stderr, re.MULTILINE),
                f"{label}: F0 did not report a speculative ref trial for the fixture")
    sites = check_sites(raw, expected_calls, expected_sites, f"{label}: F0 reply", loop_body=loop_body)

    requests = [(p, p.read_text()) for p in sorted(dump.glob("*_em_finish-lowered.req"))]
    finish, req = only([(p, text) for p, text in requests
                        if any(f'\ncall const fn "{name}" ' in text for name in expected_calls)],
                       f"{label}: user finish request")
    lines = req.split("\n")
    header = re.fullmatch(r'program (\d+)', lines[1])
    require(lines[0] == "pass finish-lowered" and header, f"{label}: wrong finish request framing")
    before = counted_mir(lines, 2, header[1], label)
    after = invoke(binary, "0", ("replay-pass", "em", finish, "-o", "-")).stdout.decode()
    require(POSITION.search(before), f"{label}: finish input lacks positions; the probe could accept an echo")
    require(not POSITION.search(after), f"{label}: framed finish-lowered did not strip positions")
    for phase, mir in (("finish request", before), ("finish replay", after)):
        require(check_sites(mir, expected_calls, expected_sites, f"{label}: {phase}") == sites,
                f"{label}: site identity changed at {phase}")

    if typed_finish is not None:
        typed_input = dump / "user-finish-input.mir"
        typed_input.write_text(before)
        typed_out = invoke(typed_finish, "1", (typed_input,)).stdout.decode()
        require(not POSITION.search(typed_out), f"{label}: typed finish-lowered did not strip positions")
        require(typed_out == after, f"{label}: typed finish-lowered MIR differs from framed finish-lowered MIR")

    request = only(sorted(dump.glob("*_em_link.req")), f"{label}: link request").read_bytes()
    link = request.decode().split("\n")
    user = only([(i, m[1]) for i, line in enumerate(link) if (m := re.fullmatch(r'unit "" none (\d+)', line))],
                f"{label}: user link unit")
    incoming = counted_mir(link, user[0] + 1, user[1], label)
    require(check_sites(incoming, expected_calls, expected_sites, f"{label}: actual link input") == sites,
            f"{label}: site identity changed before link")
    check_linked_sites(linked.stdout.decode(), sites, f"{label}: actual link output")
    if typed_link is not None:
        observed = invoke(typed_link, "1", (), request).stdout.decode()
        check_linked_sites(observed, sites, f"{label}: typed link output after in-memory ID checks")
    print(f"{label}: {len(sites)} exact site(s) at F0/finish-lowered and after link", flush=True)
    return sites


def check_mir_format(output, version, label):
    require(output.startswith(f"tersus-mir {version}\n".encode()) and b'\nmain "main" ' in output, f"{label}: missing MIR header/entry")
    require(not BOUND_SUFFIX.search(output.decode()), f"{label}: leaked bound-region evidence")


def check_public_output(binary, baseline, source_sites):
    for mode in ("0", "1"):
        plain = invoke(binary, mode, ("mir", "-"), COMBINED).stdout
        owned = invoke(binary, mode, ("owned", "-"), COMBINED).stdout
        ghost = invoke(binary, mode, ("mir", "--ghost-data", "-"), COMBINED)
        check_route(ghost, mode, f"no-dump mode {mode} linked MIR")
        check_linked_sites(ghost.stdout.decode(), source_sites, f"no-dump mode {mode} linked MIR")
        check_mir_format(plain, 1, f"no-dump mode {mode} plain MIR")
        require(plain == owned, f"mode {mode}: plain mir no longer matches owned")
        require(invoke(binary, mode, ("run", "-"), COMBINED).stdout == b"42\n", f"mode {mode}: expected run to print 42")
        with TemporaryDirectory(prefix="tersus-bound-regions-build-") as tmp:
            built = Path(tmp) / "bounded"
            invoke(binary, mode, ("build", "-", "-o", built), COMBINED)
            require(built.is_file() and built.stat().st_size > 0, f"mode {mode}: build did not write its output")
        if baseline is not None:
            old = invoke(baseline, mode, ("mir", "-"), COMBINED).stdout
            require(old == plain, f"mode {mode}: ordinary MIR changed")
    print("Both no-dump transports: run=42; plain mir == owned; only proof MIR contains linked evidence.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--baseline", type=Path, help="optional D1 binary for exact CLI-output comparison")
    parser.add_argument("--typed-finish", type=Path, help="test-only caller of the matching typed finish-lowered E0 entry")
    parser.add_argument("--typed-link", type=Path, help="test-only caller of the typed link E0 entry")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    baseline = args.baseline.resolve(strict=True) if args.baseline else None
    typed_finish = args.typed_finish.resolve(strict=True) if args.typed_finish else None
    typed_link = args.typed_link.resolve(strict=True) if args.typed_link else None
    with TemporaryDirectory(prefix="tersus-bound-regions-") as tmp:
        for label, source, calls, sites in FIXTURES:
            for mode in ("0", "1"):
                result = invoke(binary, mode, ("check", "-"), source)
                check_route(result, mode, f"{label}: no-dump mode {mode} check")
                require(result.stdout == b"OK\n", f"{label}: mode {mode} check output changed: {result.stdout!r}")
            observed = inspect(binary, source, calls, sites, Path(tmp) / label, label, typed_finish, typed_link)
            if label == "combined":
                combined_sites = observed
    check_public_output(binary, baseline, combined_sites)
    if typed_finish is None:
        print("Typed E0 route proved by no-dump profile markers; no direct typed finish-lowered site readout.")
    else:
        print("Typed E0 finish-lowered matched framed E0 byte for byte, including position removal and site preservation.")


if __name__ == "__main__":
    main()
