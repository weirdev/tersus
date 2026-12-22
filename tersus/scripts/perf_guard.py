#!/usr/bin/env python3
"""Deterministic CI performance gates and local matched-hardware A/B benchmarks for Tersus."""

import argparse
import fnmatch
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
TERSUS_DIR = SCRIPT_DIR.parent
DEFAULT_BUDGETS = TERSUS_DIR / "bootstrap" / "perf_budgets.json"

PROF_RE = re.compile(
    r"^\[(PROF(?::[A-Z0-9]+)?)\]\s+(\S+):\s+(\d+)ms"
    r"(?:\s+\(allocs=(\d+)\s+bytes=(\d+)\s+frees=(\d+)\s+large=(\d+)/(\d+)\))?"
)
RSS_RE = re.compile(r"Maximum resident set size \(kbytes\):\s+(\d+)")
WALL_RE = re.compile(r"Elapsed \(wall clock\) time.*?:\s+([0-9:.]+)")

WARM_CACHE_PATTERNS = (
    "runtime-*.o",
    "entry-*.o",
    "hosted-*.o",
    "validator-*",
    "std-cache-*",
)


def load_budgets(path: Path) -> dict:
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def append_step_summary(markdown: str) -> None:
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path:
        return
    with open(summary_path, "a", encoding="utf-8") as f:
        f.write(markdown)
        if not markdown.endswith("\n"):
            f.write("\n")


def fmt_mb(n_bytes: int) -> str:
    return f"{n_bytes / (1024 * 1024):.1f} MiB"


def fmt_pct(cur: int, base: int) -> str:
    if base <= 0:
        return "n/a"
    delta = ((cur - base) / base) * 100.0
    sign = "+" if delta >= 0 else ""
    return f"{sign}{delta:.1f}%"


def count_memcpy(path: Path) -> int:
    count = 0
    needle = b"llvm.memcpy"
    with open(path, "rb") as f:
        for line in f:
            count += line.count(needle)
    return count


def parse_prof_output(text: str) -> tuple[dict, int | None]:
    """Parse [PROF*] lines, aggregating duplicate phase names by summing.

    If any invocation of a phase lacks numeric alloc stats (e.g. forked workers
    reporting `(allocs=n/a; forked workers)`), invalidate its alloc fields to None
    rather than returning a partial sum.
    """
    phases: dict[str, dict] = {}
    max_rss_kb = None
    for line in text.splitlines():
        m_rss = RSS_RE.search(line)
        if m_rss:
            max_rss_kb = int(m_rss.group(1))
        m = PROF_RE.match(line.strip())
        if not m:
            continue
        name = m.group(2)
        ms = int(m.group(3))
        entry = phases.setdefault(
            name,
            {
                "tag": m.group(1),
                "ms": 0,
                "allocs": None,
                "bytes": None,
                "large": None,
                "large_bytes": None,
                "has_na": False,
                "count": 0,
            },
        )
        entry["ms"] += ms
        entry["count"] += 1
        if m.group(4) is not None and not entry["has_na"]:
            allocs = int(m.group(4))
            nbytes = int(m.group(5))
            large = int(m.group(7))
            large_bytes = int(m.group(8))
            entry["allocs"] = allocs if entry["allocs"] is None else entry["allocs"] + allocs
            entry["bytes"] = nbytes if entry["bytes"] is None else entry["bytes"] + nbytes
            entry["large"] = large if entry["large"] is None else entry["large"] + large
            entry["large_bytes"] = large_bytes if entry["large_bytes"] is None else entry["large_bytes"] + large_bytes
        else:
            entry["has_na"] = True
            entry["allocs"] = None
            entry["bytes"] = None
            entry["large"] = None
            entry["large_bytes"] = None
    return phases, max_rss_kb


STRUCTURAL_CLONE_DEF_RE = re.compile(r'^define\b[^@(]*@"?(?:[A-Za-z0-9]+_)?clone\.')


def count_structural_clone_defs(ll_path: Path) -> int:
    count = 0
    with ll_path.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            if line.startswith("define") and STRUCTURAL_CLONE_DEF_RE.match(line):
                count += 1
    return count


def cmd_check_ir(args: argparse.Namespace) -> int:
    budgets = load_budgets(Path(args.budgets))
    ir_budgets = budgets["ir_units"]
    files = {
        "compiler": Path(args.compiler_ll),
        "frontend": Path(args.frontend_ll),
        "emitter": Path(args.emitter_ll),
        "tersus": Path(args.tersus_ll),
    }

    budget_failures = []
    invariant_failures = []
    rows = [
        "### Bootstrap IR Size, `llvm.memcpy` Budget & Zero-`clone.*` Invariant",
        "",
        "| Unit | Size | Budget | vs Baseline | `llvm.memcpy` | Budget | vs Baseline | `clone.*` | Status |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for unit, path in files.items():
        if not path.is_file():
            print(f"ERROR: missing IR file for {unit}: {path}", file=sys.stderr)
            return 2
        sz = path.stat().st_size
        mc = count_memcpy(path)
        cl = count_structural_clone_defs(path)
        b = ir_budgets[unit]
        ok_sz = sz <= b["max_bytes"]
        ok_mc = mc <= b["max_memcpy"]
        ok_cl = cl == 0
        status = "OK" if (ok_sz and ok_mc and ok_cl) else "FAIL"
        if not ok_sz:
            budget_failures.append(f"{unit}.ll size {sz:,} bytes ({fmt_mb(sz)}) > budget {b['max_bytes']:,} ({fmt_mb(b['max_bytes'])})")
        if not ok_mc:
            budget_failures.append(f"{unit}.ll llvm.memcpy count {mc:,} > budget {b['max_memcpy']:,}")
        if not ok_cl:
            invariant_failures.append(f"{unit}.ll defines {cl} retired structural clone.* helper(s); expected 0 (no-implicit-clones invariant)")
        rows.append(
            f"| `{unit}` | {fmt_mb(sz)} | {fmt_mb(b['max_bytes'])} | {fmt_pct(sz, b['baseline_bytes'])} "
            f"| {mc:,} | {b['max_memcpy']:,} | {fmt_pct(mc, b['baseline_memcpy'])} | {cl} | {status} |"
        )

    md = "\n".join(rows) + "\n"
    print(md)
    append_step_summary(md)

    failures = budget_failures + invariant_failures
    if failures:
        print("PERF GUARD FAILED:", file=sys.stderr)
        for msg in failures:
            print(f"  - {msg}", file=sys.stderr)
        if budget_failures:
            print("Update tersus/bootstrap/perf_budgets.json explicitly if this increase is intentional.", file=sys.stderr)
        return 1
    return 0


def cmd_check_alloc(args: argparse.Namespace) -> int:
    budgets = load_budgets(Path(args.budgets))
    wl = budgets["alloc_workload"]
    tersus_bin = Path(args.tersus_bin).resolve()
    if not tersus_bin.is_file():
        print(f"ERROR: tersus binary not found: {tersus_bin}", file=sys.stderr)
        return 2

    # Pre-warm validator and std-cache unprofiled so cold caches never emit
    # duplicate [PROF:F0]/[PROF:E0] lines inside the measured invocation.
    warm_env = os.environ.copy()
    warm_env.pop("TERSUS_PROFILE", None)
    warm_env.pop("TERSUS_ALLOC_STATS", None)
    warm_env.setdefault("TERSUS_VAL_WORKERS", "4")
    warm = subprocess.run(
        [str(tersus_bin), "check", "examples/hello.tersus"],
        cwd=str(TERSUS_DIR),
        env=warm_env,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        text=True,
    )
    if warm.returncode != 0:
        print(f"ERROR: warm-up `check examples/hello.tersus` failed (rc={warm.returncode})", file=sys.stderr)
        print(warm.stderr[-2000:], file=sys.stderr)
        return warm.returncode

    env = warm_env.copy()
    env["TERSUS_PROFILE"] = "1"
    env["TERSUS_ALLOC_STATS"] = "1"

    cmd = [str(tersus_bin), wl["command"], wl["target"]]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=str(TERSUS_DIR), env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    dt = time.monotonic() - t0
    if proc.returncode != 0:
        print(f"ERROR: {' '.join(cmd)} exited with {proc.returncode}", file=sys.stderr)
        print(proc.stderr[-2000:], file=sys.stderr)
        return proc.returncode

    phases, _ = parse_prof_output(proc.stderr)
    failures = []
    rows = [
        f"### Deterministic Allocation Budget (`{wl['command']} {wl['target']}`, {dt:.1f}s)",
        "",
        "| Phase | Allocs | Budget | Bytes | Budget | Large (>1 MiB) | Budget | Status |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for name, b in wl["phases"].items():
        got = phases.get(name)
        if not got or got["allocs"] is None:
            failures.append(f"missing deterministic alloc stats for phase `{name}`")
            rows.append(f"| `{name}` | missing | {b['max_allocs']:,} | missing | {fmt_mb(b['max_bytes'])} | missing | {b['max_large']} | MISSING |")
            continue
        ok_a = got["allocs"] <= b["max_allocs"]
        ok_b = got["bytes"] <= b["max_bytes"]
        ok_l = got["large"] <= b["max_large"]
        status = "OK" if (ok_a and ok_b and ok_l) else "FAIL"
        if not ok_a:
            failures.append(f"`{name}` allocs {got['allocs']:,} ({fmt_pct(got['allocs'], b['baseline_allocs'])}) > budget {b['max_allocs']:,}")
        if not ok_b:
            failures.append(f"`{name}` bytes {got['bytes']:,} ({fmt_pct(got['bytes'], b['baseline_bytes'])}) > budget {b['max_bytes']:,}")
        if not ok_l:
            failures.append(f"`{name}` large allocs {got['large']} > budget {b['max_large']}")
        rows.append(
            f"| `{name}` | {got['allocs']:,} ({fmt_pct(got['allocs'], b['baseline_allocs'])}) | {b['max_allocs']:,} "
            f"| {fmt_mb(got['bytes'])} ({fmt_pct(got['bytes'], b['baseline_bytes'])}) | {fmt_mb(b['max_bytes'])} "
            f"| {got['large']} | {b['max_large']} | {status} |"
        )

    md = "\n".join(rows) + "\n"
    print(md)
    append_step_summary(md)

    if failures:
        print("PERF GUARD FAILED (allocation budget exceeded):", file=sys.stderr)
        for msg in failures:
            print(f"  - {msg}", file=sys.stderr)
        print("Update tersus/bootstrap/perf_budgets.json explicitly if this increase is intentional.", file=sys.stderr)
        return 1
    return 0


def cmd_summarize_unit(args: argparse.Namespace) -> int:
    budgets = load_budgets(Path(args.budgets))
    log_path = Path(args.prof_log)
    if not log_path.is_file():
        print(f"ERROR: profile log not found: {log_path}", file=sys.stderr)
        return 2
    text = log_path.read_text(encoding="utf-8", errors="replace")
    phases, max_rss_kb = parse_prof_output(text)
    wall = None
    for line in text.splitlines():
        m = WALL_RE.search(line)
        if m:
            wall = m.group(1)

    key_phases = [
        "f0_call",
        "finish_lowered_e0",
        "e0_link",
        "val_encode",
        "val_run",
        "lower_erase",
        "lower_prune_expand",
        "emit_mono",
        "emit_ownership",
        "emit_verify",
        "ir_opt",
        "ir_fns",
        "emit_mono_own_ir",
        "compile_unit_total",
    ]
    rows = [
        f"### Bootstrap Unit Profile: `{args.unit}`",
        "",
        "| Metric | Value |",
        "|---|---:|",
    ]
    if wall:
        rows.append(f"| Wall time | `{wall}` |")
    rss_limit = budgets.get("bootstrap_max_rss_kb", {}).get(args.unit)
    rss_fail = None
    if max_rss_kb is not None:
        rss_str = f"{max_rss_kb / (1024 * 1024):.2f} GiB"
        if rss_limit is not None:
            lim_str = f"{rss_limit / (1024 * 1024):.2f} GiB"
            rows.append(f"| Peak RSS (budget {lim_str}) | `{rss_str}` |")
            if max_rss_kb > rss_limit:
                rss_fail = f"`{args.unit}` peak RSS {max_rss_kb:,} KB ({rss_str}) > budget {rss_limit:,} KB ({lim_str})"
        else:
            rows.append(f"| Peak RSS | `{rss_str}` |")

    for p in key_phases:
        if p in phases:
            rows.append(f"| `{p}` | `{phases[p]['ms'] / 1000.0:.2f}s` |")

    md = "\n".join(rows) + "\n"
    print(md)
    append_step_summary(md)
    if rss_fail:
        print(f"PERF GUARD FAILED: {rss_fail}", file=sys.stderr)
        return 1
    return 0


LARGE_UPDATE_RE = re.compile(r"\b(?:St|LowSt)\s*\{[^;\n]*\.\.(?:st|ls)\b")
VAL_LARGE_UPDATE_RE = re.compile(
    r"\b(?:ValidatorContext|ExecutionState|GoalSlice|FloatStatus|FactIndex|HullIndex|HullForm|SweepWork|EntailmentCache|LoopFrame|HullFacts|Arrival|Trunk)\s*\{[^;}\n]*\.\."
)
HOT_CLONE_RE = re.compile(r"\bclone\s*\(\s*(?:p\.functions|p\.types|st\.tys|st\.nodes)\s*\)")
PAR_CALL_START_RE = re.compile(r"\bparseParallelFunctions\s*\(")


def strip_strings_and_comments(line: str) -> str:
    """Replace string literal contents and strip trailing // comments so lint avoids false positives."""
    out = []
    in_str = False
    esc = False
    i = 0
    n = len(line)
    while i < n:
        c = line[i]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
                out.append('"')
        else:
            if c == '"':
                in_str = True
                out.append('"')
            elif c == "/" and i + 1 < n and line[i + 1] == "/":
                break
            else:
                out.append(c)
        i += 1
    return "".join(out)


def count_call_args_same_line(code: str, open_paren_idx: int) -> int | None:
    """Return top-level argument count if the call closes on this line, else None."""
    depth = 1
    i = open_paren_idx + 1
    n = len(code)
    commas = 0
    has_token = False
    while i < n and depth > 0:
        c = code[i]
        if c in "([{":
            depth += 1
            has_token = True
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return (commas + 1) if has_token else 0
        elif c == "," and depth == 1:
            commas += 1
        elif not c.isspace():
            has_token = True
        i += 1
    return None


def check_line_antipatterns(rel_path: str, lineno: int, line: str) -> list[str]:
    if "perf-lint: allow" in line:
        return []
    code = strip_strings_and_comments(line)
    stripped = code.lstrip()
    if not stripped:
        return []
    issues = []
    if rel_path.startswith("tersus/lib/elaborate/") and LARGE_UPDATE_RE.search(code):
        issues.append(
            f"{rel_path}:{lineno}: large struct `..st`/`..ls` update — prefer in-place field writes "
            f"(`tmp = expr; st.field = tmp;`) or annotate with `// perf-lint: allow` if restoring partially moved fields"
        )
    if rel_path.startswith("tersus/lib/validation/") and VAL_LARGE_UPDATE_RE.search(code):
        issues.append(
            f"{rel_path}:{lineno}: large validator struct `..base` update — prefer in-place field writes "
            f"(with `mem::replace` on partial moves) or annotate with `// perf-lint: allow`"
        )
    if (rel_path.startswith("tersus/lib/mir/") or rel_path.startswith("tersus/lib/elaborate/")) and HOT_CLONE_RE.search(code):
        issues.append(
            f"{rel_path}:{lineno}: full table/list clone (`clone(p.functions|p.types|st.tys|st.nodes)`) — borrow by index instead "
            f"(or annotate with `// perf-lint: allow` if required)"
        )
    return issues


def cmd_lint(args: argparse.Namespace) -> int:
    repo_root = TERSUS_DIR.parent
    issues: list[str] = []

    if args.all:
        for base in [
            TERSUS_DIR / "lib" / "elaborate",
            TERSUS_DIR / "lib" / "mir",
            TERSUS_DIR / "lib" / "validation",
            TERSUS_DIR / "compiler",
        ]:
            for path in sorted(base.rglob("*.tersus")):
                rel = path.relative_to(repo_root).as_posix()
                for idx, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                    issues.extend(check_line_antipatterns(rel, idx, line))
    else:
        base_ref = args.base
        rev = subprocess.run(["git", "-C", str(repo_root), "rev-parse", "--verify", base_ref], capture_output=True, text=True)
        if rev.returncode != 0:
            print(f"lint: base ref `{base_ref}` not present locally; skipping diff-scoped lint.")
            return 0
        # Use triple-dot when a merge-base exists, falling back to two-dot for shallow CI clones.
        mb = subprocess.run(["git", "-C", str(repo_root), "merge-base", base_ref, "HEAD"], capture_output=True, text=True)
        diff_range = f"{base_ref}...HEAD" if mb.returncode == 0 else f"{base_ref}..HEAD"
        diff = subprocess.run(
            ["git", "-C", str(repo_root), "diff", "--unified=0", diff_range, "--", "tersus/lib", "tersus/compiler"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        cur_file = ""
        cur_line = 0
        for line in diff.splitlines():
            if line.startswith("+++ b/"):
                cur_file = line[6:]
            elif line.startswith("@@ "):
                m = re.search(r"\+(\d+)", line)
                if m:
                    cur_line = int(m.group(1))
            elif line.startswith("+") and not line.startswith("+++"):
                issues.extend(check_line_antipatterns(cur_file, cur_line, line[1:]))
                cur_line += 1

    if issues:
        print(f"PERF LINT: {len(issues)} anti-pattern(s) found:", file=sys.stderr)
        for msg in issues:
            print(f"  - {msg}", file=sys.stderr)
        return 1
    print("PERF LINT OK (0 anti-patterns).")
    return 0


def seed_warm_cache(dst: Path) -> None:
    """Symlink only allowlisted prebuilt artifacts so A/B skips validator rebuilds without sharing tmp/ or verdicts."""
    src_env = os.environ.get("TERSUS_CACHE_DIR")
    src = Path(src_env) if src_env else Path.home() / ".cache" / "tersus"
    if not src.is_dir():
        return
    for item in src.iterdir():
        if not any(fnmatch.fnmatch(item.name, pat) for pat in WARM_CACHE_PATTERNS):
            continue
        target = dst / item.name
        if not target.exists():
            try:
                target.symlink_to(item)
            except OSError:
                pass


def run_ab_workload(bin_path: Path, cmd_args: list[str], workers: int, cache_dir: Path) -> tuple[dict, float, int | None]:
    seed_warm_cache(cache_dir)
    env = os.environ.copy()
    env["TERSUS_VAL_WORKERS"] = str(workers)
    env["TERSUS_CACHE_DIR"] = str(cache_dir)
    env["TERSUS_BIN"] = str(bin_path)

    # Warm validator + std cache unprofiled so cold build costs don't skew A/B deltas.
    warm_env = env.copy()
    warm_env.pop("TERSUS_PROFILE", None)
    warm_env.pop("TERSUS_ALLOC_STATS", None)
    subprocess.run(
        [str(bin_path), "check", "examples/hello.tersus"],
        cwd=str(TERSUS_DIR),
        env=warm_env,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        check=True,
    )

    env["TERSUS_PROFILE"] = "1"
    env["TERSUS_ALLOC_STATS"] = "1"
    time_bin = "/usr/bin/time" if os.path.exists("/usr/bin/time") else None
    full_cmd = ([time_bin, "-v"] if time_bin else []) + [str(bin_path)] + cmd_args
    t0 = time.monotonic()
    proc = subprocess.run(full_cmd, cwd=str(TERSUS_DIR), env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    dt = time.monotonic() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"{' '.join(full_cmd)} failed (rc={proc.returncode}):\n{proc.stderr[-1500:]}")
    phases, max_rss_kb = parse_prof_output(proc.stderr)
    return phases, dt, max_rss_kb


def replay_hint(phase: str, cmd_args: list[str]) -> str:
    mode = "fe" if phase.startswith("fe_") or phase.startswith("f0_") else "em"
    dump_cmd = " ".join(cmd_args)
    return (
        f"TERSUS_DUMP_PASS_DIR=/tmp/tersus-dump ./tersus {dump_cmd} >/dev/null && "
        f"ls /tmp/tersus-dump/*_{mode}_*.req  # then: ./tersus replay-pass {mode} <chosen.req>"
    )


def cmd_ab(args: argparse.Namespace) -> int:
    base_bin = Path(args.base_bin).resolve()
    head_bin = Path(args.head_bin).resolve()
    for label, p in [("base", base_bin), ("head", head_bin)]:
        if not p.is_file():
            print(f"ERROR: {label} binary not found: {p}", file=sys.stderr)
            return 2

    regressions = []
    with tempfile.TemporaryDirectory(prefix="tersus-ab-base-") as c_base_s, tempfile.TemporaryDirectory(prefix="tersus-ab-head-") as c_head_s:
        c_base = Path(c_base_s)
        c_head = Path(c_head_s)
        if args.bootstrap:
            workloads = [
                (unit, ["bootstrap", "--emit-unit", unit, str(c_base / f"{unit}.ll")], ["bootstrap", "--emit-unit", unit, str(c_head / f"{unit}.ll")], ["bootstrap", "--emit-unit", unit, f"/tmp/{unit}.ll"])
                for unit in ("compiler", "frontend", "emitter")
            ]
        elif args.quick:
            w = ["check", "lib/data/codec/codec.tersus"]
            workloads = [("codec", w, w, w)]
        else:
            w = ["llvm", "lib/validation/driver.tersus"]
            workloads = [("driver", w, w, w)]

        for label, b_args, h_args, hint_args in workloads:
            print(f"\n=== A/B Workload: {label} (`tersus {' '.join(hint_args)}`, workers={args.workers}) ===")
            b_phases, b_wall, b_rss = run_ab_workload(base_bin, b_args, args.workers, c_base)
            h_phases, h_wall, h_rss = run_ab_workload(head_bin, h_args, args.workers, c_head)

            print(f"Wall time: base={b_wall:.2f}s  head={h_wall:.2f}s  delta={fmt_pct(int(h_wall * 1000), int(b_wall * 1000))}")
            if b_rss and h_rss:
                print(f"Peak RSS:  base={b_rss / (1024 * 1024):.2f} GiB  head={h_rss / (1024 * 1024):.2f} GiB  delta={fmt_pct(h_rss, b_rss)}")
            print(f"{'Phase':28s} {'Base ms':>9s} {'Head ms':>9s} {'Delta':>8s} {'Allocs delta':>13s} {'Status':>8s}")
            print("-" * 80)

            all_names = list(dict.fromkeys(list(b_phases.keys()) + list(h_phases.keys())))
            for name in all_names:
                bp = b_phases.get(name)
                hp = h_phases.get(name)
                if not bp or not hp:
                    continue
                b_ms, h_ms = bp["ms"], hp["ms"]
                ms_reg = (h_ms - b_ms) > 200 and b_ms > 0 and ((h_ms - b_ms) / b_ms) > (args.max_time_regression / 100.0)
                a_delta_str = "n/a"
                a_reg = False
                if bp["allocs"] is not None and hp["allocs"] is not None and bp["allocs"] > 0:
                    a_delta_str = fmt_pct(hp["allocs"], bp["allocs"])
                    a_reg = ((hp["allocs"] - bp["allocs"]) / bp["allocs"]) > (args.max_alloc_regression / 100.0)
                flag = "REGRESS" if (ms_reg or a_reg) else "ok"
                if ms_reg or a_reg:
                    regressions.append((label, name, b_ms, h_ms, a_delta_str, hint_args))
                if b_ms >= 50 or h_ms >= 50 or ms_reg or a_reg:
                    print(f"{name:28s} {b_ms:9d} {h_ms:9d} {fmt_pct(h_ms, b_ms):>8s} {a_delta_str:>13s} {flag:>8s}")

    if regressions:
        print("\nA/B REGRESSIONS DETECTED:", file=sys.stderr)
        for label, name, b_ms, h_ms, a_delta, hint_args in regressions:
            print(f"  - [{label}] `{name}`: {b_ms}ms -> {h_ms}ms (allocs {a_delta})", file=sys.stderr)
            print(f"    isolate: {replay_hint(name, hint_args)}", file=sys.stderr)
        return 1
    print("\nA/B BENCHMARK OK (no regressions above threshold).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Tersus deterministic CI & local performance regression guards.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_ir = sub.add_parser("check-ir", help="Check emitted bootstrap unit IR sizes and llvm.memcpy counts.")
    p_ir.add_argument("compiler_ll")
    p_ir.add_argument("frontend_ll")
    p_ir.add_argument("emitter_ll")
    p_ir.add_argument("tersus_ll")
    p_ir.add_argument("--budgets", default=str(DEFAULT_BUDGETS))
    p_ir.set_defaults(func=cmd_check_ir)

    p_alloc = sub.add_parser("check-alloc", help="Run deterministic TERSUS_ALLOC_STATS budget check.")
    p_alloc.add_argument("tersus_bin")
    p_alloc.add_argument("--budgets", default=str(DEFAULT_BUDGETS))
    p_alloc.set_defaults(func=cmd_check_alloc)

    p_sum = sub.add_parser("summarize-unit", help="Summarize bootstrap unit [PROF] log and check peak RSS budget.")
    p_sum.add_argument("unit", choices=["compiler", "frontend", "emitter"])
    p_sum.add_argument("prof_log")
    p_sum.add_argument("--budgets", default=str(DEFAULT_BUDGETS))
    p_sum.set_defaults(func=cmd_summarize_unit)

    p_lint = sub.add_parser("lint", help="Fast static lint for compiler performance anti-patterns.")
    p_lint.add_argument("--base", default="origin/master", help="Git base ref for diff-scoped lint.")
    p_lint.add_argument("--all", action="store_true", help="Audit all files instead of only added lines vs --base.")
    p_lint.set_defaults(func=cmd_lint)

    p_ab = sub.add_parser("ab", help="Matched-hardware A/B benchmark (base binary vs head binary).")
    p_ab.add_argument("--base-bin", required=True, help="Path to baseline (master) tersus binary.")
    p_ab.add_argument("--head-bin", required=True, help="Path to PR tersus binary.")
    p_ab.add_argument("--quick", action="store_true", help="Fast ~30-75s workload (lib/data/codec/codec.tersus).")
    p_ab.add_argument("--bootstrap", action="store_true", help="Full 3-unit bootstrap A/B (~16m).")
    p_ab.add_argument("--workers", type=int, default=4, help="TERSUS_VAL_WORKERS (default 4, matches CI).")
    p_ab.add_argument("--max-time-regression", type=float, default=15.0, help="Flag phases >N%% slower (and >200ms).")
    p_ab.add_argument("--max-alloc-regression", type=float, default=10.0, help="Flag phases with >N%% more allocs.")
    p_ab.set_defaults(func=cmd_ab)

    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
