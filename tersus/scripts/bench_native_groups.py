#!/usr/bin/env python3
"""Matched-hardware benchmark harness and release gate for --experimental-native-groups."""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import fnmatch
import json
import os
from pathlib import Path
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time

SCRIPT_DIR = Path(__file__).resolve().parent
TERSUS_DIR = SCRIPT_DIR.parent

MAX_JOBS = 8
OFFSET_MAX = 100_000

TRACE_REQUIRED_FIELDS = (
    "groups",
    "built",
    "cached",
    "consumer_proof_reused",
    "consumer_obj_reused",
    "parallel_levels",
    "max_inflight",
    "fallback",
)
TRACE_BOOL_FIELDS = frozenset(("consumer_proof_reused", "consumer_obj_reused", "fallback"))

WARM_CACHE_PATTERNS = (
    "runtime-*.o",
    "entry-*.o",
    "hosted-*.o",
    "validator-*",
    "std-cache-*",
)

SCRUB_ENV_VARS = (
    "TERSUS_PROFILE",
    "TERSUS_ALLOC_STATS",
    "TERSUS_DUMP_PASS_DIR",
    "TERSUS_PROFILE_BUILD",
    "TERSUS_NO_STD_CACHE",
    "TERSUS_INPROC_WORKERS",
    "TERSUS_CLANG_JOBS",
)

EXECUTOR_ERROR_MARKERS = (
    "Parse error",
    "lib-build failed",
    "native groups strict refused",
    "could not read",
    "could not compute",
    "command timed out",
    "Traceback (most recent call last)",
)

CPU_LIST_RE = re.compile(r"^\d+(?:-\d+)?(?:,\d+(?:-\d+)?)*$")
TIME_V_RSS_RE = re.compile(r"Maximum resident set size \(kbytes\):\s+(\d+)")
VMRSS_RE = re.compile(r"^VmRSS:\s+(\d+)\s+kB$", re.MULTILINE)
VMHWM_RE = re.compile(r"^VmHWM:\s+(\d+)\s+kB$", re.MULTILINE)
PROC_STATE_RE = re.compile(r"^State:\s+([A-Za-z])", re.MULTILINE)
MAIN_VALIDATION_RE = re.compile(r"\bin\s+main(?:#\d+)?\b")


@dataclass(frozen=True)
class NativeGroupsTrace:
    groups: int
    built: int
    cached: int
    consumer_proof_reused: int
    consumer_obj_reused: int
    parallel_levels: int
    max_inflight: int
    fallback: int
    reason: str = ""
    raw: str = ""


@dataclass(frozen=True)
class RssMeasurement:
    whole_tree_peak_rss_kb: int
    whole_tree_method: str
    single_proc_peak_rss_kb: int | None
    single_proc_method: str
    proc_samples: int
    max_live_procs: int


@dataclass(frozen=True)
class RunOutcome:
    returncode: int
    stdout: str
    stderr: str


@dataclass(frozen=True)
class BuildMeasurement:
    wall_s: float
    rss: RssMeasurement
    returncode: int
    stdout: str
    stderr: str
    trace: NativeGroupsTrace | None
    trace_count: int
    binary_outcome: RunOutcome | None = None
    trace_error: str | None = None


@dataclass(frozen=True)
class GateCheck:
    name: str
    passed: bool
    detail: str


def validate_cpu_list(cpu_list: str) -> str:
    spec = cpu_list.strip()
    if not spec or not CPU_LIST_RE.match(spec):
        raise ValueError(f"invalid --cpu-list {cpu_list!r} (expected e.g. '96-127' or '0,2,4-7')")
    for part in spec.split(","):
        if "-" in part:
            lo_s, hi_s = part.split("-", 1)
            if int(lo_s) > int(hi_s):
                raise ValueError(f"invalid --cpu-list range {part!r}: start > end")
    return spec


def format_cpu_affinity(cpus: set[int]) -> str:
    if not cpus:
        return "unknown"
    ordered = sorted(cpus)
    ranges: list[str] = []
    start = prev = ordered[0]
    for c in ordered[1:]:
        if c == prev + 1:
            prev = c
        else:
            ranges.append(f"{start}-{prev}" if start != prev else str(start))
            start = prev = c
    ranges.append(f"{start}-{prev}" if start != prev else str(start))
    return ",".join(ranges)


def select_effective_cpu_list(
    cpu_list_arg: str | None,
    *,
    jobs: int,
    available_cpus: set[int] | None,
    has_taskset: bool,
) -> tuple[str | None, str]:
    """Return (taskset_cpu_list, display_affinity), auto-pinning to min(jobs, available) when unspecified."""
    if cpu_list_arg is not None:
        spec = validate_cpu_list(cpu_list_arg)
        if not has_taskset:
            raise RuntimeError(f"--cpu-list {spec!r} requested, but `taskset` was not found in PATH")
        return spec, spec

    if has_taskset and available_cpus:
        ordered = sorted(available_cpus)
        pinned = set(ordered[: min(jobs, len(ordered))])
        spec = format_cpu_affinity(pinned)
        return spec, spec

    return None, format_cpu_affinity(available_cpus or set())


def default_seed_cache_dir(env: dict[str, str] | None = None) -> Path:
    src_env = os.environ if env is None else env
    explicit = src_env.get("TERSUS_CACHE_DIR", "").strip()
    if explicit:
        return Path(explicit).resolve()
    xdg = src_env.get("XDG_CACHE_HOME", "").strip()
    if xdg:
        return (Path(xdg) / "tersus-native").resolve()
    return (Path.home() / ".cache" / "tersus-native").resolve()


def extract_trace_lines(stderr: str) -> list[str]:
    return [line.strip() for line in stderr.splitlines() if line.strip().startswith("native_groups:")]


def parse_trace_line(line: str) -> NativeGroupsTrace:
    stripped = line.strip()
    if not stripped.startswith("native_groups:"):
        raise ValueError(f"trace line must start with 'native_groups:': {line!r}")
    body = stripped[len("native_groups:") :].strip()
    if not body:
        raise ValueError("empty native_groups trace body")

    head, sep, reason = body.partition(" reason=")
    if not sep and head.startswith("reason="):
        raise ValueError("native_groups trace missing numeric fields")

    parsed: dict[str, int] = {}
    for tok in head.split():
        if "=" not in tok:
            raise ValueError(f"malformed native_groups trace token: {tok!r}")
        key, val = tok.split("=", 1)
        if not key or key in parsed:
            raise ValueError(f"duplicate or empty native_groups trace key: {key!r}")
        if not re.fullmatch(r"\d+", val):
            raise ValueError(f"non-integer native_groups trace value for {key!r}: {val!r}")
        num = int(val)
        if key in TRACE_BOOL_FIELDS and num not in (0, 1):
            raise ValueError(f"expected 0 or 1 for {key!r}, got {num}")
        parsed[key] = num

    missing = [k for k in TRACE_REQUIRED_FIELDS if k not in parsed]
    if missing:
        raise ValueError(f"missing required native_groups trace field(s): {', '.join(missing)}")

    return NativeGroupsTrace(
        groups=parsed["groups"],
        built=parsed["built"],
        cached=parsed["cached"],
        consumer_proof_reused=parsed["consumer_proof_reused"],
        consumer_obj_reused=parsed["consumer_obj_reused"],
        parallel_levels=parsed["parallel_levels"],
        max_inflight=parsed["max_inflight"],
        fallback=parsed["fallback"],
        reason=reason.strip() if sep else "",
        raw=stripped,
    )


def parse_trace_from_stderr(stderr: str) -> tuple[NativeGroupsTrace | None, int]:
    lines = extract_trace_lines(stderr)
    if not lines:
        return None, 0
    return parse_trace_line(lines[0]), len(lines)


def parse_time_v_max_rss_kb(text: str) -> int | None:
    m = TIME_V_RSS_RE.search(text)
    return int(m.group(1)) if m else None


def _collect_pids_via_task_children(root_pid: int, proc_root: Path) -> set[int] | None:
    """Fast O(tree_size) walk via /proc/<pid>/task/*/children; returns None if unsupported."""
    root_task_dir = proc_root / str(root_pid) / "task"
    if not root_task_dir.is_dir():
        return None
    try:
        tids = [t for t in root_task_dir.iterdir() if t.name.isdigit()]
    except OSError:
        return None
    if not tids or not any((t / "children").is_file() for t in tids):
        return None

    tree_pids: set[int] = set()
    stack = [root_pid]
    while stack:
        pid = stack.pop()
        if pid in tree_pids:
            continue
        tree_pids.add(pid)
        task_dir = proc_root / str(pid) / "task"
        try:
            task_entries = list(task_dir.iterdir())
        except OSError:
            continue
        for t_entry in task_entries:
            if not t_entry.name.isdigit():
                continue
            try:
                child_text = (t_entry / "children").read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for tok in child_text.split():
                if tok.isdigit():
                    cpid = int(tok)
                    if cpid not in tree_pids:
                        stack.append(cpid)
    return tree_pids


def _collect_pids_via_proc_scan(root_pid: int, proc_root: Path, root_pgid: int | None) -> set[int]:
    children: dict[int, list[int]] = {}
    pgid_matches: list[int] = []
    seen_pids: set[int] = set()

    try:
        entries = list(proc_root.iterdir())
    except OSError:
        return set()

    for entry in entries:
        name = entry.name
        if not name.isdigit():
            continue
        pid = int(name)
        try:
            stat_text = (entry / "stat").read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        rparen = stat_text.rfind(")")
        if rparen < 0:
            continue
        fields = stat_text[rparen + 1 :].split()
        if len(fields) < 3:
            continue
        try:
            ppid = int(fields[1])
            pgrp = int(fields[2])
        except ValueError:
            continue
        seen_pids.add(pid)
        children.setdefault(ppid, []).append(pid)
        if root_pgid is not None and pgrp == root_pgid:
            pgid_matches.append(pid)

    tree_pids: set[int] = set()
    stack: list[int] = []
    if root_pid in seen_pids:
        stack.append(root_pid)
    for pid in pgid_matches:
        if pid in seen_pids:
            stack.append(pid)

    while stack:
        pid = stack.pop()
        if pid in tree_pids:
            continue
        tree_pids.add(pid)
        for child in children.get(pid, ()):
            if child not in tree_pids:
                stack.append(child)
    return tree_pids


def read_proc_tree_snapshot(
    root_pid: int,
    *,
    proc_root: Path = Path("/proc"),
    root_pgid: int | None = None,
    exclude_root: bool = False,
) -> tuple[int, int, int]:
    """Return (sum_vmrss_kb, max_vmhwm_kb, live_proc_count) for root_pid's live process tree."""
    if not proc_root.is_dir():
        return 0, 0, 0

    tree_pids = _collect_pids_via_task_children(root_pid, proc_root)
    if tree_pids is None:
        tree_pids = _collect_pids_via_proc_scan(root_pid, proc_root, root_pgid)

    if exclude_root:
        tree_pids.discard(root_pid)

    total_rss_kb = 0
    max_hwm_kb = 0
    live_count = 0
    for pid in tree_pids:
        try:
            status_text = (proc_root / str(pid) / "status").read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        m_state = PROC_STATE_RE.search(status_text)
        if m_state and m_state.group(1) == "Z":
            continue
        live_count += 1
        m_rss = VMRSS_RE.search(status_text)
        if m_rss:
            total_rss_kb += int(m_rss.group(1))
        m_hwm = VMHWM_RE.search(status_text)
        if m_hwm:
            hwm = int(m_hwm.group(1))
            if hwm > max_hwm_kb:
                max_hwm_kb = hwm

    return total_rss_kb, max_hwm_kb, live_count


def _terminate_process_group(proc: subprocess.Popen[str], grace_s: float = 2.0) -> None:
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except OSError:
        try:
            proc.terminate()
        except OSError:
            pass
    try:
        proc.wait(timeout=grace_s)
        return
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except OSError:
        try:
            proc.kill()
        except OSError:
            pass
    try:
        proc.wait(timeout=5.0)
    except subprocess.TimeoutExpired:
        pass


def build_rss_measurement(
    *,
    peak_tree_rss_kb: int,
    peak_proc_hwm_kb: int,
    single_time_v_kb: int | None,
    proc_samples: int,
    max_live_procs: int,
) -> RssMeasurement:
    if single_time_v_kb is not None and single_time_v_kb > 0:
        single_proc_kb: int | None = single_time_v_kb
        single_method = "time_v_single_proc_maxrss"
    elif peak_proc_hwm_kb > 0:
        single_proc_kb = peak_proc_hwm_kb
        single_method = "proc_max_vmhwm"
    else:
        single_proc_kb = None
        single_method = "unavailable"

    if proc_samples > 0 and peak_tree_rss_kb > 0:
        if single_proc_kb is not None and single_proc_kb > peak_tree_rss_kb:
            whole_tree_kb = single_proc_kb
            whole_tree_method = f"proc_tree_sum_vmrss_floored_by_{single_method}"
        else:
            whole_tree_kb = peak_tree_rss_kb
            whole_tree_method = "proc_tree_sum_vmrss"
    elif single_proc_kb is not None:
        whole_tree_kb = single_proc_kb
        whole_tree_method = f"{single_method}_fallback"
    else:
        whole_tree_kb = 0
        whole_tree_method = "unavailable"

    return RssMeasurement(
        whole_tree_peak_rss_kb=whole_tree_kb,
        whole_tree_method=whole_tree_method,
        single_proc_peak_rss_kb=single_proc_kb,
        single_proc_method=single_method,
        proc_samples=proc_samples,
        max_live_procs=max_live_procs,
    )


def run_command_with_rss(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    cpu_list: str | None = None,
    poll_interval_s: float = 0.02,
    use_time_v: bool = True,
    timeout_s: float | None = 600.0,
) -> tuple[int, str, str, float, RssMeasurement]:
    time_bin = "/usr/bin/time" if (use_time_v and os.path.exists("/usr/bin/time")) else None
    taskset_bin = shutil.which("taskset") if cpu_list else None
    if cpu_list and not taskset_bin:
        raise RuntimeError(f"--cpu-list {cpu_list!r} requested, but `taskset` was not found in PATH")

    time_log: Path | None = None
    full_cmd = list(cmd)
    if time_bin:
        fd, tmp_name = tempfile.mkstemp(prefix="tersus-time-", suffix=".log")
        os.close(fd)
        time_log = Path(tmp_name)
        full_cmd = [time_bin, "-v", "-o", str(time_log), *full_cmd]
    if taskset_bin and cpu_list:
        full_cmd = [taskset_bin, "-c", cpu_list, *full_cmd]

    exclude_root = time_bin is not None
    peak_tree_rss_kb = 0
    peak_proc_hwm_kb = 0
    proc_samples = 0
    max_live_procs = 0
    stop_evt = threading.Event()
    proc: subprocess.Popen[str] | None = None

    try:
        t0 = time.perf_counter()
        proc = subprocess.Popen(
            full_cmd,
            cwd=str(cwd),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )

        def sampler() -> None:
            nonlocal peak_tree_rss_kb, peak_proc_hwm_kb, proc_samples, max_live_procs
            assert proc is not None
            while not stop_evt.is_set():
                rss_kb, hwm_kb, live_cnt = read_proc_tree_snapshot(
                    proc.pid,
                    root_pgid=proc.pid,
                    exclude_root=exclude_root,
                )
                if live_cnt > 0:
                    proc_samples += 1
                    if rss_kb > peak_tree_rss_kb:
                        peak_tree_rss_kb = rss_kb
                    if hwm_kb > peak_proc_hwm_kb:
                        peak_proc_hwm_kb = hwm_kb
                    if live_cnt > max_live_procs:
                        max_live_procs = live_cnt
                stop_evt.wait(poll_interval_s)

        poller = threading.Thread(target=sampler, daemon=True)
        poller.start()
        timed_out = False
        stdout = ""
        stderr = ""
        try:
            stdout, stderr = proc.communicate(timeout=timeout_s)
            wall_s = time.perf_counter() - t0
            rc = proc.returncode
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            _terminate_process_group(proc)
            wall_s = time.perf_counter() - t0
            try:
                rem_out, rem_err = proc.communicate(timeout=2.0)
            except (subprocess.TimeoutExpired, OSError):
                rem_out, rem_err = "", ""
            raw_out = exc.stdout if isinstance(exc.stdout, str) else (exc.stdout.decode("utf-8", errors="replace") if exc.stdout else "")
            raw_err = exc.stderr if isinstance(exc.stderr, str) else (exc.stderr.decode("utf-8", errors="replace") if exc.stderr else "")
            stdout = raw_out + rem_out
            stderr = raw_err + rem_err + f"\ncommand timed out after {timeout_s}s\n"
            rc = 124
        except BaseException:
            _terminate_process_group(proc)
            raise
        finally:
            stop_evt.set()
            poller.join(timeout=2.0)

        single_time_v_kb: int | None = None
        if not timed_out and time_log and time_log.is_file():
            single_time_v_kb = parse_time_v_max_rss_kb(time_log.read_text(encoding="utf-8", errors="replace"))
    finally:
        if time_log and time_log.exists():
            try:
                time_log.unlink()
            except OSError:
                pass

    rss = build_rss_measurement(
        peak_tree_rss_kb=peak_tree_rss_kb,
        peak_proc_hwm_kb=peak_proc_hwm_kb,
        single_time_v_kb=single_time_v_kb,
        proc_samples=proc_samples,
        max_live_procs=max_live_procs,
    )
    return rc, stdout, stderr, wall_s, rss


def execute_binary(out_bin: Path, *, cpu_list: str | None = None, timeout_s: float = 60.0) -> RunOutcome:
    run_cmd = [str(out_bin)]
    if cpu_list:
        taskset_bin = shutil.which("taskset")
        if taskset_bin:
            run_cmd = [taskset_bin, "-c", cpu_list, *run_cmd]
    proc = subprocess.Popen(
        run_cmd,
        cwd=str(out_bin.parent),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
        return RunOutcome(returncode=proc.returncode, stdout=stdout, stderr=stderr)
    except subprocess.TimeoutExpired as exc:
        _terminate_process_group(proc)
        try:
            rem_out, rem_err = proc.communicate(timeout=2.0)
        except (subprocess.TimeoutExpired, OSError):
            rem_out, rem_err = "", ""
        raw_out = exc.stdout if isinstance(exc.stdout, str) else (exc.stdout.decode("utf-8", errors="replace") if exc.stdout else "")
        raw_err = exc.stderr if isinstance(exc.stderr, str) else (exc.stderr.decode("utf-8", errors="replace") if exc.stderr else "")
        return RunOutcome(
            returncode=124,
            stdout=raw_out + rem_out,
            stderr=raw_err + rem_err + f"\nbinary execution timed out after {timeout_s}s\n",
        )
    except BaseException:
        _terminate_process_group(proc)
        raise


def _emit_step_helper(fn_name: str, salt: int) -> str:
    w_a = 1 + (salt % 4)
    w_b = 2 + ((salt * 3) % 5)
    w_c = 1 + ((salt * 5) % 4)
    thresh = 50 + (salt % 120)
    # Every branch adds between 1 and 10 per iteration, keeping loop invariants 2-variable linear.
    return (
        f"fn {fn_name}(x: Int, k: Int) -> Int\n"
        f"    [{{ affirm x >= 0; affirm x <= 2000; affirm k >= 1; affirm k <= 16; }}]\n"
        f"    [{{ affirm return >= 1; affirm return <= 160; }}] ~ {{\n"
        f"    rem = k;\n"
        f"    done = 0;\n"
        f"    acc = 0;\n"
        f"    while rem > 0 [{{\n"
        f"        affirm rem >= 0;\n"
        f"        affirm rem <= k;\n"
        f"        affirm done >= 0;\n"
        f"        affirm done + rem = k;\n"
        f"        affirm acc >= done;\n"
        f"        affirm acc <= done * 10;\n"
        f"    }}] shrinks rem {{\n"
        f"        delta = if x + rem > {thresh} {{ {w_a} }}\n"
        f"            else if rem > 4 {{ {w_b} }}\n"
        f"            else {{ {w_c} }};\n"
        f"        acc = acc + delta;\n"
        f"        rem = rem - 1;\n"
        f"        done = done + 1;\n"
        f"    }};\n"
        f"    return acc;\n"
        f"}};\n"
    )


def generate_dag_sources(
    width: int,
    *,
    leaf0_body_variant: int = 0,
    leaf0_effect_edit: bool = False,
    helpers_per_pkg: int = 4,
    include_purity_check: bool = True,
) -> dict[str, str]:
    """Generate a deterministic multi-package DAG: leaf0..leaf{W-1} -> mid0, mid1 -> app."""
    if width < 1:
        raise ValueError(f"width must be >= 1, got {width}")
    if helpers_per_pkg < 1:
        raise ValueError(f"helpers_per_pkg must be >= 1, got {helpers_per_pkg}")
    if leaf0_body_variant < 0 or leaf0_body_variant > OFFSET_MAX - 10:
        raise ValueError(f"leaf0_body_variant must be in [0, {OFFSET_MAX - 10}], got {leaf0_body_variant}")

    c_max = OFFSET_MAX + 160 * helpers_per_pkg
    step_max = 500 + c_max
    accum_max = 16 * step_max
    files: dict[str, str] = {}

    for i in range(width):
        pkg = f"leaf{i}"
        files[f"{pkg}/package.tersus"] = ""
        parts: list[str] = []

        is_edit_target = i == 0
        if is_edit_target and leaf0_effect_edit:
            # Preserves signature, contract, and ABI; private helper now reads argCount() (inferred readsWorld=true).
            offset_fn = (
                f"fn leafOffset{i}() -> Int [{{ }}] [{{ affirm return >= 1; affirm return <= {OFFSET_MAX}; }}] ~ {{\n"
                "    ac = argCount();\n"
                "    if ac >= 0 { return 19; };\n"
                "    return 19;\n"
                "};\n"
            )
        else:
            offset_val = 1 + (i % 7) + (leaf0_body_variant if is_edit_target else 0)
            offset_fn = (
                f"fn leafOffset{i}() -> Int [{{ }}] [{{ affirm return >= 1; affirm return <= {OFFSET_MAX}; }}] ~ {{\n"
                f"    return {offset_val};\n"
                "};\n"
            )
        parts.append(offset_fn)

        for h in range(helpers_per_pkg):
            parts.append(_emit_step_helper(f"leafStep{i}h{h}", salt=i * 13 + h + 1))

        step_lines = [
            f"    s{h} = leafStep{i}h{h}(x, 6);\n    extra = extra + s{h};"
            for h in range(helpers_per_pkg)
        ]
        compute_fn = (
            f"fn compute{i}(x: Int) -> Int\n"
            f"    [{{ affirm x >= 0; affirm x <= 1000; }}]\n"
            f"    [{{ affirm return >= x + 1; affirm return <= x + {c_max}; }}] ~ {{\n"
            f"    extra = leafOffset{i}();\n"
            + "\n".join(step_lines)
            + "\n    return x + extra;\n};\n"
        )
        parts.append(compute_fn)

        accum_fn = (
            f"fn accumulate{i}(x: Int, steps: Int) -> Int\n"
            f"    [{{ affirm x >= 0; affirm x <= 500; affirm steps >= 1; affirm steps <= 16; }}]\n"
            f"    [{{ affirm return >= x + 1; affirm return <= x + {accum_max}; }}] ~ {{\n"
            f"    rem = steps;\n"
            f"    done = 0;\n"
            f"    acc = 0;\n"
            f"    while rem > 0 [{{\n"
            f"        affirm rem >= 0;\n"
            f"        affirm rem <= steps;\n"
            f"        affirm done >= 0;\n"
            f"        affirm done + rem = steps;\n"
            f"        affirm acc >= done;\n"
            f"        affirm acc <= done * {step_max};\n"
            f"    }}] shrinks rem {{\n"
            f"        v = compute{i}(x);\n"
            f"        acc = acc + v;\n"
            f"        rem = rem - 1;\n"
            f"        done = done + 1;\n"
            f"    }};\n"
            f"    return x + acc;\n"
            f"}};\n"
        )
        parts.append(accum_fn)
        files[f"{pkg}/m{i}.tersus"] = "\n".join(parts)

    mid_assignments = {
        0: [i for i in range(width) if i % 2 == 0],
        1: [i for i in range(width) if i % 2 == 1] if width >= 2 else [0],
    }

    for k in (0, 1):
        pkg = f"mid{k}"
        leaves = mid_assignments[k]
        m = len(leaves)
        files[f"{pkg}/package.tersus"] = ""
        parts = [f"import leaf{i}::m{i} {{ compute{i}, accumulate{i} }};" for i in leaves]
        parts.append("")
        for h in range(helpers_per_pkg):
            parts.append(_emit_step_helper(f"midStep{k}h{h}", salt=100 + k * 29 + h + 1))

        agg_upper = m * step_max + 160 * helpers_per_pkg
        agg_lines = [f"    c{i} = compute{i}(x);\n    acc = acc + c{i};" for i in leaves]
        agg_step_lines = [
            f"    ms{h} = midStep{k}h{h}(x, 5);\n    acc = acc + ms{h};"
            for h in range(helpers_per_pkg)
        ]
        agg_fn = (
            f"fn agg{k}(x: Int) -> Int\n"
            f"    [{{ affirm x >= 0; affirm x <= 500; }}]\n"
            f"    [{{ affirm return >= x + 1; affirm return <= {agg_upper}; }}] ~ {{\n"
            f"    acc = 0;\n"
            + "\n".join(agg_lines)
            + "\n"
            + "\n".join(agg_step_lines)
            + "\n    return acc;\n};\n"
        )
        parts.append(agg_fn)

        per_leaf_round_max = 200 + accum_max
        round_max = m * per_leaf_round_max
        score_upper = 8 * round_max
        round_lines = [f"        a{i} = accumulate{i}(x, 4);\n        acc = acc + a{i};" for i in leaves]
        score_fn = (
            f"fn score{k}(x: Int, rounds: Int) -> Int\n"
            f"    [{{ affirm x >= 0; affirm x <= 200; affirm rounds >= 1; affirm rounds <= 8; }}]\n"
            f"    [{{ affirm return >= x + 1; affirm return <= x + {score_upper}; }}] ~ {{\n"
            f"    rem = rounds;\n"
            f"    done = 0;\n"
            f"    acc = 0;\n"
            f"    while rem > 0 [{{\n"
            f"        affirm rem >= 0;\n"
            f"        affirm rem <= rounds;\n"
            f"        affirm done >= 0;\n"
            f"        affirm done + rem = rounds;\n"
            f"        affirm acc >= done;\n"
            f"        affirm acc <= done * {round_max};\n"
            f"    }}] shrinks rem {{\n"
            + "\n".join(round_lines)
            + "\n        rem = rem - 1;\n"
            f"        done = done + 1;\n"
            f"    }};\n"
            f"    return x + acc;\n"
            f"}};\n"
        )
        parts.append(score_fn)
        files[f"{pkg}/a{k}.tersus"] = "\n".join(parts)

    app_parts = [
        "import mid0::a0 { agg0, score0 };",
        "import mid1::a1 { agg1, score1 };",
        "import leaf0::m0 { compute0 };",
        "",
    ]
    for h in range(helpers_per_pkg):
        app_parts.append(_emit_step_helper(f"appStep{h}", salt=300 + h * 17 + 1))

    app_step_lines = [f"    l{h} = appStep{h}(24, 6);\n    localAcc = localAcc + l{h};" for h in range(helpers_per_pkg)]
    purity_line = "    affirm a1 = a2;\n" if include_purity_check else ""
    app_parts.append(
        "fn main() -> Int [{ }] [{ }] ~ {\n"
        "    a1 = agg0(12);\n"
        "    a2 = agg0(12);\n"
        + purity_line
        + "    affirm a1 >= 13;\n"
        "    b1 = agg1(15);\n"
        "    affirm b1 >= 16;\n"
        "    s0 = score0(10, 4);\n"
        "    affirm s0 >= 11;\n"
        "    s1 = score1(11, 4);\n"
        "    affirm s1 >= 12;\n"
        "    c0 = compute0(20);\n"
        "    affirm c0 >= 21;\n"
        "    localAcc = 0;\n"
        + "\n".join(app_step_lines)
        + "\n    return a1 + b1 + s0 + s1 + c0 + localAcc;\n"
        "};\n"
        "return main();\n"
    )
    files["app.tersus"] = "\n".join(app_parts)
    return files


def sync_dag_workspace(work_dir: Path, files: dict[str, str]) -> tuple[Path, list[tuple[str, Path]]]:
    """Write only missing or modified source files to preserve untouched package mtimes."""
    for rel_path, content in sorted(files.items()):
        dest = work_dir / rel_path
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.is_file() or dest.read_text(encoding="utf-8") != content:
            dest.write_text(content, encoding="utf-8")

    pkg_names = sorted({p.split("/", 1)[0] for p in files if "/" in p})
    pkg_roots = [(name, work_dir / name) for name in pkg_names]
    return work_dir / "app.tersus", pkg_roots


def _check_runtime_parity(label: str, base: RunOutcome | None, native: RunOutcome | None) -> GateCheck:
    if base is None or native is None:
        return GateCheck(label, False, f"missing runtime outcome (base={base is not None}, native={native is not None})")
    ok = (
        base.returncode == 0
        and native.returncode == 0
        and base.returncode == native.returncode
        and base.stdout == native.stdout
        and base.stderr == native.stderr
    )
    detail = (
        f"rc={native.returncode} stdout={native.stdout.strip()!r}"
        if ok
        else (
            f"parity mismatch: base=(rc={base.returncode}, out={base.stdout!r}, err={base.stderr!r}) "
            f"vs native=(rc={native.returncode}, out={native.stdout!r}, err={native.stderr!r})"
        )
    )
    return GateCheck(label, ok, detail)


def is_purity_validation_failure(stderr: str) -> bool:
    if "Validation failed:" not in stderr:
        return False
    if not MAIN_VALIDATION_RE.search(stderr):
        return False
    return not any(marker in stderr for marker in EXECUTOR_ERROR_MARKERS)


def evaluate_gate(
    *,
    width: int,
    jobs: int,
    cold_baseline: BuildMeasurement,
    cold_native: BuildMeasurement,
    edit_baseline: BuildMeasurement,
    edit_native: BuildMeasurement,
    warm_baseline: BuildMeasurement,
    warm_native: BuildMeasurement,
    effect_native: BuildMeasurement,
    effect_baseline: BuildMeasurement | None = None,
    effect_positive_native: BuildMeasurement | None = None,
    effect_positive_baseline: BuildMeasurement | None = None,
) -> list[GateCheck]:
    expected_groups = width + 2
    checks: list[GateCheck] = []

    # 1. Default build (without --experimental-native-groups): zero native_groups trace + clean builds.
    base_builds_ok = (
        cold_baseline.returncode == 0
        and edit_baseline.returncode == 0
        and warm_baseline.returncode == 0
    )
    fx_base_zero_trace = effect_baseline is None or effect_baseline.trace_count == 0
    pos_base_zero_trace = effect_positive_baseline is None or effect_positive_baseline.trace_count == 0
    base_zero_trace = (
        cold_baseline.trace_count == 0
        and edit_baseline.trace_count == 0
        and warm_baseline.trace_count == 0
        and fx_base_zero_trace
        and pos_base_zero_trace
    )
    checks.append(
        GateCheck(
            "default_build_no_trace",
            base_builds_ok and base_zero_trace,
            (
                "baseline builds emitted 0 native_groups trace lines and cold/edit/warm exited 0"
                if (base_builds_ok and base_zero_trace)
                else (
                    f"baseline rc=({cold_baseline.returncode},{edit_baseline.returncode},{warm_baseline.returncode}) "
                    f"trace_counts=({cold_baseline.trace_count},{edit_baseline.trace_count},{warm_baseline.trace_count},"
                    f"{effect_baseline.trace_count if effect_baseline else 0},"
                    f"{effect_positive_baseline.trace_count if effect_positive_baseline else 0})"
                )
            ),
        )
    )

    # 2. Cold wide build telemetry + runtime parity.
    c_tr = cold_native.trace
    need_parallel = jobs >= 2 and width >= 2
    min_inflight = 2 if need_parallel else 1
    if cold_native.returncode != 0 or cold_native.trace_count != 1 or c_tr is None:
        checks.append(
            GateCheck(
                "cold_telemetry",
                False,
                f"rc={cold_native.returncode}, trace_count={cold_native.trace_count}, trace={c_tr}, trace_error={cold_native.trace_error}",
            )
        )
    else:
        cold_ok = (
            c_tr.fallback == 0
            and c_tr.groups == expected_groups
            and c_tr.built == c_tr.groups
            and c_tr.cached == 0
            and c_tr.consumer_proof_reused == 0
            and c_tr.consumer_obj_reused == 0
            and c_tr.max_inflight >= min_inflight
            and (not need_parallel or c_tr.parallel_levels >= 1)
        )
        checks.append(
            GateCheck(
                "cold_telemetry",
                cold_ok,
                (
                    f"groups={c_tr.groups} (exp {expected_groups}), built={c_tr.built}, cached={c_tr.cached}, "
                    f"consumer_proof_reused={c_tr.consumer_proof_reused} (exp 0), "
                    f"consumer_obj_reused={c_tr.consumer_obj_reused} (exp 0), "
                    f"parallel_levels={c_tr.parallel_levels} (min {1 if need_parallel else 0}), "
                    f"max_inflight={c_tr.max_inflight} (min {min_inflight}), fallback={c_tr.fallback}"
                ),
            )
        )
    checks.append(_check_runtime_parity("cold_runtime_parity", cold_baseline.binary_outcome, cold_native.binary_outcome))

    # 3. Body-only edit rebuild telemetry + runtime parity + new output verification.
    e_tr = edit_native.trace
    if edit_native.returncode != 0 or edit_native.trace_count != 1 or e_tr is None:
        checks.append(
            GateCheck(
                "body_edit_telemetry",
                False,
                f"rc={edit_native.returncode}, trace_count={edit_native.trace_count}, trace={e_tr}, trace_error={edit_native.trace_error}",
            )
        )
    else:
        edit_ok = (
            e_tr.fallback == 0
            and e_tr.groups == expected_groups
            and e_tr.built == 1
            and e_tr.cached == e_tr.groups - 1
            and e_tr.consumer_proof_reused == 1
            and e_tr.consumer_obj_reused == 1
        )
        checks.append(
            GateCheck(
                "body_edit_telemetry",
                edit_ok,
                (
                    f"groups={e_tr.groups}, built={e_tr.built} (exp 1), cached={e_tr.cached} (exp {expected_groups - 1}), "
                    f"consumer_proof_reused={e_tr.consumer_proof_reused}, "
                    f"consumer_obj_reused={e_tr.consumer_obj_reused}, fallback={e_tr.fallback}"
                ),
            )
        )
    checks.append(_check_runtime_parity("body_edit_runtime_parity", edit_baseline.binary_outcome, edit_native.binary_outcome))

    cold_out = cold_native.binary_outcome.stdout if cold_native.binary_outcome else None
    edit_out = edit_native.binary_outcome.stdout if edit_native.binary_outcome else None
    changed_ok = cold_out is not None and edit_out is not None and edit_out != cold_out
    checks.append(
        GateCheck(
            "body_edit_output_updated",
            changed_ok,
            f"cold={cold_out.strip() if cold_out else None!r} -> edited={edit_out.strip() if edit_out else None!r}",
        )
    )

    # 4. Warm no-op rebuild telemetry + runtime parity.
    w_tr = warm_native.trace
    if warm_native.returncode != 0 or warm_native.trace_count != 1 or w_tr is None:
        checks.append(
            GateCheck(
                "warm_telemetry",
                False,
                f"rc={warm_native.returncode}, trace_count={warm_native.trace_count}, trace={w_tr}, trace_error={warm_native.trace_error}",
            )
        )
    else:
        warm_ok = (
            w_tr.fallback == 0
            and w_tr.groups == expected_groups
            and w_tr.built == 0
            and w_tr.cached == w_tr.groups
            and w_tr.consumer_proof_reused == 1
            and w_tr.consumer_obj_reused == 1
        )
        checks.append(
            GateCheck(
                "warm_telemetry",
                warm_ok,
                (
                    f"groups={w_tr.groups}, built={w_tr.built} (exp 0), cached={w_tr.cached} (exp {expected_groups}), "
                    f"consumer_proof_reused={w_tr.consumer_proof_reused}, "
                    f"consumer_obj_reused={w_tr.consumer_obj_reused}, fallback={w_tr.fallback}"
                ),
            )
        )
    checks.append(_check_runtime_parity("warm_runtime_parity", warm_baseline.binary_outcome, warm_native.binary_outcome))
    warm_out = warm_native.binary_outcome.stdout if warm_native.binary_outcome else None
    if warm_out is not None and edit_out is not None and warm_out != edit_out:
        checks[-1] = GateCheck(
            "warm_runtime_parity",
            False,
            f"warm output {warm_out.strip()!r} diverged from edited output {edit_out.strip()!r}",
        )

    # 5. Transitive inferred-effect edit: MUST invalidate downstream & fail purity validation in main.
    fx_tr = effect_native.trace
    expected_fx_built = 3 if width == 1 else 2
    expected_fx_cached = expected_groups - expected_fx_built
    fx_native_purity = effect_native.returncode == 1 and is_purity_validation_failure(effect_native.stderr)
    fx_base_purity = effect_baseline is None or (
        effect_baseline.returncode == 1 and is_purity_validation_failure(effect_baseline.stderr)
    )
    if effect_native.trace_count != 1 or fx_tr is None:
        checks.append(
            GateCheck(
                "inferred_effect_invalidation",
                False,
                (
                    f"rc={effect_native.returncode} (exp 1), trace_count={effect_native.trace_count}, "
                    f"trace={fx_tr}, trace_error={effect_native.trace_error}"
                ),
            )
        )
    else:
        fx_ok = (
            fx_native_purity
            and fx_base_purity
            and fx_tr.fallback == 0
            and fx_tr.groups == expected_groups
            and fx_tr.built == expected_fx_built
            and fx_tr.cached == expected_fx_cached
            and fx_tr.consumer_proof_reused == 0
            and fx_tr.consumer_obj_reused == 0
        )
        checks.append(
            GateCheck(
                "inferred_effect_invalidation",
                fx_ok,
                (
                    f"native_rc={effect_native.returncode} (purity={fx_native_purity}), "
                    f"baseline_rc={effect_baseline.returncode if effect_baseline else 'skipped'} (purity={fx_base_purity}), "
                    f"groups={fx_tr.groups}, built={fx_tr.built} (exp {expected_fx_built}), "
                    f"cached={fx_tr.cached} (exp {expected_fx_cached}), "
                    f"consumer_proof_reused={fx_tr.consumer_proof_reused} (exp 0), "
                    f"consumer_obj_reused={fx_tr.consumer_obj_reused} (exp 0), fallback={fx_tr.fallback}"
                ),
            )
        )

    # 6. Optional positive control: same effect edit without `affirm a1 = a2;` succeeds with parity & cached providers.
    if effect_positive_native is not None:
        p_tr = effect_positive_native.trace
        parity = _check_runtime_parity(
            "inferred_effect_positive_control",
            effect_positive_baseline.binary_outcome if effect_positive_baseline is not None else effect_positive_native.binary_outcome,
            effect_positive_native.binary_outcome,
        )
        base_ok = effect_positive_baseline is None or effect_positive_baseline.returncode == 0
        if effect_positive_native.returncode != 0 or effect_positive_native.trace_count != 1 or p_tr is None:
            checks.append(
                GateCheck(
                    "inferred_effect_positive_control",
                    False,
                    (
                        f"rc={effect_positive_native.returncode}, trace_count={effect_positive_native.trace_count}, "
                        f"trace={p_tr}, trace_error={effect_positive_native.trace_error}"
                    ),
                )
            )
        else:
            pos_ok = (
                base_ok
                and parity.passed
                and p_tr.fallback == 0
                and p_tr.groups == expected_groups
                and p_tr.built == 0
                and p_tr.cached == expected_groups
            )
            checks.append(
                GateCheck(
                    "inferred_effect_positive_control",
                    pos_ok,
                    (
                        f"rc={effect_positive_native.returncode}, built={p_tr.built} (exp 0), "
                        f"cached={p_tr.cached} (exp {expected_groups}), fallback={p_tr.fallback}, {parity.detail}"
                    ),
                )
            )

    return checks


def seed_warm_base_cache(src_cache: Path, dst_cache: Path) -> None:
    """Symlink only toolchain base artifacts (validator, std-cache, runtime/entry .o); never verdicts or native groups."""
    dst_cache.mkdir(parents=True, exist_ok=True)
    if not src_cache.is_dir():
        return
    for item in src_cache.iterdir():
        if not any(fnmatch.fnmatch(item.name, pat) for pat in WARM_CACHE_PATTERNS):
            continue
        target = dst_cache / item.name
        if not target.exists():
            target.symlink_to(item)


def build_env(
    *,
    jobs: int,
    cache_dir: Path,
    seed: Path | None,
    runtime_seed: Path | None,
    trace_enabled: bool = True,
    base_env: dict[str, str] | None = None,
) -> dict[str, str]:
    env = dict(os.environ if base_env is None else base_env)
    for var in SCRUB_ENV_VARS:
        env.pop(var, None)
    env["TERSUS_VAL_WORKERS"] = str(jobs)
    env["TERSUS_FINISH_WORKERS"] = str(jobs)
    env["TERSUS_THINLTO_JOBS"] = str(jobs)
    env["TERSUS_JOBS"] = str(jobs)
    env["TERSUS_CACHE_DIR"] = str(cache_dir)
    if seed is not None:
        env["TERSUS_SEED_FILE"] = str(seed)
    if runtime_seed is not None:
        env["TERSUS_RUNTIME_SEED_FILE"] = str(runtime_seed)
    if trace_enabled:
        env["TERSUS_NATIVE_GROUPS_TRACE"] = "1"
    else:
        env.pop("TERSUS_NATIVE_GROUPS_TRACE", None)
    return env


def run_tersus_build(
    *,
    tersus_bin: Path,
    repo_root: Path,
    cache_dir: Path,
    app_path: Path,
    pkg_roots: list[tuple[str, Path]],
    out_bin: Path,
    jobs: int,
    native_groups: bool,
    cpu_list: str | None,
    seed: Path | None,
    runtime_seed: Path | None,
    execute_output: bool = True,
    build_timeout_s: float = 600.0,
) -> BuildMeasurement:
    cmd = [
        str(tersus_bin),
        "--repo-root",
        str(repo_root),
        "--cache-dir",
        str(cache_dir),
    ]
    for name, path in pkg_roots:
        cmd.extend(["--package-root", f"{name}={path}"])
    if native_groups:
        cmd.extend(["--experimental-native-groups", "--jobs", str(jobs)])
    cmd.extend(["build", str(app_path), "-o", str(out_bin)])

    env = build_env(
        jobs=jobs,
        cache_dir=cache_dir,
        seed=seed,
        runtime_seed=runtime_seed,
        trace_enabled=True,
    )
    rc, stdout, stderr, wall_s, rss = run_command_with_rss(
        cmd,
        cwd=repo_root,
        env=env,
        cpu_list=cpu_list,
        timeout_s=build_timeout_s,
    )

    trace: NativeGroupsTrace | None = None
    trace_error: str | None = None
    try:
        trace, trace_count = parse_trace_from_stderr(stderr)
    except ValueError as exc:
        trace = None
        trace_count = len(extract_trace_lines(stderr))
        trace_error = str(exc)

    binary_outcome: RunOutcome | None = None
    if execute_output and rc == 0 and out_bin.is_file():
        binary_outcome = execute_binary(out_bin, cpu_list=cpu_list)

    return BuildMeasurement(
        wall_s=wall_s,
        rss=rss,
        returncode=rc,
        stdout=stdout,
        stderr=stderr,
        trace=trace,
        trace_count=trace_count,
        binary_outcome=binary_outcome,
        trace_error=trace_error,
    )


def summarize_measurements(runs: list[BuildMeasurement]) -> dict:
    walls = [r.wall_s for r in runs]
    tree_rss = [r.rss.whole_tree_peak_rss_kb for r in runs]
    single_rss = [r.rss.single_proc_peak_rss_kb for r in runs if r.rss.single_proc_peak_rss_kb is not None]
    last_trace = runs[-1].trace if runs else None
    return {
        "runs": len(runs),
        "wall_s": {
            "median": round(statistics.median(walls), 4),
            "mean": round(statistics.mean(walls), 4),
            "min": round(min(walls), 4),
            "max": round(max(walls), 4),
            "samples": [round(w, 4) for w in walls],
        },
        "whole_tree_peak_rss_kb": {
            "median": int(statistics.median(tree_rss)),
            "max": max(tree_rss),
            "samples": tree_rss,
            "methods": sorted({r.rss.whole_tree_method for r in runs}),
            "max_live_procs": max((r.rss.max_live_procs for r in runs), default=0),
        },
        "single_proc_peak_rss_kb": {
            "median": int(statistics.median(single_rss)) if single_rss else None,
            "max": max(single_rss) if single_rss else None,
            "samples": single_rss,
            "methods": sorted({r.rss.single_proc_method for r in runs}),
        },
        "last_trace": asdict(last_trace) if last_trace else None,
        "trace_counts": [r.trace_count for r in runs],
        "returncodes": [r.returncode for r in runs],
        "last_binary_stdout": (
            runs[-1].binary_outcome.stdout.strip()
            if (runs and runs[-1].binary_outcome is not None)
            else None
        ),
    }


def _fmt_mib(kb: int | None) -> str:
    if kb is None or kb <= 0:
        return "n/a"
    return f"{kb / 1024.0:.1f} MiB"


def format_summary_table(report: dict) -> str:
    cfg = report["config"]
    wb = cfg["worker_budget"]
    lines = [
        "=== Tersus Native Groups Benchmark & Release Gate ===",
        (
            f"DAG: width={cfg['width']} (groups={cfg['expected_groups']}: "
            f"leaf0..leaf{cfg['width'] - 1} -> mid0,mid1 -> app) | "
            f"runs={cfg['runs']} | jobs={cfg['jobs']} | "
            f"workers(val/finish/thinlto)={wb['TERSUS_VAL_WORKERS']}/"
            f"{wb['TERSUS_FINISH_WORKERS']}/{wb['TERSUS_THINLTO_JOBS']} | "
            f"pinned_cpus={cfg['effective_cpu_affinity']} (avail={cfg['available_cpu_affinity']})"
        ),
        "",
        (
            f"{'Scenario':22s} {'Base Wall':>10s} {'NG Wall':>10s} {'Speedup':>9s} "
            f"{'Base TreeRSS':>13s} {'NG TreeRSS':>13s} {'NG 1ProcRSS':>12s}  Telemetry"
        ),
        "-" * 124,
    ]

    for key, label in (
        ("cold_wide", "1. Cold wide build"),
        ("body_only_edit", "2. Body-only edit"),
        ("warm_noop", "3. Warm no-op"),
    ):
        sc = report["scenarios"][key]
        bw = sc["baseline"]["wall_s"]["median"]
        nw = sc["native_groups"]["wall_s"]["median"]
        speedup = f"{bw / nw:.2f}x" if nw > 0 else "n/a"
        b_trss = _fmt_mib(sc["baseline"]["whole_tree_peak_rss_kb"]["median"])
        n_trss = _fmt_mib(sc["native_groups"]["whole_tree_peak_rss_kb"]["median"])
        n_1rss = _fmt_mib(sc["native_groups"]["single_proc_peak_rss_kb"]["median"])
        tr = sc["native_groups"]["last_trace"]
        if tr:
            tele = (
                f"g={tr['groups']} b={tr['built']} c={tr['cached']} "
                f"proof={tr['consumer_proof_reused']} obj={tr['consumer_obj_reused']} "
                f"inflight={tr['max_inflight']} fb={tr['fallback']}"
            )
        else:
            tele = "no trace"
        lines.append(
            f"{label:22s} {bw:9.3f}s {nw:9.3f}s {speedup:>9s} "
            f"{b_trss:>13s} {n_trss:>13s} {n_1rss:>12s}  {tele}"
        )

    lines.append("")
    lines.append(
        "RSS legend: TreeRSS = simultaneous parent+descendant process-tree peak VmRSS (20ms /proc polling); "
        "1ProcRSS = single-process max RSS (/usr/bin/time -v)."
    )

    gate = report.get("gate")
    if gate is not None:
        lines.append("")
        lines.append(f"Gate verdict: {'PASS' if gate['passed'] else 'FAIL'} ({gate['passed_count']}/{gate['total_count']} checks)")
        for chk in gate["checks"]:
            mark = "PASS" if chk["passed"] else "FAIL"
            lines.append(f"  [{mark}] {chk['name']}: {chk['detail']}")

    return "\n".join(lines)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Matched-hardware benchmark harness and release gate for --experimental-native-groups.",
        allow_abbrev=False,
    )
    parser.add_argument("--width", type=int, default=4, help="Number of independent leaf packages (default: 4).")
    parser.add_argument("--runs", type=int, default=2, help="Measured trials per scenario (default: 2).")
    parser.add_argument("--jobs", type=int, default=4, help=f"Matched worker budget 1..{MAX_JOBS} (default: 4).")
    parser.add_argument("--cpu-list", default=None, help="Optional CPU affinity list passed to taskset -c (default: auto-pin min(jobs, available)).")
    parser.add_argument("--build-timeout", type=float, default=600.0, help="Per-build timeout in seconds (default: 600).")
    parser.add_argument("--json-out", default=None, help="Optional path to write JSON benchmark and gate results.")
    parser.add_argument("--gate", action="store_true", help="Run soundness, parity, and telemetry release-gate checks.")
    parser.add_argument("--tersus-bin", default=None, help="Path to tersus binary (default: TERSUS_BIN or tersus/tersus).")
    parser.add_argument("--seed", default=None, help="Path to tersus.ll seed (default: TERSUS_SEED_FILE if set).")
    parser.add_argument("--runtime-seed", default=None, help="Path to runtime.ll seed (default: TERSUS_RUNTIME_SEED_FILE if set).")
    parser.add_argument("--repo-root", default=str(TERSUS_DIR), help="Path to tersus/ repository root.")
    parser.add_argument("--cache-dir", default=None, help="Optional pre-warmed cache dir to seed toolchain base artifacts from.")
    return parser


def parse_and_validate_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    if args.width < 1:
        parser.error("--width must be >= 1")
    if args.runs < 1:
        parser.error("--runs must be >= 1")
    if args.jobs < 1 or args.jobs > MAX_JOBS:
        parser.error(f"--jobs must be between 1 and {MAX_JOBS}")
    if args.build_timeout <= 0:
        parser.error("--build-timeout must be > 0")
    if args.cpu_list is not None:
        try:
            args.cpu_list = validate_cpu_list(args.cpu_list)
        except ValueError as exc:
            parser.error(str(exc))
    return args


def resolve_inputs(args: argparse.Namespace) -> tuple[Path, Path, Path | None, Path | None]:
    repo_root = Path(args.repo_root).resolve()
    bin_raw = args.tersus_bin or os.environ.get("TERSUS_BIN") or str(repo_root / "tersus")
    tersus_bin = Path(bin_raw).resolve()
    if not tersus_bin.is_file():
        raise FileNotFoundError(f"tersus binary not found: {tersus_bin}")

    seed_raw = args.seed or os.environ.get("TERSUS_SEED_FILE")
    seed = Path(seed_raw).resolve() if seed_raw else None
    if seed is not None and not seed.is_file():
        raise FileNotFoundError(f"tersus seed not found: {seed}")

    rt_raw = args.runtime_seed or os.environ.get("TERSUS_RUNTIME_SEED_FILE")
    runtime_seed = Path(rt_raw).resolve() if rt_raw else None
    if runtime_seed is not None and not runtime_seed.is_file():
        raise FileNotFoundError(f"runtime seed not found: {runtime_seed}")

    return repo_root, tersus_bin, seed, runtime_seed


def warm_base_toolchain_cache(
    *,
    tersus_bin: Path,
    repo_root: Path,
    base_cache_dir: Path,
    source_cache_dir: Path | None,
    jobs: int,
    cpu_list: str | None,
    seed: Path | None,
    runtime_seed: Path | None,
    timeout_s: float = 600.0,
) -> None:
    base_cache_dir.mkdir(parents=True, exist_ok=True)
    if source_cache_dir is not None and source_cache_dir.is_dir():
        seed_warm_base_cache(source_cache_dir, base_cache_dir)

    hello = repo_root / "examples" / "hello.tersus"
    env = build_env(
        jobs=jobs,
        cache_dir=base_cache_dir,
        seed=seed,
        runtime_seed=runtime_seed,
        trace_enabled=False,
    )
    cmd = [
        str(tersus_bin),
        "--repo-root",
        str(repo_root),
        "--cache-dir",
        str(base_cache_dir),
        "check",
        str(hello),
    ]
    rc, _, stderr, _, _ = run_command_with_rss(
        cmd,
        cwd=repo_root,
        env=env,
        cpu_list=cpu_list,
        use_time_v=False,
        timeout_s=timeout_s,
    )
    if rc != 0:
        raise RuntimeError(f"toolchain warm-up failed (rc={rc}):\n{stderr[-2000:]}")


def run_benchmark(args: argparse.Namespace) -> int:
    repo_root, tersus_bin, seed, runtime_seed = resolve_inputs(args)

    src_cache = Path(args.cache_dir).resolve() if args.cache_dir else default_seed_cache_dir()

    try:
        available_cpus: set[int] | None = set(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        available_cpus = None
    available_affinity = format_cpu_affinity(available_cpus or set())
    effective_cpu_list, effective_affinity = select_effective_cpu_list(
        args.cpu_list,
        jobs=args.jobs,
        available_cpus=available_cpus,
        has_taskset=shutil.which("taskset") is not None,
    )

    cold_base_runs: list[BuildMeasurement] = []
    cold_ng_runs: list[BuildMeasurement] = []
    edit_base_runs: list[BuildMeasurement] = []
    edit_ng_runs: list[BuildMeasurement] = []
    warm_base_runs: list[BuildMeasurement] = []
    warm_ng_runs: list[BuildMeasurement] = []
    effect_ng_run: BuildMeasurement | None = None
    effect_base_run: BuildMeasurement | None = None
    effect_pos_ng_run: BuildMeasurement | None = None
    effect_pos_base_run: BuildMeasurement | None = None

    with tempfile.TemporaryDirectory(prefix="tersus-bench-ng-") as tmp_s:
        tmp = Path(tmp_s)
        warm_base = tmp / "warm-toolchain-cache"
        warm_base_toolchain_cache(
            tersus_bin=tersus_bin,
            repo_root=repo_root,
            base_cache_dir=warm_base,
            source_cache_dir=src_cache if src_cache.is_dir() else None,
            jobs=args.jobs,
            cpu_list=effective_cpu_list,
            seed=seed,
            runtime_seed=runtime_seed,
            timeout_s=args.build_timeout,
        )

        v0_sources = generate_dag_sources(args.width, leaf0_body_variant=0, leaf0_effect_edit=False)

        for run_idx in range(args.runs):
            run_dir = tmp / f"run-{run_idx}"
            base_src_dir = run_dir / "src-base"
            ng_src_dir = run_dir / "src-ng"
            base_cache = run_dir / "cache-base"
            ng_cache = run_dir / "cache-ng"
            out_dir = run_dir / "bin"
            out_dir.mkdir(parents=True, exist_ok=True)

            seed_warm_base_cache(warm_base, base_cache)
            seed_warm_base_cache(warm_base, ng_cache)

            app_base, roots_base = sync_dag_workspace(base_src_dir, v0_sources)
            app_ng, roots_ng = sync_dag_workspace(ng_src_dir, v0_sources)

            # Alternate execution order across runs to reduce load/thermal bias.
            order = ("base", "ng") if (run_idx % 2 == 0) else ("ng", "base")

            # Scenario 1: Cold wide build
            for mode in order:
                if mode == "base":
                    cold_base_runs.append(
                        run_tersus_build(
                            tersus_bin=tersus_bin,
                            repo_root=repo_root,
                            cache_dir=base_cache,
                            app_path=app_base,
                            pkg_roots=roots_base,
                            out_bin=out_dir / "app_cold_base",
                            jobs=args.jobs,
                            native_groups=False,
                            cpu_list=effective_cpu_list,
                            seed=seed,
                            runtime_seed=runtime_seed,
                            build_timeout_s=args.build_timeout,
                        )
                    )
                else:
                    cold_ng_runs.append(
                        run_tersus_build(
                            tersus_bin=tersus_bin,
                            repo_root=repo_root,
                            cache_dir=ng_cache,
                            app_path=app_ng,
                            pkg_roots=roots_ng,
                            out_bin=out_dir / "app_cold_ng",
                            jobs=args.jobs,
                            native_groups=True,
                            cpu_list=effective_cpu_list,
                            seed=seed,
                            runtime_seed=runtime_seed,
                            build_timeout_s=args.build_timeout,
                        )
                    )

            # Scenario 2: Provider body-only edit rebuild on leaf0 (same contract, effects, ABI)
            edit_sources = generate_dag_sources(args.width, leaf0_body_variant=run_idx + 1, leaf0_effect_edit=False)
            sync_dag_workspace(base_src_dir, edit_sources)
            sync_dag_workspace(ng_src_dir, edit_sources)

            for mode in order:
                if mode == "base":
                    edit_base_runs.append(
                        run_tersus_build(
                            tersus_bin=tersus_bin,
                            repo_root=repo_root,
                            cache_dir=base_cache,
                            app_path=app_base,
                            pkg_roots=roots_base,
                            out_bin=out_dir / "app_edit_base",
                            jobs=args.jobs,
                            native_groups=False,
                            cpu_list=effective_cpu_list,
                            seed=seed,
                            runtime_seed=runtime_seed,
                            build_timeout_s=args.build_timeout,
                        )
                    )
                else:
                    edit_ng_runs.append(
                        run_tersus_build(
                            tersus_bin=tersus_bin,
                            repo_root=repo_root,
                            cache_dir=ng_cache,
                            app_path=app_ng,
                            pkg_roots=roots_ng,
                            out_bin=out_dir / "app_edit_ng",
                            jobs=args.jobs,
                            native_groups=True,
                            cpu_list=effective_cpu_list,
                            seed=seed,
                            runtime_seed=runtime_seed,
                            build_timeout_s=args.build_timeout,
                        )
                    )

            # Scenario 3: Warm no-op rebuild (no edits after Scenario 2)
            for mode in order:
                if mode == "base":
                    warm_base_runs.append(
                        run_tersus_build(
                            tersus_bin=tersus_bin,
                            repo_root=repo_root,
                            cache_dir=base_cache,
                            app_path=app_base,
                            pkg_roots=roots_base,
                            out_bin=out_dir / "app_warm_base",
                            jobs=args.jobs,
                            native_groups=False,
                            cpu_list=effective_cpu_list,
                            seed=seed,
                            runtime_seed=runtime_seed,
                            build_timeout_s=args.build_timeout,
                        )
                    )
                else:
                    warm_ng_runs.append(
                        run_tersus_build(
                            tersus_bin=tersus_bin,
                            repo_root=repo_root,
                            cache_dir=ng_cache,
                            app_path=app_ng,
                            pkg_roots=roots_ng,
                            out_bin=out_dir / "app_warm_ng",
                            jobs=args.jobs,
                            native_groups=True,
                            cpu_list=effective_cpu_list,
                            seed=seed,
                            runtime_seed=runtime_seed,
                            build_timeout_s=args.build_timeout,
                        )
                    )

            # Scenario 4 (--gate): Transitive inferred-effect edit + positive control on final run's warm caches
            if args.gate and run_idx == args.runs - 1:
                fx_sources = generate_dag_sources(
                    args.width,
                    leaf0_body_variant=0,
                    leaf0_effect_edit=True,
                    include_purity_check=True,
                )
                sync_dag_workspace(base_src_dir, fx_sources)
                sync_dag_workspace(ng_src_dir, fx_sources)
                effect_ng_run = run_tersus_build(
                    tersus_bin=tersus_bin,
                    repo_root=repo_root,
                    cache_dir=ng_cache,
                    app_path=app_ng,
                    pkg_roots=roots_ng,
                    out_bin=out_dir / "app_fx_ng",
                    jobs=args.jobs,
                    native_groups=True,
                    cpu_list=effective_cpu_list,
                    seed=seed,
                    runtime_seed=runtime_seed,
                    execute_output=False,
                    build_timeout_s=args.build_timeout,
                )
                effect_base_run = run_tersus_build(
                    tersus_bin=tersus_bin,
                    repo_root=repo_root,
                    cache_dir=base_cache,
                    app_path=app_base,
                    pkg_roots=roots_base,
                    out_bin=out_dir / "app_fx_base",
                    jobs=args.jobs,
                    native_groups=False,
                    cpu_list=effective_cpu_list,
                    seed=seed,
                    runtime_seed=runtime_seed,
                    execute_output=False,
                    build_timeout_s=args.build_timeout,
                )

                pos_sources = generate_dag_sources(
                    args.width,
                    leaf0_body_variant=0,
                    leaf0_effect_edit=True,
                    include_purity_check=False,
                )
                sync_dag_workspace(base_src_dir, pos_sources)
                sync_dag_workspace(ng_src_dir, pos_sources)
                effect_pos_ng_run = run_tersus_build(
                    tersus_bin=tersus_bin,
                    repo_root=repo_root,
                    cache_dir=ng_cache,
                    app_path=app_ng,
                    pkg_roots=roots_ng,
                    out_bin=out_dir / "app_fx_pos_ng",
                    jobs=args.jobs,
                    native_groups=True,
                    cpu_list=effective_cpu_list,
                    seed=seed,
                    runtime_seed=runtime_seed,
                    execute_output=True,
                    build_timeout_s=args.build_timeout,
                )
                effect_pos_base_run = run_tersus_build(
                    tersus_bin=tersus_bin,
                    repo_root=repo_root,
                    cache_dir=base_cache,
                    app_path=app_base,
                    pkg_roots=roots_base,
                    out_bin=out_dir / "app_fx_pos_base",
                    jobs=args.jobs,
                    native_groups=False,
                    cpu_list=effective_cpu_list,
                    seed=seed,
                    runtime_seed=runtime_seed,
                    execute_output=True,
                    build_timeout_s=args.build_timeout,
                )

    report: dict = {
        "schema_version": 2,
        "config": {
            "width": args.width,
            "expected_groups": args.width + 2,
            "runs": args.runs,
            "jobs": args.jobs,
            "build_timeout_s": args.build_timeout,
            "cpu_list_arg": args.cpu_list,
            "effective_cpu_list": effective_cpu_list,
            "effective_cpu_affinity": effective_affinity,
            "available_cpu_affinity": available_affinity,
            "worker_budget": {
                "TERSUS_VAL_WORKERS": args.jobs,
                "TERSUS_FINISH_WORKERS": args.jobs,
                "TERSUS_THINLTO_JOBS": args.jobs,
                "TERSUS_JOBS": args.jobs,
            },
            "tersus_bin": str(tersus_bin),
            "repo_root": str(repo_root),
            "gate": bool(args.gate),
        },
        "scenarios": {
            "cold_wide": {
                "baseline": summarize_measurements(cold_base_runs),
                "native_groups": summarize_measurements(cold_ng_runs),
            },
            "body_only_edit": {
                "baseline": summarize_measurements(edit_base_runs),
                "native_groups": summarize_measurements(edit_ng_runs),
            },
            "warm_noop": {
                "baseline": summarize_measurements(warm_base_runs),
                "native_groups": summarize_measurements(warm_ng_runs),
            },
        },
    }

    for sc_key in ("cold_wide", "body_only_edit", "warm_noop"):
        sc = report["scenarios"][sc_key]
        bw = sc["baseline"]["wall_s"]["median"]
        nw = sc["native_groups"]["wall_s"]["median"]
        sc["speedup_ratio"] = round(bw / nw, 4) if nw > 0 else None

    gate_passed = True
    if args.gate:
        assert effect_ng_run is not None
        gate_checks = evaluate_gate(
            width=args.width,
            jobs=args.jobs,
            cold_baseline=cold_base_runs[-1],
            cold_native=cold_ng_runs[-1],
            edit_baseline=edit_base_runs[-1],
            edit_native=edit_ng_runs[-1],
            warm_baseline=warm_base_runs[-1],
            warm_native=warm_ng_runs[-1],
            effect_native=effect_ng_run,
            effect_baseline=effect_base_run,
            effect_positive_native=effect_pos_ng_run,
            effect_positive_baseline=effect_pos_base_run,
        )
        # Also verify every earlier run's parity and core telemetry when --runs > 1.
        for idx in range(args.runs - 1):
            extra = evaluate_gate(
                width=args.width,
                jobs=args.jobs,
                cold_baseline=cold_base_runs[idx],
                cold_native=cold_ng_runs[idx],
                edit_baseline=edit_base_runs[idx],
                edit_native=edit_ng_runs[idx],
                warm_baseline=warm_base_runs[idx],
                warm_native=warm_ng_runs[idx],
                effect_native=effect_ng_run,
                effect_baseline=effect_base_run,
            )
            for chk in extra:
                if chk.name != "inferred_effect_invalidation" and not chk.passed:
                    gate_checks.append(GateCheck(f"run{idx}_{chk.name}", False, chk.detail))

        gate_passed = all(c.passed for c in gate_checks)
        report["scenarios"]["inferred_effect_edit"] = {
            "native_groups": summarize_measurements([effect_ng_run]),
            "baseline": summarize_measurements([effect_base_run]) if effect_base_run is not None else None,
            "positive_control_native_groups": summarize_measurements([effect_pos_ng_run]) if effect_pos_ng_run is not None else None,
            "positive_control_baseline": summarize_measurements([effect_pos_base_run]) if effect_pos_base_run is not None else None,
        }
        report["gate"] = {
            "passed": gate_passed,
            "passed_count": sum(1 for c in gate_checks if c.passed),
            "total_count": len(gate_checks),
            "checks": [asdict(c) for c in gate_checks],
        }

    print(format_summary_table(report))

    if args.json_out:
        out_path = Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Non-gate runs still fail if any measured build returned non-zero.
    if not args.gate:
        all_runs = cold_base_runs + cold_ng_runs + edit_base_runs + edit_ng_runs + warm_base_runs + warm_ng_runs
        failed = [r for r in all_runs if r.returncode != 0]
        if failed:
            print(f"ERROR: {len(failed)} build(s) failed.", file=sys.stderr)
            return 1
        return 0

    return 0 if gate_passed else 1


def main(argv: list[str] | None = None) -> int:
    args = parse_and_validate_args(argv)
    try:
        return run_benchmark(args)
    except (FileNotFoundError, RuntimeError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
