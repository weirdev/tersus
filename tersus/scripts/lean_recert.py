#!/usr/bin/env python3
"""Fast, sound Lean Stage B recertification driver for Tersus.

Cuts rebase/recertification wall time by:
  1. Extracting unchanged bootstrap units directly from the certified base seed
     in ~0.1s (via `; @tersus-unit-begin/end` markers) and compiling only units
     whose source closure changed during T1.
  2. Prewarming validator + std-cache ONCE per binary before parallel unit fan-out
     (avoiding 3x concurrent cold validator and std-cache rebuilds in T2).
  3. Reusing persistent boot-obj + ThinLTO caches in bootstrap/build.sh.
  4. Running check-ir, format, perf lint, and runner tests in parallel.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

UNITS = ("compiler", "frontend", "emitter")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def collect_changed_files(repo_root: Path, base: str) -> list[str]:
    """Return all tracked-diff (--no-renames) and untracked repo-relative paths vs base."""
    diff_raw = subprocess.check_output(
        ["git", "-C", str(repo_root), "diff", "--no-renames", "--name-only", "-z", base],
    )
    untracked_raw = subprocess.check_output(
        ["git", "-C", str(repo_root), "ls-files", "--others", "--exclude-standard", "-z"],
    )
    paths: set[str] = set()
    for blob in (diff_raw, untracked_raw):
        for entry in blob.split(b"\0"):
            if entry:
                paths.add(entry.decode("utf-8", errors="surrogateescape"))
    return sorted(paths)


def detect_changed_units(changed_files: list[str]) -> tuple[set[str], bool, bool]:
    """Return (changed_bootstrap_units, runtime_changed, validation_changed).

    Fail-closed: matches CI's needs_bootstrap rules — any unrecognized path under
    tersus/compiler/, tersus/lib/ (outside lib/validation/), or tersus/bootstrap/
    conservatively marks all 3 units. A pin-only edit (`bootstrap/tersus.sha256`)
    triggers all 3 units only when no narrower source unit changed.
    """
    units: set[str] = set()
    runtime_changed = False
    validation_changed = False
    pin_changed = False
    for raw in changed_files:
        p = raw.strip().lstrip("./")
        if not p:
            continue
        if p == "tersus/bootstrap/tersus.sha256":
            pin_changed = True
        elif p.startswith("tersus/lib/std/sys/") or p == "tersus/bootstrap/runtime.sha256":
            runtime_changed = True
            units.update(UNITS)
        elif p.startswith("tersus/lib/validation/"):
            validation_changed = True
        elif p.startswith("tersus/compiler/"):
            units.add("compiler")
        elif p.startswith(("tersus/lib/elaborate/", "tersus/lib/parser/")):
            units.add("frontend")
        elif p.startswith("tersus/lib/mir/"):
            # compiler imports mir::full / mir::reader; emitter compiles lib/mir/.
            units.update(("compiler", "emitter"))
        elif p.startswith(("tersus/lib/data/", "tersus/lib/std/", "tersus/bootstrap/")):
            units.update(UNITS)
        elif p.startswith("tersus/lib/"):
            # Unknown library subtree: fail closed.
            units.update(UNITS)
    if pin_changed and not units:
        units.update(UNITS)
    return units, runtime_changed, validation_changed


def extract_unit_from_seed(seed_path: Path, unit: str, out_path: Path) -> bool:
    """Extract a single unit's exact LLVM IR slice from a unified seed with unit markers."""
    begin_marker = f"; @tersus-unit-begin {unit}\n".encode("ascii")
    end_marker = f"; @tersus-unit-end {unit}\n".encode("ascii")
    found_begin = False
    found_end = False
    tmp_path = out_path.with_suffix(out_path.suffix + f".tmp.{os.getpid()}")
    try:
        with seed_path.open("rb") as src, tmp_path.open("wb") as dst:
            for line in src:
                if not found_begin:
                    if line == begin_marker:
                        found_begin = True
                    continue
                if line == end_marker:
                    found_end = True
                    break
                dst.write(line)
        if not (found_begin and found_end):
            tmp_path.unlink(missing_ok=True)
            return False
        # Strip the single newline combineUnifiedSeed inserts before `; @tersus-unit-end`.
        size = tmp_path.stat().st_size
        if size > 0:
            with tmp_path.open("r+b") as f:
                f.seek(size - 1)
                if f.read(1) == b"\n":
                    f.truncate(size - 1)
        tmp_path.replace(out_path)
        return True
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def read_base_pin(repo_root: Path, base: str) -> str:
    raw = subprocess.check_output(
        ["git", "-C", str(repo_root), "show", f"{base}:tersus/bootstrap/tersus.sha256"],
        text=True,
    )
    pin = raw.strip().split()[0] if raw.strip() else ""
    if len(pin) != 64:
        raise RuntimeError(f"malformed base pin at {base}:tersus/bootstrap/tersus.sha256: {raw!r}")
    return pin


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str], label: str) -> float:
    t0 = time.monotonic()
    res = subprocess.run(cmd, cwd=str(cwd), env=env)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        raise RuntimeError(f"{label} failed (rc={res.returncode}): {' '.join(cmd)}")
    return dt


def emit_units_parallel(
    compiler_bin: Path,
    units: list[str],
    out_dir: Path,
    prefix: str,
    tersus_dir: Path,
    env: dict[str, str],
) -> dict[str, float]:
    if not units:
        return {}

    def _one(u: str) -> tuple[str, float]:
        out_ll = out_dir / f"{prefix}-{u}.ll"
        dt = run_cmd(
            [str(compiler_bin), "bootstrap", "--emit-unit", u, str(out_ll)],
            tersus_dir,
            env,
            f"{prefix}:{u}",
        )
        return u, dt

    with ThreadPoolExecutor(max_workers=len(units)) as ex:
        return dict(ex.map(_one, units))


def collect_changed_tests(changed_files: list[str], tersus_dir: Path) -> tuple[list[str], list[str], list[str]]:
    """Classify existing changed test files into (corpus_unit_paths, integration_suites, unmapped_test_paths).

    Fail-closed: only corpus `.tests`, unit `.tersus`, and manifest-listed integration suites
    are auto-executed; any other changed path under `tersus/tests/` is returned as unmapped
    so callers never silently skip it or mis-run helper/fixture inputs.
    """
    corpus_unit_paths: list[str] = []
    integration_files: list[str] = []
    unmapped_paths: list[str] = []
    for raw in changed_files:
        p = raw.strip().lstrip("./")
        if not p.startswith("tersus/tests/"):
            continue
        rel = p[len("tersus/"):]
        full = tersus_dir / rel
        if not full.is_file():
            continue
        if rel.startswith("tests/corpus/") and rel.endswith(".tests"):
            corpus_unit_paths.append(rel)
        elif rel.startswith("tests/unit/") and rel.endswith(".tersus"):
            corpus_unit_paths.append(rel)
        elif rel.startswith("tests/integration/"):
            integration_files.append(rel)
        else:
            unmapped_paths.append(rel)

    integration_suites: list[str] = []
    if integration_files:
        matched_files: set[str] = set()
        run_int_py = tersus_dir / "scripts" / "run_integration.py"
        if not run_int_py.is_file():
            raise RuntimeError(f"cannot map changed integration tests: missing {run_int_py}")
        sys_path_added = str(tersus_dir / "scripts") not in sys.path
        if sys_path_added:
            sys.path.insert(0, str(tersus_dir / "scripts"))
        try:
            import importlib
            _ri = importlib.import_module("run_integration")
            _ri = importlib.reload(_ri)
            for bucket in _ri.manifest("./tersus"):
                for lane in bucket.lanes:
                    for suite in lane.suites:
                        joined = " ".join(suite.argv)
                        for rel in integration_files:
                            if rel in joined:
                                if suite.name not in integration_suites:
                                    integration_suites.append(suite.name)
                                matched_files.add(rel)
        finally:
            if sys_path_added and str(tersus_dir / "scripts") in sys.path:
                sys.path.remove(str(tersus_dir / "scripts"))
        for rel in integration_files:
            if rel not in matched_files:
                unmapped_paths.append(rel)

    return sorted(corpus_unit_paths), integration_suites, sorted(unmapped_paths)


def run_changed_tests(
    compiler_bin: Path,
    changed_files: list[str],
    tersus_dir: Path,
    env: dict[str, str],
    workers: int,
    timings: list[tuple[str, float]],
    allow_unmapped: bool = False,
) -> bool:
    """Run every changed corpus, unit, or manifest-listed integration test.

    Returns False if unmapped test files exist and allow_unmapped is False.
    """
    test_paths, int_suites, unmapped_paths = collect_changed_tests(changed_files, tersus_dir)
    if test_paths:
        timings.append((
            f"changed_tests({len(test_paths)})",
            run_cmd([str(compiler_bin), "test", "-j", str(workers), *test_paths], tersus_dir, env, "changed_tests"),
        ))
    if int_suites:
        timings.append((
            f"changed_integration({len(int_suites)})",
            run_cmd([sys.executable, "-B", "scripts/run_integration.py", "--compiler", str(compiler_bin), *int_suites], tersus_dir, env, "changed_integration"),
        ))
    if unmapped_paths:
        msg = "unmapped changed test file(s) not auto-run: " + ", ".join(unmapped_paths)
        if not allow_unmapped:
            print(f"ERROR: {msg}; run them explicitly and re-run with --allow-unmapped-tests.", file=sys.stderr)
            return False
        print(f"WARNING: {msg} (acknowledged via --allow-unmapped-tests).", file=sys.stderr)
    return True


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Fast Lean Stage B recertification driver")
    ap.add_argument("--base", required=True, help="Git base ref/SHA to diff against")
    ap.add_argument("--base-seed", required=True, help="Verified base tersus.ll seed path")
    ap.add_argument("--runtime-seed", required=True, help="Verified runtime.ll seed path")
    ap.add_argument("--cache-dir", required=True, help="Persistent TERSUS_CACHE_DIR path")
    ap.add_argument("--out-dir", required=True, help="Working/output directory for binaries and seeds")
    default_workers = min(16, max(4, (os.cpu_count() or 4) // 3))
    ap.add_argument("--workers", type=int, default=default_workers, help=f"TERSUS_VAL_WORKERS (default: {default_workers}, auto-scaled up to 16)")
    ap.add_argument("--pin", action="store_true", help="Write T1 SHA-256 to tersus/bootstrap/tersus.sha256 after all gates pass")
    ap.add_argument("--with-check-alloc", action="store_true", help="Also run perf_guard.py check-alloc")
    ap.add_argument("--with-unit-tests", action="store_true", help="Also run --freestanding-checked test --unit")
    ap.add_argument("--force-all-t1", action="store_true", help="Recompile all 3 units in T1 (disable base-seed extraction)")
    ap.add_argument(
        "--allow-uncertified-base-seed",
        action="store_true",
        help="Allow --base-seed whose SHA-256 differs from <base>:tersus/bootstrap/tersus.sha256 (for local experiments only)",
    )
    ap.add_argument(
        "--allow-unmapped-tests",
        action="store_true",
        help="Acknowledge changed test files outside corpus/unit/manifest-listed integration suites (after running them manually)",
    )
    args = ap.parse_args(argv)

    script_dir = Path(__file__).resolve().parent
    tersus_dir = script_dir.parent
    repo_root = tersus_dir.parent
    base_seed = Path(args.base_seed).resolve()
    runtime_seed = Path(args.runtime_seed).resolve()
    cache_dir = Path(args.cache_dir).resolve()
    out_dir = Path(args.out_dir).resolve()
    cache_dir.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(parents=True, exist_ok=True)

    changed_files = collect_changed_files(repo_root, args.base)
    changed_units, runtime_changed, validation_changed = detect_changed_units(changed_files)
    needs_check_alloc = args.with_check_alloc or any(
        p.startswith(("tersus/compiler/", "tersus/lib/")) for p in changed_files
    )
    if runtime_changed:
        print("lean_recert: runtime sources/pin changed — full R1==R2 certification is required.", file=sys.stderr)
        return 2

    expected_base_pin = read_base_pin(repo_root, args.base)
    base_seed_sha = sha256_file(base_seed)
    if not args.allow_uncertified_base_seed and base_seed_sha != expected_base_pin:
        print(
            f"ERROR: --base-seed SHA-256 ({base_seed_sha}) does not match {args.base}:tersus/bootstrap/tersus.sha256 "
            f"({expected_base_pin}). Pass --allow-uncertified-base-seed only for local experiments.",
            file=sys.stderr,
        )
        return 2

    timings: list[tuple[str, float]] = []
    t_total = time.monotonic()

    base_env = dict(os.environ)
    base_env["TERSUS_ROOT"] = str(tersus_dir)
    base_env["TERSUS_RUNTIME_SEED_FILE"] = str(runtime_seed)
    base_env["TERSUS_CACHE_DIR"] = str(cache_dir)
    base_env["TERSUS_VAL_WORKERS"] = str(args.workers)

    t0_env = dict(base_env)
    t0_env["TERSUS_SEED_FILE"] = str(base_seed)
    base_bin = out_dir / "base-tersus"
    pin_file = tersus_dir / "bootstrap" / "tersus.sha256"
    orig_pin = pin_file.read_text(encoding="utf-8")
    final_pin_to_write: str | None = None

    try:
        # 1. Build base-tersus from base_seed.
        if not changed_units:
            cur_pin = orig_pin.strip().split()[0] if orig_pin.strip() else ""
            if cur_pin != expected_base_pin:
                print(
                    f"ERROR: 0-seed PR modified tersus/bootstrap/tersus.sha256 ({cur_pin} != {expected_base_pin}).",
                    file=sys.stderr,
                )
                return 1
        pin_file.write_text(base_seed_sha + "\n", encoding="utf-8")
        timings.append(("build_base", run_cmd(["sh", "bootstrap/build.sh", str(base_bin)], tersus_dir, t0_env, "build_base")))

        if not changed_units:
            print(f"lean_recert: 0 compiler/frontend/emitter units changed (validation_changed={validation_changed}).")
            if validation_changed:
                timings.append(("validate_self", run_cmd([str(base_bin), "validate-self"], tersus_dir, t0_env, "validate_self")))
            timings.append(("lint", run_cmd([sys.executable, "-B", "scripts/perf_guard.py", "lint", "--base", args.base, "--strict-base"], tersus_dir, t0_env, "lint")))
            timings.append(("fmt", run_cmd([sys.executable, "-B", "scripts/check_format.py", str(base_bin), args.base], tersus_dir, t0_env, "fmt")))
            if "tersus/scripts/run_integration.py" in changed_files or "tersus/scripts/test_run_integration.py" in changed_files:
                timings.append(("test_run_integration", run_cmd([sys.executable, "-B", "scripts/test_run_integration.py"], tersus_dir, t0_env, "test_run_integration")))
                timings.append(("test_integration_worker", run_cmd([sys.executable, "-B", "scripts/test_integration_worker.py"], tersus_dir, t0_env, "test_integration_worker")))
            if "tersus/scripts/perf_guard.py" in changed_files or "tersus/scripts/test_perf_guard.py" in changed_files:
                timings.append(("test_perf_guard", run_cmd([sys.executable, "-B", "scripts/test_perf_guard.py"], tersus_dir, t0_env, "test_perf_guard")))
            if "tersus/scripts/lean_recert.py" in changed_files or "tersus/scripts/test_lean_recert.py" in changed_files:
                timings.append(("test_lean_recert", run_cmd([sys.executable, "-B", "scripts/test_lean_recert.py"], tersus_dir, t0_env, "test_lean_recert")))
            if needs_check_alloc:
                timings.append(("check_alloc", run_cmd([sys.executable, "-B", "scripts/perf_guard.py", "check-alloc", str(base_bin)], tersus_dir, t0_env, "check_alloc")))
            if not run_changed_tests(base_bin, changed_files, tersus_dir, t0_env, args.workers, timings, allow_unmapped=args.allow_unmapped_tests):
                return 1
            if args.with_unit_tests:
                timings.append(("unit_tests", run_cmd([str(base_bin), "--freestanding-checked", "test", "--unit"], tersus_dir, t0_env, "unit_tests")))
            print(f"LEAN_RECERT_OK (0-seed) total={time.monotonic() - t_total:.1f}s")
            return 0

        # 2. T1: Prewarm base-tersus ONCE, extract unchanged units from base_seed, compile ONLY changed units.
        timings.append(("t1_prewarm", run_cmd([str(base_bin), "check", "examples/hello.tersus"], tersus_dir, t0_env, "t1_prewarm")))
        t1_compile: list[str] = []
        t1_extracted: list[str] = []
        t_ext = time.monotonic()
        for u in UNITS:
            dst = out_dir / f"t1-{u}.ll"
            if (not args.force_all_t1) and (u not in changed_units) and extract_unit_from_seed(base_seed, u, dst):
                t1_extracted.append(u)
            else:
                t1_compile.append(u)
        if t1_extracted:
            timings.append((f"t1_extract({','.join(t1_extracted)})", time.monotonic() - t_ext))
        print(f"lean_recert: T1 extracted={t1_extracted} compile={t1_compile}")

        t_t1 = time.monotonic()
        t1_unit_times = emit_units_parallel(base_bin, t1_compile, out_dir, "t1", tersus_dir, t0_env)
        for u, dt in sorted(t1_unit_times.items()):
            timings.append((f"t1_emit_{u}", dt))
        t1_ll = out_dir / "t1.ll"
        run_cmd(
            [
                str(base_bin), "bootstrap", "--combine-seed",
                str(out_dir / "t1-compiler.ll"),
                str(out_dir / "t1-frontend.ll"),
                str(out_dir / "t1-emitter.ll"),
                str(t1_ll),
            ],
            tersus_dir,
            t0_env,
            "t1_combine",
        )
        timings.append(("t1_wall", time.monotonic() - t_t1))
        t1_sha = sha256_file(t1_ll)
        pin_file.write_text(t1_sha + "\n", encoding="utf-8")

        # 3. Build t1-tersus using cached boot-obj + ThinLTO cache.
        t1_env = dict(base_env)
        t1_env["TERSUS_SEED_FILE"] = str(t1_ll)
        t1_bin = out_dir / "t1-tersus"
        timings.append(("build_t1", run_cmd(["sh", "bootstrap/build.sh", str(t1_bin)], tersus_dir, t1_env, "build_t1")))

        # 4. T2: Prewarm t1-tersus ONCE (eliminating 3x concurrent cold validator + std-cache rebuilds!), then emit all 3 units.
        timings.append(("t2_prewarm", run_cmd([str(t1_bin), "check", "examples/hello.tersus"], tersus_dir, t1_env, "t2_prewarm")))
        t_t2 = time.monotonic()
        t2_unit_times = emit_units_parallel(t1_bin, list(UNITS), out_dir, "t2", tersus_dir, t1_env)
        for u, dt in sorted(t2_unit_times.items()):
            timings.append((f"t2_emit_{u}", dt))
        t2_ll = out_dir / "t2.ll"
        run_cmd(
            [
                str(t1_bin), "bootstrap", "--combine-seed",
                str(out_dir / "t2-compiler.ll"),
                str(out_dir / "t2-frontend.ll"),
                str(out_dir / "t2-emitter.ll"),
                str(t2_ll),
            ],
            tersus_dir,
            t1_env,
            "t2_combine",
        )
        timings.append(("t2_wall", time.monotonic() - t_t2))
        t2_sha = sha256_file(t2_ll)
        active_bin = t1_bin
        active_env = t1_env
        active_ll = t2_ll
        active_sha = t1_sha
        active_unit_prefix = "t2"
        fixpoint_label = "T1==T2"
        if t1_sha != t2_sha:
            # Compiler/IR-layout transitions can legitimately yield T1 != T2 while T2 == T3 holds:
            # build T2, emit T3 across all 3 units, and accept/pin T2 if and only if T2 == T3.
            print(f"lean_recert: T1 != T2 ({t1_sha[:12]} != {t2_sha[:12]}); attempting T2 == T3 certification...")
            pin_file.write_text(t2_sha + "\n", encoding="utf-8")
            t2_env = dict(base_env)
            t2_env["TERSUS_SEED_FILE"] = str(t2_ll)
            t2_bin = out_dir / "t2-tersus"
            timings.append(("build_t2", run_cmd(["sh", "bootstrap/build.sh", str(t2_bin)], tersus_dir, t2_env, "build_t2")))
            timings.append(("t3_prewarm", run_cmd([str(t2_bin), "check", "examples/hello.tersus"], tersus_dir, t2_env, "t3_prewarm")))
            t_t3 = time.monotonic()
            t3_unit_times = emit_units_parallel(t2_bin, list(UNITS), out_dir, "t3", tersus_dir, t2_env)
            for u, dt in sorted(t3_unit_times.items()):
                timings.append((f"t3_emit_{u}", dt))
            t3_ll = out_dir / "t3.ll"
            run_cmd(
                [
                    str(t2_bin), "bootstrap", "--combine-seed",
                    str(out_dir / "t3-compiler.ll"),
                    str(out_dir / "t3-frontend.ll"),
                    str(out_dir / "t3-emitter.ll"),
                    str(t3_ll),
                ],
                tersus_dir,
                t2_env,
                "t3_combine",
            )
            timings.append(("t3_wall", time.monotonic() - t_t3))
            t3_sha = sha256_file(t3_ll)
            if t2_sha != t3_sha:
                print(
                    f"ERROR: bootstrap fixpoint mismatch! T1 != T2 and T2 != T3\n"
                    f"  T1={t1_sha}\n  T2={t2_sha}\n  T3={t3_sha}",
                    file=sys.stderr,
                )
                return 1
            active_bin = t2_bin
            active_env = t2_env
            active_ll = t3_ll
            active_sha = t2_sha
            active_unit_prefix = "t3"
            fixpoint_label = "T2==T3"

        # 5. Fast gates in parallel: check-ir, check_format, perf lint, optional runner tests.
        t_gates = time.monotonic()
        gate_cmds: list[tuple[str, list[str]]] = [
            ("check-ir", [
                sys.executable, "-B", "scripts/perf_guard.py", "check-ir",
                str(out_dir / f"{active_unit_prefix}-compiler.ll"),
                str(out_dir / f"{active_unit_prefix}-frontend.ll"),
                str(out_dir / f"{active_unit_prefix}-emitter.ll"),
                str(active_ll),
            ]),
            ("fmt", [sys.executable, "-B", "scripts/check_format.py", str(active_bin), args.base]),
            ("lint", [sys.executable, "-B", "scripts/perf_guard.py", "lint", "--base", args.base, "--strict-base"]),
        ]
        if "tersus/scripts/run_integration.py" in changed_files or "tersus/scripts/test_run_integration.py" in changed_files:
            gate_cmds.append(("test_run_integration", [sys.executable, "-B", "scripts/test_run_integration.py"]))
            gate_cmds.append(("test_integration_worker", [sys.executable, "-B", "scripts/test_integration_worker.py"]))
        if "tersus/scripts/perf_guard.py" in changed_files or "tersus/scripts/test_perf_guard.py" in changed_files:
            gate_cmds.append(("test_perf_guard", [sys.executable, "-B", "scripts/test_perf_guard.py"]))
        if "tersus/scripts/lean_recert.py" in changed_files or "tersus/scripts/test_lean_recert.py" in changed_files:
            gate_cmds.append(("test_lean_recert", [sys.executable, "-B", "scripts/test_lean_recert.py"]))
        with ThreadPoolExecutor(max_workers=len(gate_cmds)) as ex:
            futs = [ex.submit(run_cmd, cmd, tersus_dir, active_env, lbl) for lbl, cmd in gate_cmds]
            for f in futs:
                f.result()
        timings.append(("fast_gates_wall", time.monotonic() - t_gates))

        if validation_changed:
            timings.append(("validate_self", run_cmd([str(active_bin), "validate-self"], tersus_dir, active_env, "validate_self")))
        if needs_check_alloc:
            timings.append(("check_alloc", run_cmd([sys.executable, "-B", "scripts/perf_guard.py", "check-alloc", str(active_bin)], tersus_dir, active_env, "check_alloc")))
        if not run_changed_tests(active_bin, changed_files, tersus_dir, active_env, args.workers, timings, allow_unmapped=args.allow_unmapped_tests):
            return 1
        if args.with_unit_tests:
            timings.append(("unit_tests", run_cmd([str(active_bin), "--freestanding-checked", "test", "--unit"], tersus_dir, active_env, "unit_tests")))

        if args.pin:
            final_pin_to_write = active_sha + "\n"
        else:
            orig_pin_hex = orig_pin.strip().split()[0] if orig_pin.strip() else ""
            if orig_pin_hex != active_sha:
                print(
                    f"ERROR: tersus/bootstrap/tersus.sha256 ({orig_pin_hex}) does not match verified {fixpoint_label} ({active_sha}); "
                    "re-run with --pin to update it.",
                    file=sys.stderr,
                )
                return 1

        total_s = time.monotonic() - t_total
        print("\n=== Lean Stage B Phase Timings ===")
        for lbl, dt in timings:
            print(f"  {lbl:32s} {dt:7.1f}s")
        print(f"  {'TOTAL':32s} {total_s:7.1f}s")
        tag = "LEAN_RECERT_OK (UNCERTIFIED BASE SEED)" if args.allow_uncertified_base_seed else "LEAN_RECERT_OK"
        print(f"{tag} {fixpoint_label}={active_sha}")
        return 0
    finally:
        if final_pin_to_write is not None:
            pin_file.write_text(final_pin_to_write, encoding="utf-8")
        else:
            pin_file.write_text(orig_pin, encoding="utf-8")


if __name__ == "__main__":
    raise SystemExit(main())
