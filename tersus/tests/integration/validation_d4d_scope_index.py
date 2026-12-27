#!/usr/bin/env python3
"""Run D4d/S3 reachable legal controls, observational-equivalence probes, and 6 isolated negative controls."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TERSUS_DIR = Path(__file__).resolve().parents[2]


def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=str(TERSUS_DIR), capture_output=True, text=True)


def make_pkg_dir(td: Path, val_src: Path, fixture: Path, copy_files: set[str] | None = None) -> tuple[Path, Path]:
    copy_files = copy_files or set()
    val_pkg = td / "validation"
    val_pkg.mkdir()
    for p in val_src.iterdir():
        if p.name == "driver.tersus":
            continue
        dst = val_pkg / p.name
        if p.name in copy_files:
            dst.write_text(p.read_text(encoding="utf-8"), encoding="utf-8")
        else:
            dst.symlink_to(p)
    entry = val_pkg / "test_driver.tersus"
    entry.write_text(fixture.read_text(encoding="utf-8"), encoding="utf-8")
    return val_pkg, entry


def main() -> int:
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <tersus-bin>", file=sys.stderr)
        return 2
    tersus_bin = str(Path(sys.argv[1]).resolve())
    val_src = TERSUS_DIR / "lib" / "validation"
    fixture = TERSUS_DIR / "tests" / "integration" / "validation_d4d_scope_index.tersus"

    base_cmd = [
        tersus_bin,
        "--package-root", f"data={TERSUS_DIR / 'lib' / 'data'}",
    ]
    if os.environ.get("TERSUS_CACHE_DIR"):
        base_cmd += ["--cache-dir", os.environ["TERSUS_CACHE_DIR"]]

    # 1. Reachable legal control + runtime observational-equivalence & scope probes.
    with tempfile.TemporaryDirectory(prefix="tersus-val-d4d-pos-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture)
        res = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "--freestanding-checked", "run", str(entry)])
        if res.returncode != 0 or res.stdout.strip() != "0":
            print("FAIL: D4d reachable legal control failed:", file=sys.stderr)
            print(res.stdout, file=sys.stderr)
            print(res.stderr, file=sys.stderr)
            return 1

    # 2. Negative Control 1 (isolated): falsify consequent of scopedRunFor law.
    with tempfile.TemporaryDirectory(prefix="tersus-val-d4d-nc1-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture)
        src = entry.read_text(encoding="utf-8")
        needle = "    affirm !(r.result.outcome is StepOutcome::Unreachable);"
        repl = "    affirm r.result.outcome is StepOutcome::Unreachable;"
        assert needle in src
        entry.write_text(src.replace(needle, repl, 1), encoding="utf-8")
        nc1 = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "check", str(entry)])
        nc1_out = (nc1.stdout + nc1.stderr).strip()
        if nc1.returncode == 0 or "Could not prove" not in nc1_out:
            print("FAIL: NC1 did not fail as expected:", file=sys.stderr)
            print(nc1_out, file=sys.stderr)
            return 1

    # 3. Negative Control 2 (isolated): break production op (unindexSmallValAt) keeping its spec unchanged.
    with tempfile.TemporaryDirectory(prefix="tersus-val-d4d-nc2-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture, copy_files={"validation.tersus"})
        vp = val_pkg / "validation.tersus"
        vsrc = vp.read_text(encoding="utf-8")
        needle2 = "                if hasSmallIntBefore(constants, p, sv) {"
        repl2 = "                if false {"
        assert needle2 in vsrc
        vp.write_text(vsrc.replace(needle2, repl2, 1), encoding="utf-8")
        nc2 = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "check", str(entry)])
        nc2_out = (nc2.stdout + nc2.stderr).strip()
        if nc2.returncode == 0 or "Could not prove" not in nc2_out:
            print("FAIL: NC2 did not fail as expected:", file=sys.stderr)
            print(nc2_out, file=sys.stderr)
            return 1

    # 4. Negative Control 3 (isolated): remove exported guarantee from scopedRunFor keeping caller obligation.
    with tempfile.TemporaryDirectory(prefix="tersus-val-d4d-nc3-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture, copy_files={"execution.tersus"})
        ep = val_pkg / "execution.tersus"
        esrc = ep.read_text(encoding="utf-8")
        needle3 = "fn scopedRunFor(state: ExecutionState, index: FactIndex, steps: &List<ExecutionStep>, i: Int, depth: Int, ghost query: &IntKeyQuery) -> StepsRun [{\n    affirm depth >= 0;\n}] [{\n    affirm !(return.result.outcome is StepOutcome::Unreachable);"
        repl3 = "fn scopedRunFor(state: ExecutionState, index: FactIndex, steps: &List<ExecutionStep>, i: Int, depth: Int, ghost query: &IntKeyQuery) -> StepsRun [{\n    affirm depth >= 0;\n}] [{"
        assert needle3 in esrc
        ep.write_text(esrc.replace(needle3, repl3, 1), encoding="utf-8")
        nc3 = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "check", str(entry)])
        nc3_out = (nc3.stdout + nc3.stderr).strip()
        if nc3.returncode == 0 or "Could not prove" not in nc3_out:
            print("FAIL: NC3 did not fail as expected:", file=sys.stderr)
            print(nc3_out, file=sys.stderr)
            return 1

    # 5. Negative Control 4 (S3 isolated): mutate finishScoped (turn Malformed into Ok) keeping its spec unchanged.
    with tempfile.TemporaryDirectory(prefix="tersus-val-s3-nc4-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture, copy_files={"execution.tersus"})
        ep = val_pkg / "execution.tersus"
        esrc = ep.read_text(encoding="utf-8")
        needle4 = "    if outcome is StepOutcome::Malformed {\n        out = StepOutcome::Malformed { step: i };"
        repl4 = "    if outcome is StepOutcome::Malformed {\n        out = StepOutcome::Ok;"
        assert needle4 in esrc
        ep.write_text(esrc.replace(needle4, repl4, 1), encoding="utf-8")
        nc4 = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "check", str(entry)])
        nc4_out = (nc4.stdout + nc4.stderr).strip()
        if nc4.returncode == 0 or "Could not prove" not in nc4_out or "finishScoped" not in nc4_out or "[output contract" not in nc4_out:
            print("FAIL: NC4 did not fail as expected:", file=sys.stderr)
            print(nc4_out, file=sys.stderr)
            return 1

    # 6. Negative Control 5 (S3 isolated): mutate scopedRunFor's Malformed return to Ok keeping its spec unchanged.
    with tempfile.TemporaryDirectory(prefix="tersus-val-s3-nc5-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture, copy_files={"execution.tersus"})
        ep = val_pkg / "execution.tersus"
        esrc = ep.read_text(encoding="utf-8")
        needle5 = "        affirm res.result.outcome is StepOutcome::Malformed;\n        return res;"
        repl5 = "        affirm res.result.outcome is StepOutcome::Malformed;\n        outBad = StepOutcome::Ok;\n        if outBad is StepOutcome::Unreachable { affirm false; };\n        return StepsRun { result: ExecutionResult { outcome: outBad, state: res.result.state }, index: res.index };"
        assert needle5 in esrc
        ep.write_text(esrc.replace(needle5, repl5, 1), encoding="utf-8")
        nc5 = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "check", str(entry)])
        nc5_out = (nc5.stdout + nc5.stderr).strip()
        if nc5.returncode == 0 or "Could not prove" not in nc5_out or "StepOutcome::Malformed" not in nc5_out or "scopedRunFor" not in nc5_out or "[output contract" not in nc5_out:
            print("FAIL: NC5 did not fail as expected:", file=sys.stderr)
            print(nc5_out, file=sys.stderr)
            return 1

    # 7. Negative Control 6 (S3 isolated): mutate runOnTrunk (return Ok instead of executeIndexed's outcome) keeping its spec unchanged.
    with tempfile.TemporaryDirectory(prefix="tersus-val-s3-nc6-") as td:
        val_pkg, entry = make_pkg_dir(Path(td), val_src, fixture, copy_files={"flow.tersus"})
        fp = val_pkg / "flow.tersus"
        fsrc = fp.read_text(encoding="utf-8")
        needle6 = "    return TrunkRun { trunk: Trunk { state: ran, index: after, trail: trail, saved: saved }, outcome: outcome };"
        repl6 = "    return TrunkRun { trunk: Trunk { state: ran, index: after, trail: trail, saved: saved }, outcome: StepOutcome::Ok };"
        assert needle6 in fsrc
        fp.write_text(fsrc.replace(needle6, repl6, 1), encoding="utf-8")
        nc6 = run_cmd(base_cmd + ["--package-root", f"validation={val_pkg}", "check", str(entry)])
        nc6_out = (nc6.stdout + nc6.stderr).strip()
        if nc6.returncode == 0 or "Could not prove" not in nc6_out or "runOnTrunk" not in nc6_out or "[output contract" not in nc6_out:
            print("FAIL: NC6 did not fail as expected:", file=sys.stderr)
            print(nc6_out, file=sys.stderr)
            return 1

    print("VALIDATION_D4D_SCOPE_INDEX_OK")
    print(f"NEG_CTRL1: {nc1_out}")
    print(f"NEG_CTRL2: {nc2_out}")
    print(f"NEG_CTRL3: {nc3_out}")
    print(f"NEG_CTRL4: {nc4_out}")
    print(f"NEG_CTRL5: {nc5_out}")
    print(f"NEG_CTRL6: {nc6_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
