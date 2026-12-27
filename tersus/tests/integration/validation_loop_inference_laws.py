#!/usr/bin/env python3
"""Run reachable legal controls and 7 isolated negative controls for D3c + D3d + S2 (loopInference.tersus & flow.tersus)."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TERSUS_DIR = Path(__file__).resolve().parents[2]


def setup_workspace(td: Path, fixture: Path) -> tuple[Path, Path]:
    val_src = TERSUS_DIR / "lib" / "validation"
    val_pkg = td / "validation"
    val_pkg.mkdir()
    for p in val_src.iterdir():
        if p.name == "driver.tersus":
            continue
        (val_pkg / p.name).symlink_to(p)
    entry = val_pkg / "test_driver.tersus"
    entry.symlink_to(fixture)
    return val_pkg, entry


def run_tersus(tersus_bin: str, args: list[str]) -> subprocess.CompletedProcess:
    cmd = [
        tersus_bin,
        "--package-root", f"data={TERSUS_DIR / 'lib' / 'data'}",
    ]
    if os.environ.get("TERSUS_CACHE_DIR"):
        cmd += ["--cache-dir", os.environ["TERSUS_CACHE_DIR"]]
    cmd += args
    return subprocess.run(cmd, cwd=str(TERSUS_DIR), capture_output=True, text=True)


def main() -> int:
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <tersus-bin>", file=sys.stderr)
        return 2
    tersus_bin = str(Path(sys.argv[1]).resolve())
    fixture = TERSUS_DIR / "tests" / "integration" / "validation_loop_inference_laws.tersus"

    # 1. Reachable legal control (validated + compiled freestanding-checked + executed -> 0)
    with tempfile.TemporaryDirectory(prefix="tersus-val-d3cd-legal-") as td:
        _, entry = setup_workspace(Path(td), fixture)
        res = run_tersus(tersus_bin, ["--freestanding-checked", "run", str(entry)])
        if res.returncode != 0 or res.stdout.strip() != "0":
            print("FAIL: reachable legal control failed:", file=sys.stderr)
            print(res.stdout, file=sys.stderr)
            print(res.stderr, file=sys.stderr)
            return 1

    # 2. Negative Control 1 (D3c falsified consequent under unchanged reachable antecedent)
    with tempfile.TemporaryDirectory(prefix="tersus-val-d3cd-neg1-") as td:
        _, entry = setup_workspace(Path(td), fixture)
        bad_src = fixture.read_text(encoding="utf-8")
        needle = "    affirm get(gL.checks, 0) === ExecutionStep::Check { relation: ValidatorRelation::AtMost, left: ValueRef::Local { local: 0 }, right: ValueRef::Term { term: 10 }, quiet: false };"
        replacement = "    affirm get(gL.checks, 0) === ExecutionStep::Check { relation: ValidatorRelation::AtMost, left: ValueRef::Term { term: 10 }, right: ValueRef::Local { local: 0 }, quiet: false };"
        assert needle in bad_src
        entry.unlink()
        entry.write_text(bad_src.replace(needle, replacement, 1), encoding="utf-8")
        neg1 = run_tersus(tersus_bin, ["check", str(entry)])
        out1 = (neg1.stdout + neg1.stderr).strip()
        if neg1.returncode == 0 or "Could not prove:" not in out1:
            print("FAIL: negative control 1 did not fail as expected:", file=sys.stderr)
            print(out1, file=sys.stderr)
            return 1

    # 3. Negative Control 2 (D3c replay operand mutation keeping candidate IDs & filtering intact)
    with tempfile.TemporaryDirectory(prefix="tersus-val-d3cd-neg2-") as td:
        val_pkg, entry = setup_workspace(Path(td), fixture)
        li_link = val_pkg / "loopInference.tersus"
        li_src = (TERSUS_DIR / "lib" / "validation" / "loopInference.tersus").read_text(encoding="utf-8")
        needle2 = "    cStep = ExecutionStep::Check { relation: relation, left: leftRef, right: rightRef, quiet: false };"
        replacement2 = "    cStep = ExecutionStep::Check { relation: relation, left: rightRef, right: leftRef, quiet: false };"
        assert needle2 in li_src
        li_link.unlink()
        li_link.write_text(li_src.replace(needle2, replacement2, 1), encoding="utf-8")
        neg2 = run_tersus(tersus_bin, ["check", str(entry)])
        out2 = (neg2.stdout + neg2.stderr).strip()
        if neg2.returncode == 0 or "Could not prove:" not in out2 or "makeInferGoal" not in out2:
            print("FAIL: negative control 2 did not fail on makeInferGoal correspondence:", file=sys.stderr)
            print(out2, file=sys.stderr)
            return 1

    # 4. Negative Control 3 (D3d retry/publish invariant violation: publishing with dropped > 0)
    with tempfile.TemporaryDirectory(prefix="tersus-val-d3cd-neg3-") as td:
        val_pkg, entry = setup_workspace(Path(td), fixture)
        fl_link = val_pkg / "flow.tersus"
        fl_src = (TERSUS_DIR / "lib" / "validation" / "flow.tersus").read_text(encoding="utf-8")
        needle3 = "        return RetryStep { survivors: withoutCandidatesFor(&survivors, dropped, &q), publish: false, failed: false };"
        replacement3 = "        return RetryStep { survivors: withoutCandidatesFor(&survivors, dropped, &q), publish: true, failed: false };"
        assert needle3 in fl_src
        fl_link.unlink()
        fl_link.write_text(fl_src.replace(needle3, replacement3, 1), encoding="utf-8")
        neg3 = run_tersus(tersus_bin, ["check", str(entry)])
        out3 = (neg3.stdout + neg3.stderr).strip()
        if neg3.returncode == 0 or "Could not prove:" not in out3 or "loopRetryNext" not in out3:
            print("FAIL: negative control 3 did not fail on loopRetryNext:", file=sys.stderr)
            print(out3, file=sys.stderr)
            return 1

    # 5. Negative Control 4 (S2 checkLoopVariant ranking mutation: Less -> AtMost directly in CountingDown)
    with tempfile.TemporaryDirectory(prefix="tersus-val-s2-neg4-") as td:
        val_pkg, entry = setup_workspace(Path(td), fixture)
        fl_link = val_pkg / "flow.tersus"
        fl_src = (TERSUS_DIR / "lib" / "validation" / "flow.tersus").read_text(encoding="utf-8")
        needle4 = "            r0 = trunkProvesRelation(trunk, ValidatorRelation::Less, nextTerm, frame.prior);"
        replacement4 = "            r0 = trunkProvesRelation(trunk, ValidatorRelation::AtMost, nextTerm, frame.prior);"
        assert needle4 in fl_src
        fl_link.unlink()
        fl_link.write_text(fl_src.replace(needle4, replacement4, 1), encoding="utf-8")
        neg4 = run_tersus(tersus_bin, ["check", str(entry)])
        out4 = (neg4.stdout + neg4.stderr).strip()
        if neg4.returncode == 0 or "Could not prove:" not in out4 or "checkLoopVariant" not in out4 or "[output contract]" not in out4:
            print("FAIL: negative control 4 did not fail on checkLoopVariant output contract:", file=sys.stderr)
            print(out4, file=sys.stderr)
            return 1

    # 6. Negative Control 5 (D3d candidateStepsFor pushing non-quiet check steps)
    with tempfile.TemporaryDirectory(prefix="tersus-val-d3cd-neg5-") as td:
        val_pkg, entry = setup_workspace(Path(td), fixture)
        li_link = val_pkg / "loopInference.tersus"
        li_src = (TERSUS_DIR / "lib" / "validation" / "loopInference.tersus").read_text(encoding="utf-8")
        needle5 = "            checks.push(quietStep(get(goal.checks, ci)));"
        replacement5 = "            checks.push(clone(get(goal.checks, ci)));"
        assert needle5 in li_src
        li_link.unlink()
        li_link.write_text(li_src.replace(needle5, replacement5, 1), encoding="utf-8")
        neg5 = run_tersus(tersus_bin, ["check", str(entry)])
        out5 = (neg5.stdout + neg5.stderr).strip()
        if neg5.returncode == 0 or "Could not prove:" not in out5 or "candidateStepsFor" not in out5:
            print("FAIL: negative control 5 did not fail on candidateStepsFor:", file=sys.stderr)
            print(out5, file=sys.stderr)
            return 1

    # 7. Negative Control 6 (S2 loopMeasureTerms dropping viIsZero check)
    with tempfile.TemporaryDirectory(prefix="tersus-val-s2-neg6-") as td:
        val_pkg, entry = setup_workspace(Path(td), fixture)
        fl_link = val_pkg / "flow.tersus"
        fl_src = (TERSUS_DIR / "lib" / "validation" / "flow.tersus").read_text(encoding="utf-8")
        needle6 = (
            "                if known is IntegerLookup::Found {\n"
            "                    if viIsZero(&(known as IntegerLookup::Found).value) {\n"
            "                        return LoopEntryTerms { found: true, prior: (old as ValueLookup::Found).term, priorOther: (other as ValueLookup::Found).term, zero: zeroTerm };\n"
            "                    };\n"
            "                };"
        )
        replacement6 = (
            "                if known is IntegerLookup::Found {\n"
            "                    return LoopEntryTerms { found: true, prior: (old as ValueLookup::Found).term, priorOther: (other as ValueLookup::Found).term, zero: zeroTerm };\n"
            "                };"
        )
        assert needle6 in fl_src
        fl_link.unlink()
        fl_link.write_text(fl_src.replace(needle6, replacement6, 1), encoding="utf-8")
        neg6 = run_tersus(tersus_bin, ["check", str(entry)])
        out6 = (neg6.stdout + neg6.stderr).strip()
        if neg6.returncode == 0 or "Could not prove:" not in out6 or "loopMeasureTerms" not in out6 or "[output contract]" not in out6:
            print("FAIL: negative control 6 did not fail on loopMeasureTerms output contract:", file=sys.stderr)
            print(out6, file=sys.stderr)
            return 1

    # 8. Negative Control 7 (S2 loopBodyUnreachable stopping after arm 0: while i < n -> while i < 1)
    with tempfile.TemporaryDirectory(prefix="tersus-val-s2-neg7-") as td:
        val_pkg, entry = setup_workspace(Path(td), fixture)
        fl_link = val_pkg / "flow.tersus"
        fl_src = (TERSUS_DIR / "lib" / "validation" / "flow.tersus").read_text(encoding="utf-8")
        needle7 = "    while i < n [{"
        replacement7 = "    while i < 1 [{"
        assert needle7 in fl_src
        fl_link.unlink()
        fl_link.write_text(fl_src.replace(needle7, replacement7, 1), encoding="utf-8")
        neg7 = run_tersus(tersus_bin, ["check", str(entry)])
        out7 = (neg7.stdout + neg7.stderr).strip()
        if neg7.returncode == 0 or "Could not prove:" not in out7 or "loopBodyUnreachable" not in out7 or "[output contract]" not in out7:
            print("FAIL: negative control 7 did not fail on loopBodyUnreachable output contract:", file=sys.stderr)
            print(out7, file=sys.stderr)
            return 1

    print("VALIDATION_LOOP_INFERENCE_LAWS_OK")
    print(f"NEG_CTRL1: {out1}")
    print(f"NEG_CTRL2: {out2}")
    print(f"NEG_CTRL3: {out3}")
    print(f"NEG_CTRL4: {out4}")
    print(f"NEG_CTRL5: {out5}")
    print(f"NEG_CTRL6: {out6}")
    print(f"NEG_CTRL7: {out7}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
