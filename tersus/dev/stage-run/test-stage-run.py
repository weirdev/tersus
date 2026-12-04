#!/usr/bin/env python3
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

EXPECTED_LINKED_BYTES = 2920
EXPECTED_LINKED_SHA256 = "8dfc60a116f7c6cc3d30ddbfa83ffe44703cc4cffe8bd7a4cd7c1b5098c9371b"
EXPECTED_IR_BYTES = 3764
EXPECTED_IR_SHA256 = "e09afdac8809fd72315fd42641a482f3a3a39f67b4b7c13b77a6ae86f0c9b234"
FORBIDDEN_EXECS = ("ghc", "python", "/bin/sh", "/usr/bin/sh", "bash", "sha256sum", "curl")
FORBIDDEN_SYMBOLS = {
    "__libc_start_main",
    "__stack_chk_fail",
    "__stack_chk_guard",
    "__morestack",
    "malloc",
    "free",
    "realloc",
    "calloc",
    "printf",
    "fopen",
    "exit",
    "abort",
}


def audit_freestanding_elf(path, readelf, nm, env):
    elf = subprocess.check_output([readelf, "-W", "-l", "-d", path], env=env)
    assert b"INTERP" not in elf and b"(NEEDED)" not in elf, (path, elf.decode("utf-8", "replace"))
    undef = subprocess.check_output([nm, "-u", path], env=env)
    assert undef == b"", (path, undef.decode("utf-8", "replace"))
    syms = subprocess.check_output([nm, path], env=env).decode("utf-8", "replace")
    for line in syms.splitlines():
        parts = line.split()
        if parts and parts[-1] in FORBIDDEN_SYMBOLS:
            raise AssertionError(f"forbidden libc symbol in {path}: {parts[-1]}")


def parse_trace(trace_path):
    text = trace_path.read_text()
    assert "execveat(" not in text, text
    assert not re.search(r"\b(socket|connect|sendto|sendmsg)\(", text), text
    calls = re.findall(r'\bexecve\("([^"\n]+)"', text)
    for call in calls:
        for bad in FORBIDDEN_EXECS:
            assert bad not in call, f"forbidden exec in trace: {call}"
    return calls, text


def assert_stack_exec_same_pid(trace_text, stack_exec, validator, expect_success=True):
    lines = trace_text.splitlines()
    se_idx = None
    se_pid = None
    for idx, line in enumerate(lines):
        m = re.match(r'^(\d+)\s+execve\("([^"\n]+)"', line)
        if m and m.group(2) == stack_exec:
            se_pid = m.group(1)
            se_idx = idx
            break
    assert se_pid is not None, f"missing stack-exec execve in trace:\n{trace_text}"
    prlimits = [
        line for line in lines[se_idx + 1 :]
        if line.startswith(f"{se_pid} ") and "prlimit64(0, RLIMIT_STACK," in line
    ]
    assert prlimits, f"missing prlimit64(RLIMIT_STACK) in PID {se_pid}:\n{trace_text}"
    val_lines = [
        line for line in lines[se_idx + 1 :]
        if line.startswith(f"{se_pid} ") and f'execve("{validator}"' in line
    ]
    assert len(val_lines) == 1, f"expected validator execve in same PID {se_pid}, got {val_lines}"
    if expect_success:
        assert val_lines[0].endswith("= 0"), val_lines[0]
    else:
        assert "= -1 ENOENT" in val_lines[0], val_lines[0]
    return se_pid, prlimits


def run_case(name, root, stage_run, args, env, strace, trace_dir=None, incumbent=None):
    work = root / name
    work.mkdir(mode=0o700)
    if incumbent:
        for fname, content in incumbent.items():
            (work / fname).write_bytes(content)
    trace = (trace_dir or root) / f"{name}.trace"
    cmd = [
        strace,
        "-f",
        "-qq",
        "--kill-on-exit",
        "-s",
        "200",
        "-e",
        "trace=execve,execveat,prlimit64,%network",
        "-o",
        str(trace),
        stage_run,
        *args,
    ]
    result = subprocess.run(cmd, cwd=work, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=240)
    calls, trace_text = parse_trace(trace)
    return work, result, calls, trace_text, trace


def main():
    argv = sys.argv[1:]
    stack_exec = None
    if "--stack-exec" in argv:
        idx = argv.index("--stack-exec")
        assert idx + 1 < len(argv) and os.path.isabs(argv[idx + 1]), "expected --stack-exec /abs/stack-exec"
        stack_exec = argv[idx + 1]
        argv = argv[:idx] + argv[idx + 2 :]
    if len(argv) not in (15, 16) or not all(os.path.isabs(p) for p in argv[:15]):
        raise SystemExit(
            "usage: test-stage-run.py /abs/stage-run /abs/builtins.ast "
            "/abs/valid.prepared.mir3 /abs/false.prepared.mir3 "
            "/abs/finish-valid-dir /abs/finish-false-dir "
            "/abs/E0 /abs/verify-intake /abs/proof-batch /abs/validator /abs/erase-intake /abs/E1 /abs/seed-verify "
            "/abs/runtime.ll /abs/tersus_entry.ll [/abs/trace-out-dir] [--stack-exec /abs/stack-exec]"
        )

    (
        stage_run,
        builtins,
        valid_mir,
        false_mir,
        finish_valid_dir,
        finish_false_dir,
        e0_exe,
        verify_exe,
        proof_batch,
        validator,
        erase_intake,
        emitter,
        seed_verify,
        runtime_ll,
        entry_ll,
    ) = argv[:15]
    trace_dir = Path(argv[15]) if len(argv) == 16 else None
    if trace_dir is not None:
        trace_dir.mkdir(parents=True, exist_ok=True)

    strace = shutil.which("strace")
    readelf = shutil.which("readelf")
    nm = shutil.which("nm")
    clang = "/usr/bin/clang"
    assert strace and readelf and nm and os.path.exists(clang), "requires strace, readelf, nm, /usr/bin/clang"

    rt_sha = hashlib.sha256(Path(runtime_ll).read_bytes()).hexdigest()
    shim_sha = hashlib.sha256(Path(entry_ll).read_bytes()).hexdigest()
    wrong_rt_sha = ("0" if rt_sha[0] != "0" else "1") + rt_sha[1:]

    fv_geo = str(Path(finish_valid_dir) / "app::geo.finished.mir3")
    fv_app = str(Path(finish_valid_dir) / "app.finished.mir3")
    ff_geo = str(Path(finish_false_dir) / "app::geo.finished.mir3")
    ff_app = str(Path(finish_false_dir) / "app.finished.mir3")

    with tempfile.TemporaryDirectory(prefix="tersus-stage-run-link-test-") as tmp:
        root = Path(tmp)
        home = root / "home"
        tmpdir = root / "tmp"
        home.mkdir(mode=0o700)
        tmpdir.mkdir(mode=0o700)
        env = {"PATH": "/nonexistent", "HOME": str(home), "TMPDIR": str(tmpdir), "LC_ALL": "C"}

        audit_freestanding_elf(stage_run, readelf, nm, env)
        audit_freestanding_elf(verify_exe, readelf, nm, env)
        print(
            f"PASS audit-tools: stage-run={hashlib.sha256(Path(stage_run).read_bytes()).hexdigest()} "
            f"verify-intake={hashlib.sha256(Path(verify_exe).read_bytes()).hexdigest()}"
        )

        post_tools = [proof_batch, validator, erase_intake, emitter, seed_verify]
        link_tools = [e0_exe, verify_exe, *post_tools]

        # 1. --link-units import-valid
        link_valid_args = [
            "--link-units",
            "app", "geo", fv_geo,
            "app", "-", fv_app,
            builtins, *link_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang,
        ]
        work, res, calls, _, _ = run_case("link-import-valid", root, stage_run, link_valid_args, env, strace, trace_dir)
        assert (res.returncode, res.stdout, res.stderr) == (0, b"", b""), res
        expected_prefix = [stage_run, e0_exe, verify_exe, proof_batch, validator, erase_intake, emitter, seed_verify, clang, clang, clang, clang]
        assert calls[:-1] == expected_prefix and Path(calls[-1]).name in ("ld", "ld.bfd", "ld.lld", "ld.gold"), calls
        files = sorted(p.name for p in work.iterdir())
        assert files == ["linked.mir3", "program.ll", "seed.elf"], files
        linked_bytes = (work / "linked.mir3").read_bytes()
        linked_sha = hashlib.sha256(linked_bytes).hexdigest()
        assert len(linked_bytes) == EXPECTED_LINKED_BYTES and linked_sha == EXPECTED_LINKED_SHA256, (len(linked_bytes), linked_sha)
        ir_bytes = (work / "program.ll").read_bytes()
        ir_sha = hashlib.sha256(ir_bytes).hexdigest()
        assert len(ir_bytes) == EXPECTED_IR_BYTES and ir_sha == EXPECTED_IR_SHA256, (len(ir_bytes), ir_sha)
        elf_path = work / "seed.elf"
        audit_freestanding_elf(str(elf_path), readelf, nm, env)
        elf_sha = hashlib.sha256(elf_path.read_bytes()).hexdigest()
        run_res = subprocess.run([str(elf_path)], env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
        assert (run_res.returncode, run_res.stdout, run_res.stderr) == (0, b"5\n", b""), run_res
        print(
            f"PASS link-import-valid: linked={len(linked_bytes)}B sha={linked_sha} "
            f"ir={len(ir_bytes)}B sha={ir_sha} elf_sha={elf_sha} execs={len(calls)} out=5"
        )

        # 2. --link-units import-false (links + passes verify-mir3, stops right after validator)
        link_false_args = [
            "--link-units",
            "app", "geo", ff_geo,
            "app", "-", ff_app,
            builtins, *link_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang,
        ]
        work, res, calls, _, _ = run_case("link-import-false", root, stage_run, link_false_args, env, strace, trace_dir)
        assert res.returncode == 3 and res.stdout == b"" and res.stderr == b"1 0 2 1\n0\n", res
        assert calls == [stage_run, e0_exe, verify_exe, proof_batch, validator], calls
        assert list(work.iterdir()) == [], list(work.iterdir())
        print(f"PASS link-import-false: exit={res.returncode} verdict=1 0 2 1 / 0 execs={len(calls)} no seed.elf")

        # 3. --link-units malformed CFG unit (goto 999 -> stops right after verify-mir3)
        bad_cfg = root / "app.bad-cfg.mir3"
        orig_app = Path(fv_app).read_text()
        target_line = 'call const fn "app$geo$geo$bump" 1 const int 4 0 1'
        assert target_line in orig_app
        bad_cfg.write_text(orig_app.replace(target_line, "goto 999", 1))
        bad_cfg_args = [
            "--link-units",
            "app", "geo", fv_geo,
            "app", "-", str(bad_cfg),
            builtins, *link_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang,
        ]
        work, res, calls, _, _ = run_case("link-malformed-cfg", root, stage_run, bad_cfg_args, env, strace, trace_dir)
        assert res.returncode == 5 and res.stdout == b"" and b"jumps to bb999, which is not there" in res.stderr, res
        assert calls == [stage_run, e0_exe, verify_exe], calls
        assert list(work.iterdir()) == [], list(work.iterdir())
        print(f"PASS link-malformed-cfg: exit={res.returncode} execs={len(calls)} stopped right after verify-mir3")

        # 4. --link-units truncated link input (stops right after E0)
        trunc_geo = root / "app::geo.truncated.mir3"
        trunc_geo.write_bytes(Path(fv_geo).read_bytes()[:400])
        trunc_args = [
            "--link-units",
            "app", "geo", str(trunc_geo),
            "app", "-", fv_app,
            builtins, *link_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang,
        ]
        work, res, calls, _, _ = run_case("link-truncated", root, stage_run, trunc_args, env, strace, trace_dir)
        assert res.returncode == 4 and res.stdout == b"" and (
            b"unreadable MIR3" in res.stderr or b"not unit data" in res.stderr
        ), res
        assert calls == [stage_run, e0_exe], calls
        assert list(work.iterdir()) == [], list(work.iterdir())
        print(f"PASS link-truncated: exit={res.returncode} execs={len(calls)} stopped right after E0")

        # 5. --link-units incumbent linked.mir3 collision
        work, res, calls, _, _ = run_case(
            "link-incumbent-linked", root, stage_run, link_valid_args, env, strace, trace_dir,
            incumbent={"linked.mir3": b"incumbent-linked"},
        )
        assert res.returncode == 2 and res.stdout == b"", res
        assert calls == [stage_run], calls
        assert sorted(p.name for p in work.iterdir()) == ["linked.mir3"], list(work.iterdir())
        assert (work / "linked.mir3").read_bytes() == b"incumbent-linked"
        print(f"PASS link-incumbent-linked: exit={res.returncode} incumbent preserved, E0 never ran")

        # 6. Prepared-MIR mode regression: import-valid + import-false + wrong runtime digest + missing builtins
        prep_valid_args = [builtins, valid_mir, *post_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang]
        work, res, calls, _, _ = run_case("prepared-import-valid", root, stage_run, prep_valid_args, env, strace, trace_dir)
        assert (res.returncode, res.stdout, res.stderr) == (0, b"", b""), res
        assert calls[:-1] == [stage_run, proof_batch, validator, erase_intake, emitter, seed_verify, clang, clang, clang, clang], calls
        assert sorted(p.name for p in work.iterdir()) == ["program.ll", "seed.elf"]
        assert hashlib.sha256((work / "program.ll").read_bytes()).hexdigest() == EXPECTED_IR_SHA256
        run_res = subprocess.run([str(work / "seed.elf")], env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
        assert (run_res.returncode, run_res.stdout, run_res.stderr) == (0, b"5\n", b""), run_res
        print(f"PASS prepared-import-valid: execs={len(calls)} out=5")

        prep_false_args = [builtins, false_mir, *post_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang]
        work, res, calls, _, _ = run_case("prepared-import-false", root, stage_run, prep_false_args, env, strace, trace_dir)
        assert res.returncode == 3 and res.stdout == b"" and res.stderr == b"1 0 2 1\n0\n", res
        assert calls == [stage_run, proof_batch, validator], calls
        assert list(work.iterdir()) == []
        print(f"PASS prepared-import-false: exit={res.returncode} execs={len(calls)}")

        prep_bad_rt = [builtins, valid_mir, *post_tools, wrong_rt_sha, runtime_ll, shim_sha, entry_ll, clang]
        work, res, calls, _, _ = run_case("prepared-wrong-runtime", root, stage_run, prep_bad_rt, env, strace, trace_dir)
        assert res.returncode == 1 and calls == [stage_run, proof_batch, validator, erase_intake, emitter, seed_verify], (res, calls)
        assert list(work.iterdir()) == []
        print(f"PASS prepared-wrong-runtime: exit={res.returncode} execs={len(calls)}")

        prep_missing = [str(root / "missing.builtins.ast"), valid_mir, *post_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang]
        work, res, calls, _, _ = run_case("prepared-missing-builtins", root, stage_run, prep_missing, env, strace, trace_dir)
        assert res.returncode == 2 and calls == [stage_run] and list(work.iterdir()) == [], (res, calls)
        print(f"PASS prepared-missing-builtins: exit={res.returncode} execs={len(calls)}")

        if stack_exec is not None:
            audit_freestanding_elf(stack_exec, readelf, nm, env)
            se_valid_args = ["--stack-exec", stack_exec, *link_valid_args]
            work, res, calls, trace_text, _ = run_case("stack-exec-link-valid", root, stage_run, se_valid_args, env, strace, trace_dir)
            assert (res.returncode, res.stdout, res.stderr) == (0, b"", b""), res
            expected_se = [stage_run, e0_exe, verify_exe, proof_batch, stack_exec, validator, erase_intake, emitter, seed_verify, clang, clang, clang, clang]
            assert calls[:-1] == expected_se and Path(calls[-1]).name in ("ld", "ld.bfd", "ld.lld", "ld.gold"), calls
            pid, prlimits = assert_stack_exec_same_pid(trace_text, stack_exec, validator, expect_success=True)
            assert sorted(p.name for p in work.iterdir()) == ["linked.mir3", "program.ll", "seed.elf"]
            assert hashlib.sha256((work / "linked.mir3").read_bytes()).hexdigest() == EXPECTED_LINKED_SHA256
            assert hashlib.sha256((work / "program.ll").read_bytes()).hexdigest() == EXPECTED_IR_SHA256
            audit_freestanding_elf(str(work / "seed.elf"), readelf, nm, env)
            run_res = subprocess.run([str(work / "seed.elf")], env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
            assert (run_res.returncode, run_res.stdout, run_res.stderr) == (0, b"5\n", b""), run_res
            print(f"PASS stack-exec-link-valid: pid={pid} prlimit64={len(prlimits)} execs={len(calls)} out=5")

            se_false_args = ["--stack-exec", stack_exec, *link_false_args]
            work, res, calls, trace_text, _ = run_case("stack-exec-link-false", root, stage_run, se_false_args, env, strace, trace_dir)
            assert res.returncode == 3 and res.stdout == b"" and res.stderr == b"1 0 2 1\n0\n", res
            assert calls == [stage_run, e0_exe, verify_exe, proof_batch, stack_exec, validator], calls
            pid, prlimits = assert_stack_exec_same_pid(trace_text, stack_exec, validator, expect_success=True)
            assert list(work.iterdir()) == [], list(work.iterdir())
            print(f"PASS stack-exec-link-false: pid={pid} prlimit64={len(prlimits)} exit=3 execs={len(calls)} no seed.elf")

            missing_val = "/nonexistent/missing-validator"
            se_missing_tools = [e0_exe, verify_exe, proof_batch, missing_val, erase_intake, emitter, seed_verify]
            se_missing_args = [
                "--stack-exec", stack_exec, "--link-units",
                "app", "geo", fv_geo,
                "app", "-", fv_app,
                builtins, *se_missing_tools, rt_sha, runtime_ll, shim_sha, entry_ll, clang,
            ]
            work, res, calls, trace_text, _ = run_case("stack-exec-missing-validator", root, stage_run, se_missing_args, env, strace, trace_dir)
            assert res.returncode == 127 and res.stdout == b"", res
            assert calls == [stage_run, e0_exe, verify_exe, proof_batch, stack_exec, missing_val], calls
            pid, prlimits = assert_stack_exec_same_pid(trace_text, stack_exec, missing_val, expect_success=False)
            assert list(work.iterdir()) == [], list(work.iterdir())
            print(f"PASS stack-exec-missing-validator: pid={pid} prlimit64={len(prlimits)} exit=127 execs={len(calls)} no seed.elf")


if __name__ == "__main__":
    main()
