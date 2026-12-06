#!/usr/bin/env python3
"""Offline traced verification harness for dev/component-rebuild/component-rebuild.tersus.

Runs outside the traced compilation to:
  1. Independently ELF-audit all declared starting tools and build a SHA-256 manifest.
  2. Run gen1 offline under `unshare -Urn` + `PATH=/nonexistent` + `strace -f` on unmodified
     `dev/stack-exec/stack-exec.tersus` + `lib/std`, verify zero forbidden execs/network,
     independently ELF-audit gen1/seed.elf BEFORE execution, compare LLVM+ELF bytes against
     the recorded host reference, and run `dev/stack-exec/test.py` privately.
  3. Substitute ONLY audited gen1/seed.elf for `stack-exec` in a fresh manifest & output dir,
     re-run offline under `unshare -Urn` + `PATH=/nonexistent` + `strace -f`, audit gen2/seed.elf,
     verify gen2 LLVM+ELF == gen1 == host, and verify gen1/seed.elf executed native-snapshot and
     certified validator via prlimit64 + same-PID execve.
  4. Run negative controls under full strace:
     - false proof obligation -> exit 3 on the exact refusal chain, no later E0 and zero
       split-backend/erase/emit/seed-verify/clang execs, no program.ll or seed.elf.
     - manifest digest tamper -> exit 9, zero child execs.
     - incumbent intermediate -> exit 8, the incumbent left byte-identical, and every file this
       run created (including partial checked-N.mir3 units) removed.
     - incumbent seed.elf -> exit 8, incumbent seed.elf left byte-identical, all run-owned files removed.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

FORBIDDEN_EXECS = ("ghc", "python", "/bin/sh", "/usr/bin/sh", "bash", "sha256sum", "curl", "tersus-exe")
# The private link runs /usr/bin/clang, which drives its own assembler/linker.
LINK_TAIL_PREFIXES = ("clang", "ld", "lld")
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


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def audit_freestanding_elf(path, readelf, nm, env):
    elf = subprocess.check_output([readelf, "-W", "-l", "-d", str(path)], env=env)
    assert b"INTERP" not in elf and b"(NEEDED)" not in elf, (path, elf.decode("utf-8", "replace"))
    undef = subprocess.check_output([nm, "-u", str(path)], env=env)
    assert undef == b"", (path, undef.decode("utf-8", "replace"))
    syms = subprocess.check_output([nm, str(path)], env=env).decode("utf-8", "replace")
    for line in syms.splitlines():
        parts = line.split()
        if parts and parts[-1] in FORBIDDEN_SYMBOLS:
            raise AssertionError(f"forbidden libc symbol in {path}: {parts[-1]}")


def parse_trace(trace_path):
    text = Path(trace_path).read_text()
    assert "execveat(" not in text, trace_path
    assert not re.search(r"\b(socket|connect|sendto|sendmsg)\(", text), trace_path
    calls = re.findall(r'\bexecve\("([^"\n]+)"', text)
    for call in calls:
        for bad in FORBIDDEN_EXECS:
            assert bad not in call, f"forbidden exec in trace {trace_path}: {call}"
    return calls, text


def assert_stack_exec_same_pid(trace_text, stack_exec, target):
    lines = trace_text.splitlines()
    for idx, line in enumerate(lines):
        m = re.match(r'^(\d+)\s+execve\("([^"\n]+)",\s*\["[^"]*",\s*"([^"\n]+)"', line)
        if m and m.group(2) == str(stack_exec) and m.group(3) == str(target):
            pid = m.group(1)
            prlimits = [
                l for l in lines[idx + 1 :]
                if l.startswith(f"{pid} ") and "prlimit64(0, RLIMIT_STACK," in l
            ]
            assert len(prlimits) >= 2 and any("RLIM64_INFINITY" in l and ", NULL)" in l for l in prlimits), (pid, prlimits)
            execs = [
                l for l in lines[idx + 1 :]
                if l.startswith(f"{pid} ") and f'execve("{target}"' in l and l.endswith("= 0")
            ]
            assert len(execs) == 1, (pid, target, execs)
            return pid, len(prlimits)
    raise AssertionError(f"missing stack-exec ({stack_exec}) -> {target} same-PID chain in trace")


def expected_chain(driver, tools_dir, stack_exec, units):
    """The exec chain component-rebuild must drive on a no-storage standalone build up to the private link."""
    def tool(name):
        return str(tools_dir / name)

    chain = [str(driver), str(stack_exec), tool("native-snapshot"), tool("ownership-handoff")]
    chain += [tool("E0")] * units                                  # per-unit finish-lowered
    chain += [tool("E0"), tool("link-receipt"), tool("E0")]        # link, receipt, check-spawns
    chain += [tool("proof-gate"), tool("E0"), tool("proof-gate")]         # proof-prep, encode, pack
    chain += [str(stack_exec), tool("validator"), tool("proof-gate")]     # certified verdict, check
    chain += [tool("split-backend")]                                      # split-without-generic
    chain += [tool("split-backend"), tool("E0"), tool("split-backend"), tool("E0")]  # erase-prep, erase, merge, prune
    chain += [tool("split-backend"), tool("E0")]                          # prepare-storage-input, prune
    chain += [tool("split-backend"), tool("E0"), tool("split-backend")]   # ownership-prep, ownership, restore
    chain += [tool("split-backend"), tool("E0"), tool("E0"), tool("split-backend"), tool("E0")]  # verify, final prune, emit
    chain += [tool("seed-verify")]
    return chain


def assert_exec_chain(label, calls, expected, link_tail):
    """`calls` must begin with exactly `expected`; only the private linker may follow."""
    assert calls[: len(expected)] == expected, (label, calls[: len(expected)], expected)
    tail = calls[len(expected):]
    if not link_tail:
        assert tail == [], (label, "unexpected execs after the expected chain", tail)
        return
    for call in tail:
        assert os.path.basename(call).startswith(LINK_TAIL_PREFIXES), (
            f"{label}: unexpected exec after the private link: {call}"
        )


def write_manifest(dest, entries):
    lines = []
    for key, path in entries:
        if key == "clang":
            lines.append(f"clang - {path}\n")
        else:
            lines.append(f"{key} {sha256_file(path)} {path}\n")
    Path(dest).write_text("".join(lines))


def run_traced(driver, manifest, entry_dir, entry_name, std_root, work_dir, trace_path, home_dir, seed_files=None, *, package=False):
    if work_dir.exists():
        shutil.rmtree(work_dir)
    work_dir.mkdir(parents=True, mode=0o700)
    for name, body in (seed_files or {}).items():
        (work_dir / name).write_bytes(body)
    cmd = [
        "/usr/bin/unshare", "-Urn",
        "/usr/bin/env", "-i", "PATH=/nonexistent", f"HOME={home_dir}", f"TMPDIR={work_dir}", "LC_ALL=C",
        "/usr/bin/strace", "--seccomp-bpf", "--kill-on-exit", "-qq", "-f", "-s", "200",
        "-e", "trace=execve,execveat,prlimit64,%network",
        "-o", str(trace_path),
        str(driver), str(manifest), str(entry_dir), entry_name, str(std_root),
    ]
    if package:
        cmd.append("--pkg")
    res = subprocess.run(cmd, cwd=work_dir, stdin=subprocess.DEVNULL, capture_output=True, timeout=600)
    calls, text = parse_trace(trace_path)
    return res, calls, text


def main():
    if len(sys.argv) != 8:
        raise SystemExit(
            "usage: test-component-rebuild.py /abs/component-rebuild /abs/repo/tersus "
            "/abs/tools-dir /abs/in-dir /abs/runs-dir /abs/traces-dir /abs/home-dir"
        )
    driver, tersus_dir, tools_dir, in_dir, runs_dir, traces_dir, home_dir = [Path(a) for a in sys.argv[1:8]]
    readelf = "/usr/bin/readelf"
    nm = "/usr/bin/nm"
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}

    # Independently audit component-rebuild and all starting tool ELFs
    tool_names = [
        "native-snapshot", "ownership-handoff", "E0", "link-receipt",
        "proof-gate", "stack-exec", "validator", "split-backend", "seed-verify",
    ]
    audit_freestanding_elf(driver, readelf, nm, env)
    for t in tool_names:
        audit_freestanding_elf(tools_dir / t, readelf, nm, env)
    print(f"PASS: independently ELF-audited component-rebuild + all {len(tool_names)} declared starting tools")

    def base_entries(stack_exec_path):
        return [
            ("builtins", in_dir / "builtins.ast"),
            ("native-snapshot", tools_dir / "native-snapshot"),
            ("ownership-handoff", tools_dir / "ownership-handoff"),
            ("E0", tools_dir / "E0"),
            ("link-receipt", tools_dir / "link-receipt"),
            ("proof-gate", tools_dir / "proof-gate"),
            ("stack-exec", stack_exec_path),
            ("validator", tools_dir / "validator"),
            ("split-backend", tools_dir / "split-backend"),
            ("seed-verify", tools_dir / "seed-verify"),
            ("runtime-ll", in_dir / "runtime.ll"),
            ("checked-shim-ll", in_dir / "tersus_entry_checked.ll"),
            ("clang", Path("/usr/bin/clang")),
        ]

    entry_dir = tersus_dir / "dev" / "stack-exec"
    std_root = tersus_dir / "lib" / "std"

    # Host-built stack-exec is the ELF reference for this run.
    host_elf_bytes = (tools_dir / "stack-exec").read_bytes()
    host_elf_sha = hashlib.sha256(host_elf_bytes).hexdigest()

    # 1. Generation 1 offline traced rebuild
    m1 = runs_dir / "manifest-gen1.txt"
    write_manifest(m1, base_entries(tools_dir / "stack-exec"))
    gen1_dir = runs_dir / "gen1"
    gen1_trace = traces_dir / "gen1-full.trace"
    res1, calls1, text1 = run_traced(driver, m1, entry_dir, "stack-exec.tersus", std_root, gen1_dir, gen1_trace, home_dir)
    assert (res1.returncode, res1.stdout, res1.stderr) == (0, b"", b""), (res1.returncode, res1.stdout[:200], res1.stderr[:400])
    assert sorted(p.name for p in gen1_dir.iterdir()) == ["program.ll", "seed.elf"], list(gen1_dir.iterdir())
    assert_exec_chain("gen1", calls1, expected_chain(driver, tools_dir, tools_dir / "stack-exec", 3), link_tail=True)
    gen1_ir = (gen1_dir / "program.ll").read_bytes()
    gen1_elf = gen1_dir / "seed.elf"
    # Audit BEFORE executing candidate!
    audit_freestanding_elf(gen1_elf, readelf, nm, env)
    cap_pid1, _ = assert_stack_exec_same_pid(text1, tools_dir / "stack-exec", tools_dir / "native-snapshot")
    val_pid1, _ = assert_stack_exec_same_pid(text1, tools_dir / "stack-exec", tools_dir / "validator")
    assert gen1_elf.read_bytes() == host_elf_bytes, (sha256_file(gen1_elf), host_elf_sha)
    print(
        f"PASS gen1 offline traced rebuild: execs={len(calls1)} (expected ordered chain) "
        f"cap_pid={cap_pid1} val_pid={val_pid1} "
        f"ir={len(gen1_ir)}B(sha={hashlib.sha256(gen1_ir).hexdigest()}) "
        f"elf={len(host_elf_bytes)}B(sha={sha256_file(gen1_elf)} == host-built stack-exec ELF)"
    )

    # 2. Behavioral test on audited gen1 candidate
    beh = subprocess.run(
        ["/usr/bin/python3", str(tersus_dir / "dev" / "stack-exec" / "test.py"), str(gen1_elf)],
        cwd=tersus_dir, capture_output=True, text=True, timeout=60,
    )
    assert beh.returncode == 0, (beh.returncode, beh.stdout, beh.stderr)
    print(f"PASS gen1 behavioral test dev/stack-exec/test.py ({len(beh.stdout.splitlines())} lines)")

    # 3. Generation 2 self-substitution: replace ONLY stack-exec with audited gen1/seed.elf in a fresh output dir
    m2 = runs_dir / "manifest-gen2.txt"
    write_manifest(m2, base_entries(gen1_elf))
    gen2_dir = runs_dir / "gen2"
    gen2_trace = traces_dir / "gen2-self-sub-full.trace"
    res2, calls2, text2 = run_traced(driver, m2, entry_dir, "stack-exec.tersus", std_root, gen2_dir, gen2_trace, home_dir)
    assert (res2.returncode, res2.stdout, res2.stderr) == (0, b"", b""), (res2.returncode, res2.stdout[:200], res2.stderr[:400])
    assert sorted(p.name for p in gen2_dir.iterdir()) == ["program.ll", "seed.elf"], list(gen2_dir.iterdir())
    assert_exec_chain("gen2", calls2, expected_chain(driver, tools_dir, gen1_elf, 3), link_tail=True)
    gen2_ir = (gen2_dir / "program.ll").read_bytes()
    gen2_elf = gen2_dir / "seed.elf"
    audit_freestanding_elf(gen2_elf, readelf, nm, env)
    cap_pid2, _ = assert_stack_exec_same_pid(text2, gen1_elf, tools_dir / "native-snapshot")
    val_pid2, _ = assert_stack_exec_same_pid(text2, gen1_elf, tools_dir / "validator")
    assert gen2_ir == gen1_ir, "gen2 IR != gen1 IR"
    assert gen2_elf.read_bytes() == gen1_elf.read_bytes() == host_elf_bytes, "gen2 ELF != gen1/host-built ELF"
    print(
        f"PASS gen2 self-substitution offline traced rebuild: execs={len(calls2)} (expected ordered chain) "
        f"gen1-stack-exec launched cap_pid={cap_pid2} and val_pid={val_pid2}, "
        f"gen2==gen1 (IR={len(gen2_ir)}B) and gen2==gen1==host-built ELF ({len(host_elf_bytes)}B)"
    )

    storage_src = Path(__file__).resolve().parent / "fixtures" / "storagecase"
    storage_dir = runs_dir / "storage"
    storage_res, storage_calls, _ = run_traced(
        driver, m1, storage_src, "main.tersus", std_root, storage_dir,
        traces_dir / "storage-full.trace", home_dir, package=True,
    )
    assert (storage_res.returncode, storage_res.stdout, storage_res.stderr) == (0, b"", b""), storage_res
    assert sorted(p.name for p in storage_dir.iterdir()) == ["program.ll", "seed.elf"]
    audit_freestanding_elf(storage_dir / "seed.elf", readelf, nm, env)
    names = [Path(call).name for call in storage_calls]
    receipts = [i for i, name in enumerate(names) if name == "link-receipt"]
    assert len(receipts) == 2, names
    storage_link = receipts[1]
    assert names[storage_link - 4:storage_link + 3] == [
        "split-backend", "E0", "split-backend", "E0", "link-receipt", "E0", "split-backend",
    ], names
    assert names.count("validator") == 2, names
    print(f"PASS storage package: both proof gates and checked List storage link (execs={len(names)})")

    # 4. Control A: False proof obligation stops at certified verdict (exit 3), zero backend/erase/emit/clang execs
    false_src_dir = runs_dir / "false-src"
    if false_src_dir.exists():
        shutil.rmtree(false_src_dir)
    false_src_dir.mkdir(parents=True, mode=0o700)
    (false_src_dir / "bad.tersus").write_text(
        "proof bad(x) [{ affirm x >= 0; }] [{ }] { affirm x + 1 < x; };\nreturn 0;\n"
    )
    false_dir = runs_dir / "false-proof"
    false_trace = traces_dir / "false-proof-full.trace"
    res_f, calls_f, _ = run_traced(driver, m2, false_src_dir, "bad.tersus", std_root, false_dir, false_trace, home_dir)
    assert res_f.returncode == 3 and res_f.stdout == b"" and b"certified validator refused obligation" in res_f.stderr, res_f
    false_units = 1
    refusal_chain = expected_chain(driver, tools_dir, gen1_elf, false_units)[: 4 + false_units + 3 + 6]
    assert_exec_chain("false-proof", calls_f, refusal_chain, link_tail=False)
    verdict_idx = calls_f.index(str(tools_dir / "validator"))
    assert str(tools_dir / "E0") not in calls_f[verdict_idx:], (
        f"E0 re-entered after the certified verdict: {calls_f[verdict_idx:]}"
    )
    for c in calls_f:
        base = Path(c).name
        assert base not in ("split-backend", "seed-verify", "clang"), f"backend launched on false proof: {c}"
    assert list(false_dir.iterdir()) == [], list(false_dir.iterdir())
    print(
        f"PASS control false-proof: exit=3 execs={len(calls_f)} exact refusal chain, no later E0, "
        "zero split-backend/seed-verify/clang, no program.ll/seed.elf"
    )

    # 5. Control B: Tampered manifest digest refused before ANY child exec (exit 9)
    m_bad = runs_dir / "manifest-tampered.txt"
    bad_text = m1.read_text().replace(sha256_file(tools_dir / "validator"), "0" * 64, 1)
    m_bad.write_text(bad_text)
    bad_dir = runs_dir / "manifest-tampered"
    bad_trace = traces_dir / "manifest-tampered.trace"
    res_b, calls_b, _ = run_traced(driver, m_bad, entry_dir, "stack-exec.tersus", std_root, bad_dir, bad_trace, home_dir)
    assert res_b.returncode == 9 and b"digest mismatch for validator" in res_b.stderr, res_b
    assert calls_b == [str(driver)], calls_b
    assert list(bad_dir.iterdir()) == [], list(bad_dir.iterdir())
    print(f"PASS control manifest-tamper: exit=9 execs={len(calls_b)} (zero child execs)")

    # 6. Control C: an incumbent intermediate refuses the run, survives byte-identical, and every
    #    file this run created (including the partial checked-0.mir3 unit) is removed.
    incumbent = b"incumbent bytes, not a checked unit\n"
    inc_dir = runs_dir / "incumbent-unit"
    inc_trace = traces_dir / "incumbent-unit.trace"
    res_i, calls_i, _ = run_traced(
        driver, m1, entry_dir, "stack-exec.tersus", std_root, inc_dir, inc_trace, home_dir,
        seed_files={"checked-1.mir3": incumbent},
    )
    assert res_i.returncode == 8 and res_i.stdout == b"" and res_i.stderr == b"", (
        res_i.returncode, res_i.stdout[:200], res_i.stderr[:400]
    )
    assert (inc_dir / "checked-1.mir3").read_bytes() == incumbent, "incumbent intermediate was rewritten"
    assert sorted(p.name for p in inc_dir.iterdir()) == ["checked-1.mir3"], list(inc_dir.iterdir())
    print(
        f"PASS control incumbent unit: exit=8 execs={len(calls_i)} incumbent byte-identical and kept, "
        "this run's partial units and intermediates removed"
    )

    # 7. Control D: pre-existing seed.elf refuses the link, survives byte-identical, and all run-owned files are removed.
    inc_elf = b"incumbent seed.elf bytes\n"
    inc_elf_dir = runs_dir / "incumbent-elf"
    inc_elf_trace = traces_dir / "incumbent-elf.trace"
    res_e, calls_e, _ = run_traced(
        driver, m1, entry_dir, "stack-exec.tersus", std_root, inc_elf_dir, inc_elf_trace, home_dir,
        seed_files={"seed.elf": inc_elf},
    )
    assert res_e.returncode == 8 and res_e.stdout == b"" and res_e.stderr == b"", (
        res_e.returncode, res_e.stdout[:200], res_e.stderr[:400]
    )
    assert (inc_elf_dir / "seed.elf").read_bytes() == inc_elf, "incumbent seed.elf was rewritten"
    assert sorted(p.name for p in inc_elf_dir.iterdir()) == ["seed.elf"], list(inc_elf_dir.iterdir())
    print(
        f"PASS control incumbent seed.elf: exit=8 execs={len(calls_e)} incumbent byte-identical and kept, "
        "all run-owned files (including program.ll) removed"
    )

    # 7b. Control D2: a pre-existing dangling symlink at seed.elf is also refused (exit 8) and never unlinked.
    inc_sym_dir = runs_dir / "incumbent-elf-symlink"
    if inc_sym_dir.exists():
        shutil.rmtree(inc_sym_dir)
    inc_sym_dir.mkdir(parents=True, mode=0o700)
    os.symlink("nonexistent-incumbent-target", inc_sym_dir / "seed.elf")
    inc_sym_trace = traces_dir / "incumbent-elf-symlink.trace"
    cmd_sym = [
        "/usr/bin/unshare", "-Urn",
        "/usr/bin/env", "-i", "PATH=/nonexistent", f"HOME={home_dir}", f"TMPDIR={inc_sym_dir}", "LC_ALL=C",
        "/usr/bin/strace", "--seccomp-bpf", "--kill-on-exit", "-qq", "-f", "-s", "200",
        "-e", "trace=execve,execveat,prlimit64,%network",
        "-o", str(inc_sym_trace),
        str(driver), str(m1), str(entry_dir), "stack-exec.tersus", str(std_root),
    ]
    res_s = subprocess.run(cmd_sym, cwd=inc_sym_dir, stdin=subprocess.DEVNULL, capture_output=True, timeout=600)
    calls_s, _ = parse_trace(inc_sym_trace)
    assert res_s.returncode == 8 and res_s.stdout == b"" and res_s.stderr == b"", (res_s.returncode, res_s.stderr[:200])
    assert os.path.islink(inc_sym_dir / "seed.elf") and os.readlink(inc_sym_dir / "seed.elf") == "nonexistent-incumbent-target"
    assert sorted(p.name for p in inc_sym_dir.iterdir()) == ["seed.elf"], list(inc_sym_dir.iterdir())
    print(f"PASS control incumbent dangling symlink seed.elf: exit=8 execs={len(calls_s)} symlink kept, run-owned files removed")

    # 8. Controls E1 & E2: late-link refusal cleanup using isolated C test doubles for seed-verify.
    #    When the child produces seed.elf itself and component-rebuild subsequently rejects the link
    #    (unexpected stderr on a valid ELF header, or non-ELF bytes with exit 0), both seed.elf and
    #    program.ll must be cleaned up.
    doubles_dir = runs_dir / "link-test-doubles"
    if doubles_dir.exists():
        shutil.rmtree(doubles_dir)
    doubles_dir.mkdir(parents=True, mode=0o700)

    def build_link_double(name, c_src):
        src_p = doubles_dir / f"{name}.c"
        bin_p = doubles_dir / name
        src_p.write_text(c_src)
        subprocess.run(["/usr/bin/clang", "-O2", "-o", str(bin_p), str(src_p)], check=True)
        return bin_p

    dbl_stderr = build_link_double(
        "double-elf-with-stderr",
        '#include <stdio.h>\n'
        'int main(void) {\n'
        '  FILE *f = fopen("seed.elf", "wb");\n'
        '  if (!f) return 2;\n'
        '  const unsigned char hdr[8] = {0x7f, \'E\', \'L\', \'F\', 2, 1, 1, 0};\n'
        '  fwrite(hdr, 1, sizeof(hdr), f);\n'
        '  fclose(f);\n'
        '  fputs("synthetic late linker stderr\\n", stderr);\n'
        '  return 0;\n'
        '}\n',
    )
    dbl_non_elf = build_link_double(
        "double-non-elf",
        '#include <stdio.h>\n'
        'int main(void) {\n'
        '  FILE *f = fopen("seed.elf", "wb");\n'
        '  if (!f) return 2;\n'
        '  fputs("NOT_AN_ELF_FILE", f);\n'
        '  fclose(f);\n'
        '  return 0;\n'
        '}\n',
    )

    for label, dbl_bin, expect_err in [
        ("late-link-stderr", dbl_stderr, b"synthetic late linker stderr"),
        ("late-link-non-elf", dbl_non_elf, b""),
    ]:
        m_dbl = runs_dir / f"manifest-{label}.txt"
        entries_dbl = [
            (k, dbl_bin if k == "seed-verify" else p)
            for k, p in base_entries(tools_dir / "stack-exec")
        ]
        write_manifest(m_dbl, entries_dbl)
        dbl_dir = runs_dir / label
        dbl_trace = traces_dir / f"{label}.trace"
        res_d, calls_d, _ = run_traced(driver, m_dbl, entry_dir, "stack-exec.tersus", std_root, dbl_dir, dbl_trace, home_dir)
        assert res_d.returncode == 1 and res_d.stdout == b"", (label, res_d.returncode, res_d.stdout[:200], res_d.stderr[:200])
        if expect_err:
            assert expect_err in res_d.stderr, (label, res_d.stderr)
        assert list(dbl_dir.iterdir()) == [], (label, "rejected candidate leaked in workdir", list(dbl_dir.iterdir()))
        print(f"PASS control {label}: exit=1 execs={len(calls_d)} rejected seed.elf and program.ll cleanly removed")


if __name__ == "__main__":
    main()
