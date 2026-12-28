#!/usr/bin/env python3
"""Exercise native build options with the real driver and inspect its objects."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


WRAPPER = r'''import json, os, shutil, subprocess, sys
from pathlib import Path

args = sys.argv[1:]
if os.environ.get("TEST_NO_LLD") and args == ["-fuse-ld=lld", "-Wl,--version"]:
    sys.exit(1)
status = subprocess.call([os.environ["TEST_CLANG"], *args])
if status == 0 and "-c" in args and "-###" not in args:
    obj = Path(args[args.index("-o") + 1])
    if obj.name.startswith(("prog-", "support-")):
        root = Path(os.environ["TEST_LOG"]).parent
        shutil.copyfile(obj, root / obj.name)
        shutil.copyfile(args[-1], root / "staged-ir" / obj.name)
with open(os.environ["TEST_LOG"], "a") as log:
    log.write(json.dumps(args) + "\n")
sys.exit(status)
'''


LARGE_FUNCTIONS = 384  # Keep the fixture above the 2 MiB split threshold after SSA-local emission.
STEPS_PER_FUNCTION = 36


def large_source():
    parts = ["import std::env { argCount };\n"]
    for i in range(LARGE_FUNCTIONS):
        parts.append(f"fn step{i}(a: U64) -> U64 {{\n x = a;\n")
        for j in range(STEPS_PER_FUNCTION):
            parts.append(f" x = (x ^ (x >> 13)) *% {2 * (i * STEPS_PER_FUNCTION + j) + 3}u64;\n")
        parts.append(" return x;\n};\n")
    parts.append("x = intrinsic::bitCastU64(argCount());\n")
    parts.extend(f"x = step{i}(x);\n" for i in range(LARGE_FUNCTIONS))
    parts.append("return intrinsic::bitCastI64(x);\n")
    return "".join(parts)


def checksum_for_arg_count(count):
    for factor in range(3, 2 * (LARGE_FUNCTIONS * STEPS_PER_FUNCTION) + 3, 2):
        count = ((count ^ (count >> 13)) * factor) % (1 << 64)
    signed = count if count < (1 << 63) else count - (1 << 64)
    return f"{signed}\n".encode()


def main():
    tersus = Path(sys.argv[1]).resolve()
    clang = shutil.which(os.environ.get("TERSUS_CLANG", "clang"))
    assert clang, "the test needs Clang and LLD"
    with tempfile.TemporaryDirectory(prefix="tersus-native-options-") as temp:
        root = Path(temp)
        source = root / "small.tersus"
        source.write_text('return 42;\n')
        wrapper = root / "clang"
        wrapper.write_text(f"#!{sys.executable}\n" + WRAPPER)
        wrapper.chmod(0o755)
        log = root / "clang.jsonl"
        staged_ir = root / "staged-ir"
        staged_ir.mkdir()
        env = {**os.environ, "TERSUS_CLANG": str(wrapper), "TEST_CLANG": clang,
               "TEST_LOG": str(log), "TERSUS_PROFILE_BUILD": "0"}
        # Validator certification may itself compile a split module on a cold cache.
        subprocess.run([tersus, "check", source], env=env, capture_output=True, check=True)

        def build(label, *opts, checked=False, ok=True, source=source, argv=(), expected=b"42\n", **extra_env):
            log.write_text("")
            for old in (*root.glob("prog-*"), *root.glob("support-*"), *staged_ir.iterdir()):
                old.unlink()
            out = root / label
            cmd = [str(tersus), "build", str(source), "-o", str(out), *opts]
            if checked:
                cmd.append("--freestanding-checked")
            proc = subprocess.run(cmd, env={**env, **extra_env}, capture_output=True, text=True)
            assert (proc.returncode == 0) == ok, (cmd, proc.returncode, proc.stderr)
            assert out.exists() == ok, (cmd, proc.stderr)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            if ok:
                ran = subprocess.run([out, *argv], capture_output=True, check=True)
                assert ran.stdout == expected, (label, ran.stdout, ran.stderr)
            return out, proc.stderr, [args for args in calls if "-###" not in args]

        base, _, calls = build("default")
        default_compiles = [a for a in calls if "-c" in a and any("/prog-" in x for x in a)]
        assert len(default_compiles) == 1 and "-O2" in default_compiles[0]
        assert not any("-flto=thin" in a for a in calls)
        assert all(p.read_bytes().startswith(b"\x7fELF") for p in root.glob("prog-*"))

        generic, trace, calls = build("generic", "-O3", "--lto=thin", "--target-cpu=generic", "--build-info", checked=True)
        assert "clang version" in trace and "LLD " in trace, trace
        assert '"-triple" "x86_64-' in trace and '"-target-cpu" "x86-64"' in trace, trace
        assert '"target-features"=' in trace and '"--lto-O3"' in trace, trace
        compiles = [a for a in calls if "-c" in a and any("/prog-" in x or "/support-" in x for x in a)]
        assert len(compiles) == 4, compiles  # program, runtime, entry and checked override
        assert all({"-O3", "-flto=thin", "-march=x86-64"}.issubset(a) for a in compiles), compiles
        assert any({"-Wl,--lto-O3", "-Wl,-u,tersus_entry_thunk", "-fuse-ld=lld"}.issubset(a) for a in calls), calls
        assert len(list(root.glob("support-*"))) == 3
        for obj in (*root.glob("prog-*"), *root.glob("support-*")):
            assert obj.read_bytes()[:4] == b"BC\xc0\xde", obj
        elf = subprocess.check_output(["readelf", "-lWs", generic], text=True)
        assert "INTERP" not in elf and re.search(r"\btersus_entry_thunk\b", elf), elf

        def assert_target_attrs(cpu):
            for prefix in ("prog-", "support-"):
                ir = next(staged_ir.glob(f"{prefix}*-0.o.tmp.*")).read_text()
                group = next(line for line in ir.splitlines() if line.startswith("attributes #0 = "))
                assert f'"target-cpu"="{cpu}"' in group and '"target-features"=' in group, group

        def assert_bitcode_target(cpu):
            for prefix in ("prog-", "support-"):
                obj = next(root.glob(f"{prefix}*-0.o.tmp.*"))
                ir = subprocess.check_output(
                    [clang, "-S", "-emit-llvm", "-Wno-override-module", "-x", "ir", obj, "-o", "-"],
                    text=True,
                )
                attrs = [line for line in ir.splitlines() if line.startswith("attributes #")]
                assert any(f'"target-cpu"="{cpu}"' in group and '"target-features"=' in group
                           for group in attrs), attrs

        assert_target_attrs("x86-64")
        assert_bitcode_target("x86-64")
        again, _, _ = build("again", "-O3", "--lto=thin", "--target-cpu=generic", checked=True)
        assert generic.read_bytes() == again.read_bytes(), "generic ThinLTO build was not reproducible"
        _, trace, calls = build("native", "-O3", "--lto=thin", "--target-cpu=native", "--build-info")
        assert any("-march=native" in a and "-flto=thin" in a for a in calls)
        assert '"target-cpu"=' in trace and '"target-features"=' in trace, trace
        build("named-thin", "-O3", "--lto=thin", "--target-cpu=x86-64-v2")
        assert_bitcode_target("x86-64-v2")
        _, trace, calls = build("named-off", "-O3", "--lto=off", "--target-cpu=x86-64-v2", "--build-info")
        assert "tersus: no LTO" in trace and not any("-flto=thin" in a for a in calls), trace
        assert any({"-O3", "-fno-lto", "-march=x86-64-v2", "-c"}.issubset(a) for a in calls)
        assert_target_attrs("x86-64-v2")
        assert all(p.read_bytes().startswith(b"\x7fELF") for p in root.glob("prog-*"))
        _, err, _ = build("unavailable", "--lto=thin", ok=False, TEST_NO_LLD="1")
        assert "refusing to fall back" in err, err
        _, err, _ = build("badcpu", "--target-cpu=not-an-x86-cpu", ok=False)
        assert "could not resolve Clang target" in err and "not-an-x86-cpu" in err, err
        _, err, _ = build("badlto", "--lto=silent", ok=False)
        assert "expected --lto=auto|off|thin" in err, err
        bad_seed = root / "bad-runtime.ll"
        bad_seed.write_text("not the pinned runtime\n")
        _, err, _ = build("bad-seed", "--lto=thin", ok=False, TERSUS_RUNTIME_SEED_FILE=str(bad_seed))
        assert "seed SHA-256 mismatch for runtime" in err, err

        large = root / "large.tersus"
        large.write_text(large_source())
        args = ("one", "two", "three")
        large_run = dict(source=large, argv=args, expected=checksum_for_arg_count(len(args)))
        _, trace, calls = build("large-thin", "-O3", "--lto=thin", "--target-cpu=generic", "--build-info", **large_run)
        split = [a for a in calls if "-c" in a and any("/prog-" in x for x in a)]
        assert len(split) > 1 and all({"-O3", "-flto=thin", "-march=x86-64"}.issubset(a) for a in split), split
        assert all(p.read_bytes()[:4] == b"BC\xc0\xde" for p in root.glob("prog-*"))
        assert '"--lto-O3"' in trace, trace
        _, trace, calls = build("large-auto", "--build-info", **large_run)
        assert "automatic ThinLTO (link optimization: LLD default O2)" in trace, trace
        split = [a for a in calls if "-c" in a and any("/prog-" in x for x in a)]
        assert len(split) > 1 and all({"-O0", "-disable-O0-optnone", "-flto=thin"}.issubset(a) for a in split), split
        assert any({"-fuse-ld=lld", "-flto=thin"}.issubset(a) for a in calls)
        _, trace, calls = build("large-fallback", "--build-info", TEST_NO_LLD="1", **large_run)
        assert "automatic ThinLTO unavailable: no working LLD" in trace, trace
        assert not any("-flto=thin" in a for a in calls)
        assert len(list(root.glob("prog-*"))) > 1
        assert all(p.read_bytes().startswith(b"\x7fELF") for p in root.glob("prog-*"))

        # Output flags don't change the compiler's own cold validator build.
        cold, _, calls = build("cold-off", "--lto=off", TERSUS_CACHE_DIR=str(root / "cold-cache"))
        links = [args for args in calls if "-o" in args and "-c" not in args]
        validator_links = [args for args in links if "-flto=thin" in args and "-fuse-ld=lld" in args]
        assert validator_links and all("-fno-lto" not in a for a in validator_links), links
        app_link, = [args for args in links if args[args.index("-o") + 1].startswith(f"{cold}.tmp.")]
        assert "-fno-lto" in app_link and "-flto=thin" not in app_link, app_link
        assert base.exists()
    print("native build options: OK")


if __name__ == "__main__":
    main()
