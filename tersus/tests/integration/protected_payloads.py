#!/usr/bin/env python3
"""Check protected-payload metadata and the raw task source boundary."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


USE_HANDLES = """\
import app::hidden::model { LocalKey, AtomicKey };
fn inspect(a: &LocalKey, b: &AtomicKey) -> Int { return 42; };
return 0;
"""

DECLARE_HANDLES = """\
@notSend
struct LocalPayload { value: Int };
local_invariant LocalKey(state: Int, ghost payload: LocalPayload) {
    invariant [{ affirm state = 0; }];
};
atomic_invariant AtomicKey(state: Int, ghost payload: LocalPayload) {
    invariant [{ affirm state = 0; }];
    step [{ affirm new = old; }];
};
"""

SPAWN = """\
import std::thread { Thread };
t = Thread::spawn(move fn(self) -> Int => 42);
return t.join();
"""


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_metadata(out):
    for kind, handle in (("local", "LocalKey"), ("atomic", "AtomicKey")):
        owner = f"app$hidden$model${handle}"
        state = owner + "State"
        payload = "app$hidden$model$LocalPayload"
        decl = next((row for row in out.splitlines() if re.match(rf'^def \d+ struct "{re.escape(owner)}" ', row)), "")
        require(f'"${kind}Invariant" str "{state}"' in decl, f"missing linked state identity for {owner}: {decl!r}")
        state_row = next((row for row in out.splitlines() if row.startswith(f'struct "{state}" ')), "")
        require(f'"{payload}"' in state_row, f"missing linked payload type for {state}: {state_row!r}")


def main():
    compiler = Path(sys.argv[1]).resolve()
    repo = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix="tersus-protected-payloads-") as tmp:
        tmp = Path(tmp)
        app = tmp / "app"
        (app / "hidden").mkdir(parents=True)
        (app / "package.tersus").write_text("noPrelude = false;\n")
        (app / "main.tersus").write_text(USE_HANDLES)
        (app / "hidden" / "model.tersus").write_text(DECLARE_HANDLES)
        (tmp / "spawn.tersus").write_text(SPAWN)
        std = tmp / "custom-root" / "std"
        std.parent.mkdir()
        shutil.copytree(repo / "lib" / "std", std)
        thread_file = std / "thread" / "thread.tersus"
        original = thread_file.read_bytes()
        modified = original.replace(b"// Native threads:", b"// Native Threads:", 1)
        require(modified != original and len(modified) == len(original), "audit fixture must change bytes, not length")
        thread_file.write_bytes(modified)
        for mode in ("1", "0"):
            env = dict(os.environ, TERSUS_INPROC_WORKERS=mode)
            env.pop("TERSUS_DUMP_PASS_DIR", None)

            def invoke(*args):
                return subprocess.run([compiler, "--repo-root", repo, "--cache-dir", tmp / "cache", *args],
                                      capture_output=True, text=True, env=env)

            linked = invoke("mir", "--ghost-data", app / "main.tersus")
            require(linked.returncode == 0, f"mode {mode}: linked MIR failed: {linked.stderr}")
            check_metadata(linked.stdout)
            accepted = invoke("check", tmp / "spawn.tersus")
            require(accepted.returncode == 0, f"mode {mode}: typed spawn failed: {accepted.stderr}")
            direct = invoke("check", repo / "lib" / "std" / "thread" / "thread.tersus")
            require(direct.returncode == 0, f"mode {mode}: direct stdlib entry failed: {direct.stderr}")
            for entry in (tmp / "spawn.tersus", std / "thread" / "thread.tersus"):
                refused = invoke("--std-root", std, "check", entry)
                require(refused.returncode != 0 and "raw thread tasks are reserved for the audited std::thread implementation" in refused.stderr,
                        f"mode {mode}: modified task implementation was not refused for {entry.name}: {refused.stderr}")
            print(f"protected payloads: mode {mode} linked state preserved; audited imports and direct entries accepted, modified source refused")


if __name__ == "__main__":
    main()
