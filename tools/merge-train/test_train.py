#!/usr/bin/env python3
"""Offline unit & integration tests for train.py state machine, FIFO queue,
3-slot Track 1 promotion, bundle verification, seed sha256 checks, and message deduplication."""

import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest import mock

# Temp git repos must not run background maintenance, which can make temp-dir cleanup
# fail with "Directory not empty". Append to any GIT_CONFIG_* entries already present.
_n = int(os.environ.get("GIT_CONFIG_COUNT", "0") or 0)
for _key, _value in (("maintenance.auto", "false"), ("gc.auto", "0")):
    os.environ[f"GIT_CONFIG_KEY_{_n}"] = _key
    os.environ[f"GIT_CONFIG_VALUE_{_n}"] = _value
    _n += 1
os.environ["GIT_CONFIG_COUNT"] = str(_n)


def run(args, cwd=None):
    return subprocess.run(args, cwd=cwd, check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def make_fake_remote(base: Path) -> tuple[Path, str, str, str]:
    remote = base / "remote.git"
    work = base / "work"
    run(["git", "init", "--bare", str(remote)])
    run(["git", "init", str(work)])
    run(["git", "config", "user.name", "Test"], cwd=work)
    run(["git", "config", "user.email", "test@example.com"], cwd=work)
    (work / "tersus" / "bootstrap").mkdir(parents=True)
    ts_seed = b"; fake tersus.ll v1\n"
    rt_seed = b"; fake runtime.ll v1\n"
    ts_pin = hashlib.sha256(ts_seed).hexdigest()
    rt_pin = hashlib.sha256(rt_seed).hexdigest()
    (work / "tersus" / "bootstrap" / "tersus.sha256").write_text(f"{ts_pin}  tersus.ll\n")
    (work / "tersus" / "bootstrap" / "runtime.sha256").write_text(f"{rt_pin}  runtime.ll\n")
    (work / "README.md").write_text("hello\n")
    run(["git", "add", "."], cwd=work)
    run(["git", "commit", "-m", "init"], cwd=work)
    run(["git", "branch", "-M", "master"], cwd=work)
    run(["git", "remote", "add", "origin", str(remote)], cwd=work)
    run(["git", "push", "origin", "master"], cwd=work)
    sha = run(["git", "rev-parse", "master"], cwd=work).stdout.strip()
    return remote, sha, ts_pin, rt_pin


def load_train_module(train_dir: Path, remote_url: str):
    os.environ["TERSUS_TRAIN_DIR"] = str(train_dir)
    spec = importlib.util.spec_from_file_location("train_mod", str(Path(__file__).resolve().parent / "train.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.REMOTE_URL = remote_url
    return mod


def test_full_lifecycle():
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote, m1, ts_pin, rt_pin = make_fake_remote(base)
        train_dir = base / "train"
        mod = load_train_module(train_dir, str(remote))
        mod.TRACK1_SLOTS = 3

        # 1. Init & sync-master (skip_seeds for offline test)
        mod.ensure_mirror()
        state = mod.load_state()
        sres = mod.sync_master(state, skip_seeds=True)
        assert sres["changed"] is True
        assert sres["master_sha"] == m1
        assert (train_dir / "master-cache" / m1 / "master.bundle").exists()
        assert (train_dir / "master-cache" / "latest").resolve() == (train_dir / "master-cache" / m1).resolve()

        # 2. Enqueue 5 items (item 5 depends on item 1)
        for i in range(1, 6):
            item = {
                "id": f"MT-{i:03d}",
                "session_id": f"sess-{i}",
                "session_title": f"Session {i}",
                "branch": f"feat-{i}",
                "title": f"Feature {i}",
                "body_file": None,
                "existing_pr": None,
                "pr_number": None,
                "pr_url": None,
                "depends_on": "MT-001" if i == 5 else None,
                "notes": "",
                "submitted_at": mod.utc_now(),
                "promoted_at": None,
                "status": "queued",
                "base_sha": None,
                "head_sha": None,
                "validated_at": None,
                "validated_summary": None,
                "published_at": None,
                "published_head_sha": None,
                "last_ci_status": None,
                "last_codex_status": None,
                "codex_triggered_for_sha": None,
                "merged_at": None,
                "merge_commit_sha": None,
            }
            state["track2"].append(item)
        state["next_seq"] = 6

        promoted = mod.promote_track2_to_track1(state)
        assert promoted == ["MT-001", "MT-002", "MT-003"], f"Unexpected promoted: {promoted}"
        assert len(state["track1"]) == 3
        assert [it["id"] for it in state["track2"]] == ["MT-004", "MT-005"]
        assert all(it["status"] == "needs_rebase" for it in state["track1"])

        # Pending rebase messages emitted for all 3 Track 1 slots
        msgs = mod.build_pending_messages(state, None)
        assert len(msgs) == 3
        assert [m["kind"] for m in msgs] == ["rebase", "rebase", "rebase"]

        # Ack messages -> transitions needs_rebase -> rebasing & prevents duplicates
        for m in msgs:
            state["sent_notifications"][m["key"]] = mod.utc_now()
            _, _, it = mod.find_item(state, m["item_id"])
            it["status"] = "rebasing"
        assert mod.build_pending_messages(state, None) == []

        # 3. Create incremental bundle for MT-002 (simulating slot 2 validating FIRST!)
        work = base / "work"
        run(["git", "checkout", "-b", "feat-2", m1], cwd=work)
        (work / "feat2.txt").write_text("feature 2\n")
        new_seed = b"; fake tersus.ll v2\n"
        new_pin = hashlib.sha256(new_seed).hexdigest()
        (work / "tersus" / "bootstrap" / "tersus.sha256").write_text(f"{new_pin}  tersus.ll\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "feat 2"], cwd=work)
        head2 = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        stage2 = train_dir / "staging" / "MT-002"
        stage2.mkdir(parents=True)
        run(["git", "bundle", "create", str(stage2 / "pr.bundle"), f"{m1}..refs/heads/feat-2"], cwd=work)

        # Missing new tersus.ll should fail verification!
        try:
            mod.verify_bundle_and_seeds(state, state["track1"][1], expected_head_sha=head2, check_remote_releases=False)
            assert False, "Expected missing seed error"
        except RuntimeError as e:
            assert "missing" in str(e).lower()

        # Wrong sha256 tersus.ll should fail verification!
        (stage2 / "tersus.ll").write_bytes(b"corrupt")
        try:
            mod.verify_bundle_and_seeds(state, state["track1"][1], expected_head_sha=head2, check_remote_releases=False)
            assert False, "Expected sha256 mismatch error"
        except RuntimeError as e:
            assert "does not match" in str(e).lower()

        # Valid tersus.ll succeeds!
        (stage2 / "tersus.ll").write_bytes(new_seed)
        ver = mod.verify_bundle_and_seeds(state, state["track1"][1], expected_head_sha=head2, check_remote_releases=False)
        assert ver["head_sha"] == head2
        assert ver["commit_count"] == 1
        assert any(s["name"] == "tersus" and s["action"] == "upload_needed" for s in ver["seeds"])
        assert any(s["name"] == "runtime" and s["action"] == "matches_master" for s in ver["seeds"])

        # Mark MT-002 validated, then verify first-validated wins publishing gate
        state["track1"][1]["status"] = "validated"
        state["track1"][1]["base_sha"] = m1
        state["track1"][1]["head_sha"] = head2
        state["track1"][1]["validated_at"] = "2026-12-17T22:40:00Z"

        # 4. Simulate master advancing (e.g. after MT-002 merges)
        run(["git", "checkout", "master"], cwd=work)
        run(["git", "merge", "--ff-only", "feat-2"], cwd=work)
        run(["git", "push", "origin", "master"], cwd=work)
        m2 = run(["git", "rev-parse", "master"], cwd=work).stdout.strip()
        assert m2 != m1

        # Complete MT-002, sync master, promote Track 2 -> Track 1
        mt2 = state["track1"].pop(1)
        mt2["status"] = "merged"
        mt2["merge_commit_sha"] = m2
        state["completed"].append(mt2)
        state["active_item_id"] = None

        sres2 = mod.sync_master(state, skip_seeds=True)
        assert sres2["changed"] is True
        assert sres2["master_sha"] == m2
        assert set(sres2["invalidated_track1"]) == {"MT-001", "MT-003"}

        promoted2 = mod.promote_track2_to_track1(state)
        assert promoted2 == ["MT-004"]  # MT-005 still blocked on MT-001
        assert [it["id"] for it in state["track1"]] == ["MT-001", "MT-003", "MT-004"]
        assert [it["id"] for it in state["track2"]] == ["MT-005"]

        # Verify messages include merged notification for MT-002 + 3 rebase notifications for MT-001/003/004!
        msgs2 = mod.build_pending_messages(state, None)
        kinds = [(m["kind"], m["item_id"]) for m in msgs2]
        assert ("merged", "MT-002") in kinds
        assert ("rebase", "MT-001") in kinds
        assert ("rebase", "MT-003") in kinds
        assert ("rebase", "MT-004") in kinds
        assert len(msgs2) == 4

        # 5. Test Codex & CI parsing in poll_active with mocked GraphQL response
        state["active_item_id"] = "MT-001"
        state["track1"][0]["pr_number"] = 999
        state["track1"][0]["status"] = "published"
        fake_pr_green = {
            "number": 999,
            "url": "https://github.com/weirdev/tersus/pull/999",
            "title": "Feature 1",
            "state": "OPEN",
            "isDraft": False,
            "headRefName": "feat-1",
            "headRefOid": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "baseRefName": "master",
            "baseRefOid": m2,
            "mergeable": "MERGEABLE",
            "mergeStateStatus": "CLEAN",
            "mergeCommit": None,
            "reviewThreads": {"nodes": []},
            "reviews": {"nodes": []},
            "comments": {
                "nodes": [
                    {
                        "author": {"login": "chatgpt-codex-connector"},
                        "body": '<!-- codex-review-state:v1 {"code_review":{"commit_sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","has_any_findings":false,"has_unresolved_findings":false,"status":"completed"}} -->',
                        "createdAt": mod.utc_now(),
                    }
                ]
            },
            "commits": {
                "nodes": [
                    {
                        "commit": {
                            "oid": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                            "statusCheckRollup": {
                                "state": "SUCCESS",
                                "contexts": {
                                    "nodes": [
                                        {"name": "Native tests (1/8)", "status": "COMPLETED", "conclusion": "SUCCESS", "detailsUrl": ""},
                                        {"name": "CI", "status": "COMPLETED", "conclusion": "SUCCESS", "detailsUrl": ""},
                                    ]
                                },
                            },
                        }
                    }
                ]
            },
        }
        with mock.patch.object(mod, "fetch_pr_graphql", return_value=fake_pr_green):
            poll = mod.poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)
            assert poll["ci_state"] == "green"
            assert poll["codex_state"] == "clean"
            assert poll["ready_to_merge"] is True

        # Unresolved thread blocks merge and produces fix message
        fake_pr_findings = json.loads(json.dumps(fake_pr_green))
        fake_pr_findings["reviewThreads"]["nodes"] = [
            {
                "id": "PRRT_123",
                "isResolved": False,
                "isOutdated": False,
                "comments": {
                    "nodes": [
                        {
                            "id": "PRRC_1",
                            "author": {"login": "chatgpt-codex-connector"},
                            "body": "P1 bug here",
                            "createdAt": mod.utc_now(),
                            "path": "tersus/LANGUAGE.md",
                            "line": 42,
                            "originalLine": 42,
                        }
                    ]
                },
            }
        ]
        with mock.patch.object(mod, "fetch_pr_graphql", return_value=fake_pr_findings):
            poll2 = mod.poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)
            assert poll2["codex_state"] == "findings"
            assert poll2["ready_to_merge"] is False
            fix_msgs = [m for m in mod.build_pending_messages(state, poll2) if m["kind"] == "fix"]
            assert len(fix_msgs) == 1
            assert "PRRT_123" in fix_msgs[0]["body"]

        # 6. Test yielding the active CI slot on CI failure or unexpected merge conflict
        # MT-001 is active, MT-003 is validated on m2 -> MT-001 fails CI -> yields gate, MT-003 is eligible!
        state["track1"][1]["status"] = "validated"
        state["track1"][1]["base_sha"] = m2
        state["track1"][1]["validated_at"] = "2026-12-17T22:45:00Z"
        fake_pr_ci_fail = json.loads(json.dumps(fake_pr_green))
        fake_pr_ci_fail["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"]["nodes"][0]["conclusion"] = "FAILURE"
        with mock.patch.object(mod, "fetch_pr_graphql", return_value=fake_pr_ci_fail), \
             mock.patch.object(mod, "cancel_stale_pr_runs", return_value=[{"run_id": 1}]) as mock_cancel:
            poll_fail = mod.poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)
            assert poll_fail["ci_state"] == "failed"
            y = mod.yield_active_gate(state, poll_fail, cancel_ci=True)
            assert y["reason"] == "ci_failed"
            assert state["active_item_id"] is None
            assert state["track1"][0]["status"] == "needs_fix"
            assert mock_cancel.called
            y_msgs = mod.build_pending_messages(state, [poll_fail, None])
            assert any(m["kind"] == "fix" and m["item_id"] == "MT-001" for m in y_msgs)

        # Conflict also yields the active CI slot and emits rebase message
        state["active_item_id"] = "MT-003"
        state["track1"][1]["pr_number"] = 1000
        state["track1"][1]["status"] = "published"
        fake_pr_conflict = json.loads(json.dumps(fake_pr_green))
        fake_pr_conflict["number"] = 1000
        fake_pr_conflict["mergeable"] = "CONFLICTING"
        fake_pr_conflict["mergeStateStatus"] = "DIRTY"
        with mock.patch.object(mod, "fetch_pr_graphql", return_value=fake_pr_conflict), \
             mock.patch.object(mod, "cancel_stale_pr_runs", return_value=[]):
            poll_conf = mod.poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)
            assert poll_conf["conflicting"] is True
            y2 = mod.yield_active_gate(state, poll_conf, cancel_ci=True)
            assert y2["reason"] == "conflict"
            assert state["active_item_id"] is None
            assert state["track1"][1]["status"] == "needs_rebase"

        # Codex findings also yield the active CI slot just like CI failure
        state["active_item_id"] = "MT-001"
        state["track1"][0]["status"] = "published"
        with mock.patch.object(mod, "fetch_pr_graphql", return_value=fake_pr_findings), \
             mock.patch.object(mod, "cancel_stale_pr_runs", return_value=[{"run_id": 2}]) as mock_cancel2:
            poll_codex = mod.poll_active(state, fetch_failure_logs=False, auto_trigger_codex=False)
            assert poll_codex["codex_state"] == "findings"
            y3 = mod.yield_active_gate(state, poll_codex, cancel_ci=True)
            assert y3["reason"] == "codex_findings"
            assert state["active_item_id"] is None
            assert state["track1"][0]["status"] == "needs_fix"
            assert mock_cancel2.called

        print("ALL LIFECYCLE TESTS PASSED!")


def test_speculative_rebasing():
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote, m0, ts_pin, rt_pin = make_fake_remote(base)
        train_dir = base / "train"
        mod = load_train_module(train_dir, str(remote))
        mod.ensure_mirror()
        state = mod.load_state()
        mod.sync_master(state, skip_seeds=True)

        # Put fake master seeds into master-cache/<m0>
        mcache = train_dir / "master-cache" / m0
        (mcache / "tersus.ll").write_bytes(b"; fake tersus.ll v1\n")
        (mcache / "tersus.sha256").write_text(f"{ts_pin}  tersus.ll\n")
        (mcache / "runtime.ll").write_bytes(b"; fake runtime.ll v1\n")
        (mcache / "runtime.sha256").write_text(f"{rt_pin}  runtime.ll\n")

        work = base / "work"
        # Create PR A on m0 with a new tersus seed
        run(["git", "checkout", "-b", "feat-a", m0], cwd=work)
        (work / "a.txt").write_text("from A\n")
        seed_a = b"; fake tersus.ll A\n"
        pin_a = hashlib.sha256(seed_a).hexdigest()
        (work / "tersus" / "bootstrap" / "tersus.sha256").write_text(f"{pin_a}  tersus.ll\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "PR A change"], cwd=work)
        head_a = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()
        stage_a = train_dir / "staging" / "MT-001"
        stage_a.mkdir(parents=True)
        run(["git", "bundle", "create", str(stage_a / "pr.bundle"), f"{m0}..refs/heads/feat-a"], cwd=work)
        (stage_a / "tersus.ll").write_bytes(seed_a)

        # Create PR B validated on m0 (backup test!)
        run(["git", "checkout", "-b", "feat-b", m0], cwd=work)
        (work / "b.txt").write_text("from B\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "PR B on m0"], cwd=work)
        head_b_m0 = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()
        stage_b = train_dir / "staging" / "MT-002"
        stage_b.mkdir(parents=True)
        run(["git", "bundle", "create", str(stage_b / "pr.bundle"), f"{m0}..refs/heads/feat-b"], cwd=work)

        def mk_item(iid, branch, head, status, base_sha):
            return {
                "id": iid, "session_id": f"sess-{iid}", "session_title": iid,
                "branch": branch, "title": iid, "body_file": None,
                "existing_pr": None, "pr_number": 100 if iid == "MT-001" else None,
                "pr_url": None, "depends_on": None, "notes": "",
                "submitted_at": mod.utc_now(), "promoted_at": mod.utc_now(),
                "status": status, "base_sha": base_sha, "head_sha": head,
                "validated_at": mod.utc_now() if status == "validated" else None,
                "validated_summary": "", "published_at": mod.utc_now() if status == "published" else None,
                "published_head_sha": head if status == "published" else None,
                "last_ci_status": None, "last_codex_status": None,
                "codex_triggered_for_sha": None, "merged_at": None, "merge_commit_sha": None,
            }

        item_a = mk_item("MT-001", "feat-a", head_a, "published", m0)
        item_b = mk_item("MT-002", "feat-b", head_b_m0, "validated", m0)
        state["track1"] = [item_a, item_b]
        state["active_item_id"] = "MT-001"

        # Unbundle A into mirror first
        ver_a = mod.verify_bundle_and_seeds(state, item_a, expected_head_sha=head_a, check_remote_releases=False)

        # Test 3-slot split (1 active + 1 speculative + 1 master-hedge):
        # With item_b validated on m0 and item_c unvalidated, item_b stays master-hedge and item_c speculates!
        item_c = mk_item("MT-003", "feat-c", head_b_m0, "needs_rebase", m0)
        state["track1"] = [item_a, item_b, item_c]
        state["active_item_id"] = "MT-001"
        mod.clear_speculative_fields(item_b)
        item_b["status"] = "validated"
        item_b["base_sha"] = m0
        mod.prepare_speculative_cache(state, item_a, ver_a["ref"])
        assert "spec_status" not in item_b, "already-validated slot should stay master hedge"
        assert item_b["status"] == "validated" and item_b["base_sha"] == m0
        assert item_c["spec_status"] == "needs_rebase" and item_c["spec_target_sha"] == head_a

        # Restore 2-slot list for remaining assertions (with 1 non-active peer, it speculates)
        state["track1"] = [item_a, item_b]
        spec_meta = mod.prepare_speculative_cache(state, item_a, ver_a["ref"])
        assert spec_meta["head_sha"] == head_a
        assert (train_dir / "speculative-cache" / head_a / "speculative.bundle").exists()
        assert (train_dir / "speculative-cache" / head_a / "tersus.ll").read_bytes() == seed_a
        assert item_b["spec_status"] == "needs_rebase"
        assert item_b["spec_target_sha"] == head_a
        assert item_b["master_backup"]["base_sha"] == m0

        # Spec-rebase message held until Codex is clean, then emitted for B
        assert mod.build_pending_messages(state, None) == []
        item_a["last_codex_status"] = "clean"
        smsgs = mod.build_pending_messages(state, None)
        assert len(smsgs) == 1 and smsgs[0]["kind"] == "spec_rebase" and smsgs[0]["item_id"] == "MT-002"

        # Test Yield -> restores B's m0 backup immediately!
        with mock.patch.object(mod, "cancel_stale_pr_runs", return_value=[]):
            y = mod.yield_active_gate(state, {"ci_state": "failed", "conflicting": False}, cancel_ci=True)
        assert y["restored_from_backup"] == ["MT-002"]
        assert item_b["status"] == "validated"
        assert item_b["base_sha"] == m0
        assert item_b["head_sha"] == head_b_m0
        assert "spec_status" not in item_b

        # Re-arm A as active, then speculatively rebase B (2 commits + new seed!) onto head_a
        state["active_item_id"] = "MT-001"
        item_a["status"] = "published"
        mod.prepare_speculative_cache(state, item_a, ver_a["ref"])

        run(["git", "checkout", "-b", "feat-b-spec", head_a], cwd=work)
        (work / "b1.txt").write_text("commit 1\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "PR B part 1"], cwd=work)
        (work / "b2.txt").write_text("commit 2\n")
        seed_b = b"; fake tersus.ll A+B\n"
        pin_b = hashlib.sha256(seed_b).hexdigest()
        (work / "tersus" / "bootstrap" / "tersus.sha256").write_text(f"{pin_b}  tersus.ll\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "PR B part 2"], cwd=work)
        run(["git", "branch", "-f", "feat-b", "HEAD"], cwd=work)
        head_b_spec = run(["git", "rev-parse", "feat-b"], cwd=work).stdout.strip()
        spec_stage_b = stage_b / "speculative"
        spec_stage_b.mkdir(parents=True)
        run(["git", "bundle", "create", str(spec_stage_b / "pr.bundle"), f"{head_a}..refs/heads/feat-b"], cwd=work)
        (spec_stage_b / "tersus.ll").write_bytes(seed_b)

        ver_b_spec = mod.verify_speculative_bundle_and_seeds(
            state, item_b, head_a, expected_head_sha=head_b_spec, check_remote_releases=False
        )
        assert ver_b_spec["commit_count"] == 2
        assert any(s["name"] == "tersus" and s["action"] == "upload_needed" for s in ver_b_spec["seeds"])
        item_b["spec_status"] = "validated"
        item_b["spec_head_sha"] = head_b_spec

        # Simulate GitHub rebase-merge of A onto m0 with a DIFFERENT committer timestamp (new SHA, same tree!)
        env = os.environ.copy()
        env["GIT_COMMITTER_DATE"] = "2026-12-18T05:00:00Z"
        tree_a = run(["git", "rev-parse", f"{head_a}^{{tree}}"], cwd=work).stdout.strip()
        m1 = subprocess.run(
            ["git", "commit-tree", tree_a, "-p", m0],
            cwd=work, input="PR A change\n", text=True, check=True, env=env, stdout=subprocess.PIPE
        ).stdout.strip()
        assert m1 != head_a
        run(["git", "update-ref", "refs/heads/master", m1], cwd=work)
        run(["git", "push", "origin", "master"], cwd=work)
        mod.sync_master(state, skip_seeds=True)
        assert state["master_sha"] == m1

        # Mechanically reparent B onto m1!
        rep = mod.reparent_speculative_onto_master(state, item_b, head_a, m1)
        assert rep["new_master"] == m1
        assert rep["new_head"] != head_b_spec
        assert item_b["status"] == "validated"
        assert item_b["base_sha"] == m1
        assert (stage_b / "tersus.ll").read_bytes() == seed_b

        # Verify reparented bundle passes normal verify_bundle_and_seeds on m1!
        ver_b_m1 = mod.verify_bundle_and_seeds(
            state, item_b, expected_head_sha=rep["new_head"], check_remote_releases=False
        )
        assert ver_b_m1["commit_count"] == 2
        assert ver_b_m1["master_sha"] == m1
        assert mod.git_tree_oid(ver_b_m1["ref"]) == rep["tree_sha"]

        # Verify tree-mismatch refusal when external drift occurs!
        run(["git", "checkout", "-b", "drift", m1], cwd=work)
        (work / "drift.txt").write_text("surprise\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "external push"], cwd=work)
        m_drift = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()
        run(["git", "update-ref", "refs/heads/master", m_drift], cwd=work)
        run(["git", "push", "origin", "master"], cwd=work)
        mod.sync_master(state, skip_seeds=True)
        try:
            mod.reparent_speculative_onto_master(state, item_b, head_a, m_drift)
            assert False, "Expected tree mismatch refusal"
        except RuntimeError as e:
            assert "Tree mismatch" in str(e)

        print("ALL SPECULATIVE REBASING TESTS PASSED!")


def test_review_gate() -> None:
    """Verify Track 2 submission review_summary requirement and 2-independent-reviews promotion gate."""
    import train as mod

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        mod.BASE_DIR = td_path
        mod.STATE_FILE = td_path / "state.json"
        mod.LOCK_FILE = td_path / "state.lock"
        mod.EVENTS_FILE = td_path / "events.jsonl"
        mod.STAGING_DIR = td_path / "staging"
        mod.STAGING_DIR.mkdir(parents=True, exist_ok=True)

        state = mod.default_state()
        state["master_sha"] = "a" * 40
        mod.save_state(state)

        # 1. Enqueue without --review-summary or --allow-unreviewed must be rejected
        args_bad = mod.build_parser().parse_args([
            "enqueue", "--session-id", "sess-1", "--branch", "feat-a", "--title", "Feat A",
        ])
        try:
            mod.cmd_enqueue(args_bad)
            assert False, "Expected SystemExit when --review-summary is missing"
        except SystemExit as e:
            assert "--review-summary" in str(e)

        # 2. Enqueue with --allow-unreviewed queues with review_status=pending (0/2) and does NOT promote
        args_unrev = mod.build_parser().parse_args([
            "enqueue", "--session-id", "sess-1", "--branch", "feat-a", "--title", "Feat A", "--allow-unreviewed",
        ])
        mod.cmd_enqueue(args_unrev)
        st = mod.load_state()
        assert len(st["track1"]) == 0
        assert len(st["track2"]) == 1
        assert st["track2"][0]["review_status"] == "pending"
        assert st["track2"][0]["review_count"] == 0

        # 3. Enqueue with only ONE --review-summary queues at 1/2 (pending) and does NOT promote
        args_one = mod.build_parser().parse_args([
            "enqueue", "--session-id", "sess-2", "--branch", "feat-b", "--title", "Feat B",
            "--review-summary", "Subagent #1 reviewed correctness & quality: 0 issues.",
        ])
        mod.cmd_enqueue(args_one)
        st = mod.load_state()
        assert len(st["track1"]) == 0
        assert [it["branch"] for it in st["track2"]] == ["feat-a", "feat-b"]
        assert st["track2"][1]["review_status"] == "pending"
        assert st["track2"][1]["review_count"] == 1

        # 4. Duplicate review summary on mark-reviewed must be rejected (cannot double-count 1 review as 2)
        args_dup = mod.build_parser().parse_args([
            "mark-reviewed", st["track2"][1]["id"], "--status", "passed",
            "--summary", "Subagent #1 reviewed correctness & quality: 0 issues.",
        ])
        try:
            mod.cmd_mark_reviewed(args_dup)
            assert False, "Expected SystemExit on duplicate review summary"
        except SystemExit as e:
            assert "identical review summary" in str(e)

        # 5. Enqueue with TWO distinct --review-summary flags marks passed (2/2) and promotes immediately
        args_two = mod.build_parser().parse_args([
            "enqueue", "--session-id", "sess-3", "--branch", "feat-c", "--title", "Feat C",
            "--review-summary", "Subagent #1 audited soundness: clean.",
            "--review-summary", "Subagent #2 audited perf & tests: clean.",
        ])
        mod.cmd_enqueue(args_two)
        st = mod.load_state()
        assert [it["branch"] for it in st["track1"]] == ["feat-c"]
        assert st["track1"][0]["review_status"] == "passed"
        assert st["track1"][0]["review_count"] == 2
        assert [it["branch"] for it in st["track2"]] == ["feat-a", "feat-b"]

        # 6. First mark-reviewed on feat-a moves it from 0/2 -> 1/2 (still pending, NOT promoted)
        feat_a_id = st["track2"][0]["id"]
        feat_b_id = st["track2"][1]["id"]
        mod.cmd_mark_reviewed(mod.build_parser().parse_args([
            "mark-reviewed", feat_a_id, "--status", "passed",
            "--summary", "Subagent #1 review fixed edge case; re-tested.",
        ]))
        st = mod.load_state()
        assert [it["branch"] for it in st["track1"]] == ["feat-c"]
        assert st["track2"][0]["review_status"] == "pending"
        assert st["track2"][0]["review_count"] == 1

        # 7. Second distinct mark-reviewed on feat-b (1/2 -> 2/2) promotes feat-b
        mod.cmd_mark_reviewed(mod.build_parser().parse_args([
            "mark-reviewed", feat_b_id, "--status", "passed",
            "--summary", "Subagent #2 independent audit: 0 P0/P1, 1 nit fixed.",
        ]))
        st = mod.load_state()
        assert [it["branch"] for it in st["track1"]] == ["feat-c", "feat-b"]
        assert st["track1"][1]["review_count"] == 2
        assert [it["branch"] for it in st["track2"]] == ["feat-a"]

        # 8. Second distinct mark-reviewed on feat-a (1/2 -> 2/2) promotes feat-a
        mod.cmd_mark_reviewed(mod.build_parser().parse_args([
            "mark-reviewed", feat_a_id, "--status", "passed",
            "--summary", "Subagent #2 independent audit: clean.",
        ]))
        st = mod.load_state()
        assert [it["branch"] for it in st["track1"]] == ["feat-c", "feat-b", "feat-a"]
        assert len(st["track2"]) == 0
        print("ALL REVIEW GATE TESTS PASSED!")


def test_dashboard_session_queues() -> None:
    """Verify per-session queued PR grouping, counts, sorting, and HTML rendering."""
    spec = importlib.util.spec_from_file_location("rd_mod", str(Path(__file__).resolve().parent / "render_dashboard.py"))
    rd = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rd)

    state = {
        "master_sha": "a" * 40,
        "active_item_id": "MT-001",
        "track1": [
            {
                "id": "MT-001",
                "session_id": "sess-alpha-1111",
                "session_title": "Alpha Session",
                "branch": "alpha-1",
                "status": "published",
                "pr_number": 101,
                "submitted_at": "2026-12-19T10:00:00Z",
            },
        ],
        "track2": [
            {
                "id": "MT-002",
                "session_id": "sess-alpha-1111",
                "session_title": "Alpha Session v2",
                "branch": "alpha-2",
                "depends_on": None,
                "review_status": "passed",
                "reviews": [{"summary": "r1"}, {"summary": "r2"}],
                "submitted_at": "2026-12-19T11:00:00Z",
            },
            {
                "id": "MT-003",
                "session_id": "sess-beta-2222",
                "session_title": "Beta Session",
                "branch": "beta-1",
                "depends_on": None,
                "review_status": "pending",
                "reviews": [{"summary": "r1"}],
                "submitted_at": "2026-12-19T09:00:00Z",
            },
            {
                "id": "MT-004",
                "session_id": "sess-beta-2222",
                "session_title": "Beta Session",
                "branch": "beta-2",
                "depends_on": "MT-003",
                "review_status": "passed",
                "reviews": [{"summary": "r1"}, {"summary": "r2"}],
                "submitted_at": "2026-12-19T10:00:00Z",
            },
            {
                "id": "MT-005",
                "session_id": "sess-beta-2222",
                "session_title": "Beta Session",
                "branch": "beta-3",
                "depends_on": None,
                "review_status": "pending",
                "reviews": [],
                "submitted_at": "2026-12-19T12:00:00Z",
            },
        ],
        "completed": [
            {"id": "MT-000", "session_id": "sess-alpha-1111", "status": "merged", "merged_at": "2026-12-19T08:00:00Z"},
            {"id": "MT-099", "session_id": "sess-done-3333", "status": "merged", "merged_at": "2026-12-19T08:30:00Z"},
        ],
    }

    rows = rd.compute_session_queues(state)
    assert [r["session_id"] for r in rows] == ["sess-beta-2222", "sess-alpha-1111"]
    beta, alpha = rows
    assert beta["total_queued"] == 3
    assert beta["track1_count"] == 0
    assert beta["track2_ready_count"] == 1
    assert beta["track2_pending_count"] == 2
    assert alpha["total_queued"] == 2
    assert alpha["track1_count"] == 1
    assert alpha["track2_ready_count"] == 1
    assert alpha["track2_pending_count"] == 0
    assert alpha["merged_count"] == 1
    assert alpha["session_title"] == "Alpha Session v2"

    html_out = rd.render_html(state, [], None)
    assert "Queued PRs by Implementing Session" in html_out
    assert "5 queued across 2 sessions" in html_out
    assert "Alpha Session v2" in html_out
    assert "Beta Session" in html_out
    assert "3 queued" in html_out
    assert "2 queued" in html_out
    assert "sess-done-3333" not in rd.render_session_queues_html(state)
    assert "No PRs currently queued" in rd.render_session_queues_html({"track1": [], "track2": [], "completed": []})
    print("ALL DASHBOARD SESSION QUEUE TESTS PASSED!")


def test_hold_merge_blocks_track1_and_publish():
    import train
    import render_dashboard as rd
    with tempfile.TemporaryDirectory() as tmp:
        orig_events = train.EVENTS_FILE
        train.EVENTS_FILE = Path(tmp) / "events.jsonl"
        try:
            state = {
                "master_sha": "aaa111",
                "active_item_id": None,
                "track1": [
                    {"id": "MT-001", "branch": "held-t1", "status": "validated", "base_sha": "aaa111", "hold_merge": True},
                ],
                "track2": [
                    {
                        "id": "MT-002",
                        "branch": "held-t2",
                        "status": "queued",
                        "depends_on": None,
                        "review_status": "passed",
                        "reviews": [{"summary": "r1"}, {"summary": "r2"}],
                        "hold_merge": True,
                    },
                    {
                        "id": "MT-003",
                        "branch": "ready-t2",
                        "status": "queued",
                        "depends_on": None,
                        "review_status": "passed",
                        "reviews": [{"summary": "r1"}, {"summary": "r2"}],
                    },
                ],
                "completed": [],
            }
            promoted = train.promote_track2_to_track1(state)
            assert promoted == ["MT-003"], f"Expected only non-held MT-003 promoted, got {promoted}"
            assert [it["id"] for it in state["track2"]] == ["MT-002"]

            pub = train.publish_item(state, None)
            assert pub == {"published": False, "reason": "no_validated_track1_items"}, f"Held Track 1 item should not auto-publish: {pub}"
        finally:
            train.EVENTS_FILE = orig_events

    held_state = {
        "track1": [],
        "track2": [
            {"id": "MT-002", "session_id": "sess-h", "branch": "held-t2", "review_status": "passed", "reviews": [{"summary": "r1"}, {"summary": "r2"}], "hold_merge": True},
        ],
        "completed": [],
    }
    rows = rd.compute_session_queues(held_state)
    assert rows[0]["track2_ready_count"] == 0 and rows[0]["track2_pending_count"] == 1
    assert "(HOLD)" in rd.render_session_queues_html(held_state)
    assert "HOLD" in rd.render_html(held_state, [], None)
    print("ALL HOLD_MERGE GATE TESTS PASSED!")


def test_session_title_resolution():
    import render_dashboard as rd

    state = {
        "session_titles": {
            "11111111-1111-1111-1111-111111111111": "Compiler special casing instances",
        },
        "track1": [],
        "track2": [
            {
                "id": "MT-201",
                "session_id": "11111111-1111-1111-1111-111111111111",
                "session_title": "",
                "branch": "sc-cleanup",
                "title": "SC cleanup",
                "review_status": "passed",
                "reviews": [{"summary": "r1"}, {"summary": "r2"}],
            },
            {
                "id": "MT-202",
                "session_id": "22222222-2222-2222-2222-222222222222",
                "session_title": "",
                "branch": "from-completed",
                "title": "From completed",
                "review_status": "passed",
                "reviews": [{"summary": "r1"}, {"summary": "r2"}],
            },
            {
                "id": "MT-203",
                "session_id": "33333333-3333-3333-3333-333333333333",
                "session_title": "",
                "branch": "unknown-sess",
                "title": "Unknown session",
                "review_status": "passed",
                "reviews": [{"summary": "r1"}, {"summary": "r2"}],
            },
        ],
        "completed": [
            {
                "id": "MT-100",
                "session_id": "22222222-2222-2222-2222-222222222222",
                "session_title": "Historic completed title",
                "status": "merged",
            }
        ],
    }
    rows = {r["session_id"]: r for r in rd.compute_session_queues(state)}
    assert rows["11111111-1111-1111-1111-111111111111"]["session_title"] == "Compiler special casing instances"
    assert rows["22222222-2222-2222-2222-222222222222"]["session_title"] == "Historic completed title"
    assert rows["33333333-3333-3333-3333-333333333333"]["session_title"] == "33333333"

    sess_html = rd.render_session_queues_html(state)
    assert "Compiler special casing instances" in sess_html
    assert "Historic completed title" in sess_html
    # Unknown session should not duplicate its 8-char prefix in <code>33333333</code>
    assert "<code>33333333</code>" not in sess_html

    full_html = rd.render_html(state, [], None)
    assert "Compiler special casing instances" in full_html
    assert "Historic completed title" in full_html
    rd.SESSION_URL_TEMPLATE = "https://sessions.example/{session_id}"
    linked_html = rd.render_html(state, [], None)
    assert 'href="https://sessions.example/' in linked_html
    assert ">Compiler special casing instances</a>" in linked_html
    assert ">Historic completed title</a>" in linked_html
    rd.SESSION_URL_TEMPLATE = ""
    print("ALL SESSION TITLE RESOLUTION TESTS PASSED!")


def test_preflight_guards_and_delta_tests():
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote = base / "remote.git"
        work = base / "work"
        run(["git", "init", "--bare", str(remote)])
        run(["git", "init", str(work)])
        run(["git", "config", "user.name", "Test"], cwd=work)
        run(["git", "config", "user.email", "test@example.com"], cwd=work)
        (work / "tersus" / "bootstrap").mkdir(parents=True)
        (work / "tersus" / "scripts").mkdir(parents=True)
        (work / "tersus" / "lib" / "elaborate").mkdir(parents=True)
        (work / "tersus" / "tests" / "corpus").mkdir(parents=True)

        ts_seed_v1 = b"; ok seed v1\ndefine void @ok() { ret void }\n"
        rt_seed_v1 = b"; ok rt v1\n"
        ts_pin_v1 = hashlib.sha256(ts_seed_v1).hexdigest()
        rt_pin_v1 = hashlib.sha256(rt_seed_v1).hexdigest()
        (work / "tersus" / "bootstrap" / "tersus.sha256").write_text(f"{ts_pin_v1}  tersus.ll\n")
        (work / "tersus" / "bootstrap" / "runtime.sha256").write_text(f"{rt_pin_v1}  runtime.ll\n")
        (work / "tersus" / "bootstrap" / "perf_budgets.json").write_text(
            json.dumps({"ir_units": {"tersus": {"max_bytes": 200, "max_memcpy": 1}}}) + "\n"
        )
        (work / "tersus" / "scripts" / "perf_guard.py").write_text(
            "def check_line_antipatterns(rel, ln, line):\n"
            "    return [f'{rel}:{ln}: bad clone(arena)'] if 'clone(arena)' in line else []\n"
        )
        (work / "tersus" / "lib" / "elaborate" / "check.tersus").write_text("fn ok() -> Int { return 0; };\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "init"], cwd=work)
        run(["git", "branch", "-M", "master"], cwd=work)
        run(["git", "remote", "add", "origin", str(remote)], cwd=work)
        run(["git", "push", "origin", "master"], cwd=work)
        m1 = run(["git", "rev-parse", "master"], cwd=work).stdout.strip()

        # Advance master with a new corpus test file to test delta-on-master discovery.
        (work / "tersus" / "tests" / "corpus" / "iteration.tests").write_text("CASE c1\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "add iteration.tests"], cwd=work)
        run(["git", "push", "origin", "master"], cwd=work)
        m2 = run(["git", "rev-parse", "master"], cwd=work).stdout.strip()

        train_dir = base / "train"
        mod = load_train_module(train_dir, str(remote))
        mod.ensure_mirror()
        state = mod.load_state()
        mod.sync_master(state, skip_seeds=True)

        # Verify delta-on-master test listing in rebase prompt.
        delta = mod.compute_delta_tests(m1, m2)
        assert delta == ["tersus/tests/corpus/iteration.tests"], delta
        msg = mod._format_rebase_message(
            {"id": "MT-900", "branch": "feat-x", "base_sha": m1}, m2, train_dir / "master-cache" / m2, slot=1
        )
        assert "tersus/tests/corpus/iteration.tests" in msg, msg
        assert "T1 == T2" in msg, msg

        # Helper to build a branch bundle off m2 and stage it.
        def stage_branch(branch: str, item_id: str, edit_fn, seed_bytes: bytes | None, commit_msg: str = "feat"):
            run(["git", "checkout", "-B", branch, m2], cwd=work)
            edit_fn()
            if seed_bytes is not None:
                pin = hashlib.sha256(seed_bytes).hexdigest()
                (work / "tersus" / "bootstrap" / "tersus.sha256").write_text(f"{pin}  tersus.ll\n")
            run(["git", "add", "."], cwd=work)
            run(["git", "commit", "-m", commit_msg], cwd=work)
            head = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()
            sdir = train_dir / "staging" / item_id
            sdir.mkdir(parents=True, exist_ok=True)
            run(["git", "bundle", "create", str(sdir / "pr.bundle"), f"{m2}..refs/heads/{branch}"], cwd=work)
            if seed_bytes is not None:
                (sdir / "tersus.ll").write_bytes(seed_bytes)
            return head

        # 1. Stale pin refusal when compiler/lib .tersus changes without updating tersus.sha256.
        h1 = stage_branch(
            "stale-pin",
            "MT-901",
            lambda: (work / "tersus" / "lib" / "elaborate" / "check.tersus").write_text("fn ok() -> Int { return 1; };\n"),
            None,
        )
        try:
            mod.verify_bundle_and_seeds(
                state, {"id": "MT-901", "branch": "stale-pin"}, expected_head_sha=h1, check_remote_releases=False
            )
            raise AssertionError("expected stale-pin refusal")
        except RuntimeError as exc:
            assert "without updating tersus/bootstrap/tersus.sha256" in str(exc), str(exc)

        # 1b. Explicitly acknowledging `seed-unchanged` allows it.
        ok1 = mod.verify_bundle_and_seeds(
            state,
            {"id": "MT-901", "branch": "stale-pin"},
            expected_head_sha=h1,
            check_remote_releases=False,
            summary="comment-only edit (seed-unchanged)",
        )
        assert ok1["preflight"]["pin_check"] == "unchanged_acknowledged"

        # 2. Static perf_guard lint catches added anti-pattern.
        good_seed = b"; updated seed v2\ndefine void @ok() { ret void }\n"
        h2 = stage_branch(
            "bad-lint",
            "MT-902",
            lambda: (work / "tersus" / "lib" / "elaborate" / "check.tersus").write_text("fn ok() -> Int { x = clone(arena); return 1; };\n"),
            good_seed,
        )
        try:
            mod.verify_bundle_and_seeds(
                state, {"id": "MT-902", "branch": "bad-lint"}, expected_head_sha=h2, check_remote_releases=False
            )
            raise AssertionError("expected perf_guard lint refusal")
        except RuntimeError as exc:
            assert "Pre-publish perf_guard lint failed" in str(exc), str(exc)

        # 3. IR preflight catches oversized / excessive memcpy / structural clone.* in staged tersus.ll.
        bad_seed = b"define void @f1_clone.Bad() { call void @llvm.memcpy.p0(); call void @llvm.memcpy.p0(); ret void }\n" + b"x" * 180
        h3 = stage_branch(
            "bad-ir",
            "MT-903",
            lambda: (work / "tersus" / "lib" / "elaborate" / "check.tersus").write_text("fn ok() -> Int { return 2; };\n"),
            bad_seed,
        )
        try:
            mod.verify_bundle_and_seeds(
                state, {"id": "MT-903", "branch": "bad-ir"}, expected_head_sha=h3, check_remote_releases=False
            )
            raise AssertionError("expected tersus.ll IR guard refusal")
        except RuntimeError as exc:
            s = str(exc)
            assert "size" in s and "llvm.memcpy" in s and "clone.*" in s, s

        # 4. Clean branch with clean seed passes all 3 preflight checks!
        h4 = stage_branch(
            "clean-pr",
            "MT-904",
            lambda: (work / "tersus" / "lib" / "elaborate" / "check.tersus").write_text("fn ok() -> Int { return 3; };\n"),
            good_seed,
        )
        ok4 = mod.verify_bundle_and_seeds(
            state, {"id": "MT-904", "branch": "clean-pr"}, expected_head_sha=h4, check_remote_releases=False
        )
        assert ok4["preflight"]["lint"] == "ok"
        assert ok4["preflight"]["ir_preflight"]["clones"] == 0
        assert ok4["preflight"]["pin_check"] == "ok"

        # 5. One-way perf_budgets.json lock refuses ceiling increases unless budget-increase-approved.
        h5 = stage_branch(
            "raise-budget",
            "MT-905",
            lambda: (work / "tersus" / "bootstrap" / "perf_budgets.json").write_text(
                json.dumps({"ir_units": {"tersus": {"max_bytes": 250, "max_memcpy": 1}}}) + "\n"
            ),
            None,
        )
        try:
            mod.verify_bundle_and_seeds(
                state, {"id": "MT-905", "branch": "raise-budget"}, expected_head_sha=h5, check_remote_releases=False
            )
            raise AssertionError("expected one-way perf_budgets.json lock refusal")
        except RuntimeError as exc:
            assert "one-way perf_budgets.json lock failed" in str(exc) and "200 -> 250" in str(exc), str(exc)

        # 5b. Explicit owner approval token allows it; tightening (lowering) always passes without token.
        ok5b = mod.verify_bundle_and_seeds(
            state,
            {"id": "MT-905", "branch": "raise-budget"},
            expected_head_sha=h5,
            check_remote_releases=False,
            summary="budget-increase-approved by owner",
        )
        assert ok5b["preflight"]["budget_lock"] == "increase_approved (1)"

        h6 = stage_branch(
            "ratchet-budget",
            "MT-906",
            lambda: (work / "tersus" / "bootstrap" / "perf_budgets.json").write_text(
                json.dumps({"ir_units": {"tersus": {"max_bytes": 180, "max_memcpy": 1}}}) + "\n"
            ),
            None,
        )
        ok6 = mod.verify_bundle_and_seeds(
            state, {"id": "MT-906", "branch": "ratchet-budget"}, expected_head_sha=h6, check_remote_releases=False
        )
        assert ok6["preflight"]["budget_lock"] == "ratcheted_or_unchanged"
    print("ALL PREFLIGHT GUARD & DELTA TEST CHECKS PASSED!")


def test_codex_credit_limit_waiver():
    import train as mod

    def make_pr(head_oid: str, comment_time: str, unresolved: bool = False):
        threads = []
        if unresolved:
            threads.append(
                {
                    "id": "PRRT_1",
                    "isResolved": False,
                    "isOutdated": False,
                    "comments": {
                        "nodes": [
                            {
                                "author": {"login": "chatgpt-codex-connector"},
                                "path": "a.tersus",
                                "line": 10,
                                "body": "P1 issue",
                            }
                        ]
                    },
                }
            )
        return {
            "number": 660,
            "url": "https://github.com/weirdev/tersus/pull/660",
            "state": "OPEN",
            "isDraft": False,
            "mergeable": "MERGEABLE",
            "mergeStateStatus": "CLEAN",
            "headRefOid": head_oid,
            "headRefName": "eq-laws-diff4",
            "reviewThreads": {"nodes": threads},
            "reviews": {"nodes": []},
            "comments": {
                "nodes": [
                    {
                        "author": {"login": "chatgpt-codex-connector"},
                        "body": "You have reached your Codex usage limits for code reviews.",
                        "createdAt": comment_time,
                    }
                ]
            },
            "commits": {
                "nodes": [
                    {
                        "commit": {
                            "oid": head_oid,
                            "statusCheckRollup": {
                                "state": "SUCCESS",
                                "contexts": {
                                    "nodes": [
                                        {
                                            "name": "CI",
                                            "status": "COMPLETED",
                                            "conclusion": "SUCCESS",
                                            "detailsUrl": "https://example/job/1",
                                            "startedAt": "2026-12-24T12:52:00Z",
                                            "completedAt": "2026-12-24T13:09:00Z",
                                        }
                                    ]
                                },
                            },
                        }
                    }
                ]
            },
        }

    orig_fetch = mod.fetch_pr_graphql
    orig_events = mod.EVENTS_FILE
    with tempfile.TemporaryDirectory() as td:
        mod.EVENTS_FILE = Path(td) / "events.jsonl"
        try:
            # 1. Fresh limit comment after publish -> waived_limit & ready_to_merge=True
            st1 = {
                "active_item_id": "MT-123",
                "track1": [
                    {
                        "id": "MT-123",
                        "branch": "eq-laws-diff4",
                        "pr_number": 660,
                        "published_at": "2026-12-24T12:52:13Z",
                        "status": "published",
                    }
                ],
                "track2": [],
                "completed": [],
            }
            mod.fetch_pr_graphql = lambda pr_num: make_pr("aaaa1111", "2026-12-24T12:52:23Z")
            r1 = mod.poll_active(st1, fetch_failure_logs=False, auto_trigger_codex=False)
            assert r1["codex_state"] == "waived_limit", r1
            assert r1["ready_to_merge"] is True, r1

            # 2. Stale limit comment from an earlier push (>30s before published_at) -> stays pending
            st2 = {
                "active_item_id": "MT-123",
                "track1": [
                    {
                        "id": "MT-123",
                        "branch": "eq-laws-diff4",
                        "pr_number": 660,
                        "published_at": "2026-12-24T14:00:00Z",
                        "status": "published",
                    }
                ],
                "track2": [],
                "completed": [],
            }
            mod.fetch_pr_graphql = lambda pr_num: make_pr("bbbb2222", "2026-12-24T12:52:23Z")
            r2 = mod.poll_active(st2, fetch_failure_logs=False, auto_trigger_codex=False)
            assert r2["codex_state"] == "pending", r2
            assert r2["ready_to_merge"] is False, r2

            # 3. Unresolved review thread still blocks even with fresh limit comment
            st3 = {
                "active_item_id": "MT-123",
                "track1": [
                    {
                        "id": "MT-123",
                        "branch": "eq-laws-diff4",
                        "pr_number": 660,
                        "published_at": "2026-12-24T12:52:13Z",
                        "status": "published",
                    }
                ],
                "track2": [],
                "completed": [],
            }
            mod.fetch_pr_graphql = lambda pr_num: make_pr("cccc3333", "2026-12-24T12:52:23Z", unresolved=True)
            r3 = mod.poll_active(st3, fetch_failure_logs=False, auto_trigger_codex=False)
            assert r3["codex_state"] == "findings", r3
            assert r3["ready_to_merge"] is False, r3
        finally:
            mod.fetch_pr_graphql = orig_fetch
            mod.EVENTS_FILE = orig_events
    print("ALL CODEX CREDIT LIMIT WAIVER TESTS PASSED!")


def test_multiple_dependencies():
    import render_dashboard as rd

    train_py = str(Path(__file__).resolve().parent / "train.py")

    def run_cli(cli_args, env_extra, check=True):
        return subprocess.run(
            ["python3", train_py, *cli_args],
            env={**os.environ, **env_extra},
            check=check,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )

    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        env = {
            "TERSUS_TRAIN_DIR": str(base / "train"),
            "TERSUS_REMOTE_URL": str(base / "remote.git"),
            "TERSUS_SKIP_DASHBOARD": "1",
        }
        # 1. Enqueue 2 root PRs + 1 multi-dep PR (repeated --depends-on + comma-separated + duplicate)
        for idx in (1, 2):
            run_cli(
                [
                    "enqueue",
                    "--session-id", f"sess-{idx}",
                    "--branch", f"dep-root-{idx}",
                    "--title", f"Root {idx}",
                    "--review-summary", f"R1 root {idx}",
                    "--review-summary", f"R2 root {idx}",
                    "--no-promote",
                ],
                env,
            )
        r3 = json.loads(
            run_cli(
                [
                    "enqueue",
                    "--session-id", "sess-3",
                    "--branch", "multi-dep-child",
                    "--title", "Depends on both MT-001 and MT-002",
                    "--depends-on", "MT-001,MT-002",
                    "--depends-on", "MT-001",
                    "--review-summary", "R1 child",
                    "--review-summary", "R2 child",
                    "--no-promote",
                ],
                env,
            ).stdout
        )
        assert r3["item"]["id"] == "MT-003"
        assert r3["item"]["depends_on"] == ["MT-001", "MT-002"], r3["item"]["depends_on"]

        # 2. Promote: MT-001 and MT-002 enter Track 1; MT-003 stays blocked in Track 2 (0/2 merged)
        p1 = json.loads(run_cli(["promote"], env).stdout)
        assert p1["promoted_to_track1"] == ["MT-001", "MT-002"], p1
        st = json.loads(run_cli(["status", "--json"], env).stdout)
        assert [it["id"] for it in st["track2"]] == ["MT-003"], st

        # Check status text formatting
        st_txt = run_cli(["status"], env).stdout
        assert "depends_on=MT-001,MT-002" in st_txt, st_txt

        # Dashboard at 0/2 merged shows both deps
        html0 = rd.render_html(st, [], None)
        assert "waits on MT-001, MT-002" in html0
        assert "wait MT-001+1" in html0
        assert "⛓MT-001,MT-002" in html0

        # 3. Merge ONLY MT-001 -> MT-003 MUST stay blocked in Track 2 (1/2 merged)
        state_path = base / "train" / "state.json"
        st_data = json.loads(state_path.read_text())
        m1 = st_data["track1"].pop(0)
        m1["status"] = "merged"
        st_data["completed"].append(m1)
        state_path.write_text(json.dumps(st_data, indent=2))

        p2 = json.loads(run_cli(["promote"], env).stdout)
        assert p2["promoted_to_track1"] == [], p2
        st = json.loads(run_cli(["status", "--json"], env).stdout)
        assert [it["id"] for it in st["track2"]] == ["MT-003"]
        # Dashboard at 1/2 merged shows ONLY remaining unmerged dep MT-002
        html1 = rd.render_html(st, [], None)
        assert "waits on MT-002" in html1
        assert "waits on MT-001, MT-002" not in html1

        # 4. Merge MT-002 -> MT-003 NOW promotes immediately (2/2 merged)!
        st_data = json.loads(state_path.read_text())
        m2 = st_data["track1"].pop(0)
        m2["status"] = "merged"
        st_data["completed"].append(m2)
        state_path.write_text(json.dumps(st_data, indent=2))

        p3 = json.loads(run_cli(["promote"], env).stdout)
        assert p3["promoted_to_track1"] == ["MT-003"], p3

        # 5. set-deps: update to multiple deps, reject self-dep, and clear -> auto-promotes
        r4 = json.loads(
            run_cli(
                [
                    "enqueue",
                    "--session-id", "sess-4",
                    "--branch", "set-deps-test",
                    "--title", "Set deps test",
                    "--depends-on", "MT-003",
                    "--review-summary", "R1 s4",
                    "--review-summary", "R2 s4",
                    "--no-promote",
                ],
                env,
            ).stdout
        )
        assert r4["item"]["id"] == "MT-004"
        assert r4["item"]["depends_on"] == "MT-003"  # single dep kept as scalar str

        u1 = json.loads(
            run_cli(
                [
                    "set-deps", "MT-004",
                    "--depends-on", "MT-003", "--depends-on", "MT-999", "--no-promote",
                ],
                env,
            ).stdout
        )
        assert u1["depends_on"] == ["MT-003", "MT-999"], u1

        bad = run_cli(
            ["set-deps", "MT-004", "--depends-on", "MT-004"],
            env,
            check=False,
        )
        assert bad.returncode != 0, "Expected self-dependency to fail"

        u2 = json.loads(
            run_cli(["set-deps", "MT-004", "--clear"], env).stdout
        )
        assert u2["depends_on"] is None and u2["promoted_to_track1"] == ["MT-004"], u2
    print("ALL MULTIPLE DEPENDENCIES TESTS PASSED!")


def test_five_slot_session_diversity() -> None:
    """Verify 5-slot Track 1 promotion with max-1-per-session diversity, FIFO fallback, and priority override."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote, m0, _, _ = make_fake_remote(base)
        mod = load_train_module(base / "train", str(remote))
        assert mod.TRACK1_SLOTS == 5
        assert mod.MAX_TRACK1_PER_SESSION == 1
        state = mod.default_state()
        state["master_sha"] = m0

        def mk(iid: str, sid: str, prio: bool = False) -> dict:
            return {
                "id": iid, "session_id": sid, "branch": f"br-{iid}", "title": iid,
                "depends_on": None, "status": "queued", "review_status": "passed",
                "reviews": [{"summary": "r1"}, {"summary": "r2"}], "review_count": 2,
                "priority_override": prio,
            }

        # 3 items from sess-A followed by sess-B, sess-C, sess-D, sess-E -> should promote 1 per session first!
        state["track2"] = [
            mk("MT-001", "sess-A"),
            mk("MT-002", "sess-A"),
            mk("MT-003", "sess-A"),
            mk("MT-004", "sess-B"),
            mk("MT-005", "sess-C"),
            mk("MT-006", "sess-D"),
            mk("MT-007", "sess-E"),
        ]
        promoted = mod.promote_track2_to_track1(state)
        assert promoted == ["MT-001", "MT-004", "MT-005", "MT-006", "MT-007"], promoted
        assert [it["id"] for it in state["track2"]] == ["MT-002", "MT-003"]

        # Pass 2 fallback: when fewer than 5 distinct sessions exist, still fill all 5 slots!
        state2 = mod.default_state()
        state2["master_sha"] = m0
        state2["track2"] = [
            mk("MT-010", "sess-A"),
            mk("MT-011", "sess-A"),
            mk("MT-012", "sess-B"),
            mk("MT-013", "sess-B"),
            mk("MT-014", "sess-B"),
        ]
        p2 = mod.promote_track2_to_track1(state2)
        assert p2 == ["MT-010", "MT-012", "MT-011", "MT-013", "MT-014"], p2
    print("ALL 5-SLOT SESSION DIVERSITY TESTS PASSED!")


def test_train_car_folding_and_dep_rewiring() -> None:
    """Verify train.py fold absorbs Track 2 members, keeps earliest FIFO pos, and rewires downstream deps."""
    import render_dashboard as rd

    train_py = str(Path(__file__).resolve().parent / "train.py")

    def run_cli(cli_args, env_extra, check=True):
        return subprocess.run(
            ["python3", train_py, *cli_args],
            env={**os.environ, **env_extra},
            check=check,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )

    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        env = {
            "TERSUS_TRAIN_DIR": str(base / "train"),
            "TERSUS_REMOTE_URL": str(base / "remote.git"),
            "TERSUS_SKIP_DASHBOARD": "1",
        }
        # Enqueue MT-001 (external dep), MT-002, MT-003 (depends on MT-002), MT-004 (other session), MT-005 (depends on MT-003)
        for spec in [
            ("sess-ext", "ext-root", None),
            ("sess-a", "part-1", "MT-001"),
            ("sess-a", "part-2", "MT-002"),
            ("sess-b", "other-pr", None),
            ("sess-a", "downstream", "MT-003"),
        ]:
            cmd = [
                "enqueue", "--session-id", spec[0], "--branch", spec[1], "--title", spec[1],
                "--review-summary", f"R1 {spec[1]}", "--review-summary", f"R2 {spec[1]}", "--no-promote",
            ]
            if spec[2]:
                cmd += ["--depends-on", spec[2]]
            run_cli(cmd, env)

        # Fold MT-002 + MT-003 into MT-010 -> placed at pos #2 (earliest member), external dep MT-001 kept,
        # internal dep MT-002 absorbed, and MT-005's depends_on rewired from MT-003 -> MT-010!
        fres = json.loads(
            run_cli(
                [
                    "fold",
                    "--car-id", "MT-010",
                    "--members", "MT-002,MT-003",
                    "--session-id", "sess-a",
                    "--branch", "car-parts-1-2",
                    "--title", "Folded car: part-1 + part-2",
                    "--car-review-summary", "Car-level AGENTS.md & cross-PR review PASS",
                    "--no-promote",
                ],
                env,
            ).stdout
        )
        assert fres["car"]["id"] == "MT-010"
        assert fres["car"]["folded_items"] == ["MT-002", "MT-003"]
        assert fres["car"]["logical_pr_count"] == 2
        assert fres["car"]["depends_on"] == "MT-001"
        assert fres["rewired_dependents"] == ["MT-005"]

        st = json.loads(run_cli(["status", "--json"], env).stdout)
        t2_ids = [it["id"] for it in st["track2"]]
        assert t2_ids == ["MT-001", "MT-010", "MT-004", "MT-005"], t2_ids
        mt5 = next(it for it in st["track2"] if it["id"] == "MT-005")
        assert mt5["depends_on"] == "MT-010", mt5

        html = rd.render_html(st, [], None)
        assert "2 PRs" in html
        assert "TRACK 1 · 5 SESSION-DIVERSE SLOTS" in html
    print("ALL TRAIN-CAR FOLDING & DEP REWIRING TESTS PASSED!")


def test_track15_conflict_precheck() -> None:
    """Verify Track 1.5 git merge-tree conflict detection over staged Track 2 bundles."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote, m0, _, _ = make_fake_remote(base)
        train_dir = base / "train"
        mod = load_train_module(train_dir, str(remote))
        mod.ensure_mirror()
        state = mod.load_state()
        mod.sync_master(state, skip_seeds=True)

        work = base / "work"
        # Build two branches from m0: clean-br (touches clean.txt) and conflict-br (modifies README.md)
        run(["git", "checkout", "-b", "clean-br", m0], cwd=work)
        (work / "clean.txt").write_text("clean\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "clean change"], cwd=work)
        st_c = train_dir / "staging" / "MT-001"
        st_c.mkdir(parents=True)
        run(["git", "bundle", "create", str(st_c / "pr.bundle"), f"{m0}..refs/heads/clean-br"], cwd=work)

        run(["git", "checkout", "-b", "conflict-br", m0], cwd=work)
        (work / "README.md").write_text("branch side edit\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "conflict change"], cwd=work)
        st_x = train_dir / "staging" / "MT-002"
        st_x.mkdir(parents=True)
        run(["git", "bundle", "create", str(st_x / "pr.bundle"), f"{m0}..refs/heads/conflict-br"], cwd=work)

        # Advance master with a conflicting README.md edit
        run(["git", "checkout", "master"], cwd=work)
        (work / "README.md").write_text("master side edit\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "master readme edit"], cwd=work)
        run(["git", "push", "origin", "master"], cwd=work)
        mod.sync_master(state, skip_seeds=True)

        state["track2"] = [
            {"id": "MT-001", "session_id": "s1", "branch": "clean-br", "title": "c", "depends_on": None, "review_status": "passed", "reviews": [{"summary": "r1"}, {"summary": "r2"}], "review_count": 2},
            {"id": "MT-002", "session_id": "s2", "branch": "conflict-br", "title": "x", "depends_on": None, "review_status": "passed", "reviews": [{"summary": "r1"}, {"summary": "r2"}], "review_count": 2},
        ]
        res = mod.precheck_track2(state, depth=8, emit_messages=True)
        assert res["checked"] == 2, res
        assert [c["id"] for c in res["conflicts"]] == ["MT-002"], res
        assert state["track2"][0]["precheck_conflict"] is False
        assert state["track2"][1]["precheck_conflict"] is True
        assert len(res["messages"]) == 1 and res["messages"][0]["kind"] == "prewarm" and res["messages"][0]["item_id"] == "MT-002"
    print("ALL TRACK 1.5 CONFLICT PRECHECK TESTS PASSED!")


def test_codex_precheck_and_t0_spec_unlock() -> None:
    """Verify Codex-before-CI precheck priority, label removal without re-push, and immediate t=0 spec_rebase."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote, m0, _, _ = make_fake_remote(base)
        train_dir = base / "train"
        mod = load_train_module(train_dir, str(remote))
        mod.ensure_mirror()
        state = mod.load_state()
        mod.sync_master(state, skip_seeds=True)

        work = base / "work"
        run(["git", "checkout", "-b", "feat-pre", m0], cwd=work)
        (work / "pre.txt").write_text("pre\n")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "pre"], cwd=work)
        h_pre = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()
        st_pre = train_dir / "staging" / "MT-002"
        st_pre.mkdir(parents=True)
        run(["git", "bundle", "create", str(st_pre / "pr.bundle"), f"{m0}..refs/heads/feat-pre"], cwd=work)

        # MT-001 validated earlier (no precheck), MT-002 validated later BUT Codex-precheck CLEAN!
        item1 = {
            "id": "MT-001", "session_id": "s1", "branch": "feat-1", "title": "F1",
            "status": "validated", "base_sha": m0, "head_sha": "1" * 40,
            "validated_at": "2026-12-26T10:00:00Z", "validated_summary": "",
        }
        item2 = {
            "id": "MT-002", "session_id": "s2", "branch": "feat-pre", "title": "F2",
            "status": "validated", "base_sha": m0, "head_sha": h_pre,
            "validated_at": "2026-12-26T10:05:00Z", "validated_summary": "",
            "codex_precheck_sha": h_pre, "codex_precheck_status": "clean",
            "pr_number": 900, "existing_pr": 900, "pr_url": "https://github.com/weirdev/tersus/pull/900",
        }
        state["track1"] = [item1, item2]

        cmds_called: list[list[str]] = []
        orig_run_cmd = mod.run_cmd

        def fake_run_cmd(args, **kwargs):
            if args[0] == "gh" or (args[0] == "git" and "push" in args):
                cmds_called.append(list(args))
                return subprocess.CompletedProcess(args, 0, stdout="", stderr="")
            return orig_run_cmd(args, **kwargs)

        fake_pr = {
            "number": 900, "url": "https://github.com/weirdev/tersus/pull/900",
            "isDraft": False, "title": "F2", "headRefOid": h_pre, "baseRefName": "master",
            "labels": [{"name": "codex-precheck"}],
        }
        with mock.patch.object(mod, "run_cmd", side_effect=fake_run_cmd), \
             mock.patch.object(mod, "find_open_pr_for_branch", return_value=fake_pr), \
             mock.patch.object(mod, "upload_needed_seeds", return_value=[]), \
             mock.patch.object(mod, "prepare_speculative_cache", return_value={"head_sha": h_pre}):
            res = mod.publish_item(state, None, cancel_stale=False)

        assert res["published"] is True and res["item_id"] == "MT-002", res
        assert item2["last_codex_status"] == "clean", "Prechecked PR must enter published with last_codex_status=clean at t=0"
        assert not any("push" in c for c in cmds_called), f"Should not re-push identical precheck SHA: {cmds_called}"
        assert any("--remove-label" in c and "codex-precheck" in c for c in cmds_called), cmds_called
        assert not any("comment" in c for c in cmds_called), "Should not re-trigger @codex review on already-clean head"

        # Immediately at t=0, MT-001 armed onto h_pre gets spec_rebase without waiting for Codex!
        item1["spec_target_item_id"] = "MT-002"
        item1["spec_target_sha"] = h_pre
        item1["spec_status"] = "needs_rebase"
        msgs = mod.build_pending_messages(state, None)
        assert len(msgs) == 1 and msgs[0]["kind"] == "spec_rebase" and msgs[0]["item_id"] == "MT-001", msgs
    print("ALL CODEX-PRECHECK & T=0 SPEC UNLOCK TESTS PASSED!")


def test_select_caches_to_prune():
    with tempfile.TemporaryDirectory() as td:
        mod = load_train_module(Path(td) / "train", "https://example.invalid/repo.git")
        caches = [
            {"id": 1, "key": "native-base-v5-Linux-old", "size_in_bytes": 1_800_000_000, "last_accessed_at": "2026-12-26T20:00:00Z"},
            {"id": 2, "key": "native-base-v6-Linux-c1-h1", "size_in_bytes": 15_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 3, "key": "native-base-v6-Linux-c1-h2", "size_in_bytes": 15_000_000, "last_accessed_at": "2026-12-26T22:00:00Z"},
            {"id": 4, "key": "native-base-v6-Linux-c1-h3", "size_in_bytes": 15_000_000, "last_accessed_at": "2026-12-26T21:00:00Z"},
            {"id": 5, "key": "native-base-v6-Linux-c1-h4", "size_in_bytes": 15_000_000, "last_accessed_at": "2026-12-26T19:00:00Z"},
            {"id": 6, "key": "seeds-v2-Linux-s1", "size_in_bytes": 20_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 7, "key": "seeds-v2-Linux-s2", "size_in_bytes": 20_000_000, "last_accessed_at": "2026-12-26T22:00:00Z"},
            {"id": 8, "key": "seeds-v2-Linux-s3", "size_in_bytes": 20_000_000, "last_accessed_at": "2026-12-26T21:00:00Z"},
            {"id": 9, "key": "seeds-v2-Linux-s4", "size_in_bytes": 20_000_000, "last_accessed_at": "2026-12-26T18:00:00Z"},
            {"id": 10, "key": "native-verdicts-v5-Linux-corpus7-1-aaa", "size_in_bytes": 2_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 11, "key": "native-verdicts-v5-Linux-corpus7-1-bbb", "size_in_bytes": 2_000_000, "last_accessed_at": "2026-12-26T22:00:00Z"},
            {"id": 12, "key": "native-verdicts-v5-Linux-corpus7-1-ccc", "size_in_bytes": 2_000_000, "last_accessed_at": "2026-12-26T21:00:00Z"},
            {"id": 13, "key": "native-verdicts-v4-Linux-corpus9-1-old", "size_in_bytes": 2_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 14, "key": "native-verdicts-v5-Linux-integration-heavy-b1-aaa", "size_in_bytes": 5_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 15, "key": "native-compiler-v1-Linux-c1-h1", "size_in_bytes": 8_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 16, "key": "native-thinlto-v1-Linux-c1-h1", "size_in_bytes": 31_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
            {"id": 17, "key": "native-verdicts-v5-Linux-bootstrap-frontend-aaa", "size_in_bytes": 4_000_000, "last_accessed_at": "2026-12-26T23:00:00Z"},
        ]
        kept, to_del = mod.select_caches_to_prune(caches)
        kept_ids = {c["id"] for c in kept}
        del_ids = [c["id"] for c in to_del]
        assert kept_ids == {2, 3, 4, 6, 7, 8, 10, 11, 14, 15, 16, 17}, kept_ids
        assert set(del_ids) == {1, 5, 9, 12, 13}, del_ids
        assert del_ids[0] == 1  # largest first (obsolete native-base-v5)
    print("ALL GITHUB CACHE PRUNER TESTS PASSED!")


def test_track15_codex_precheck():
    from unittest import mock

    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        remote = base / "remote.git"
        work = base / "work"
        run(["git", "init", "--bare", str(remote)])
        run(["git", "clone", str(remote), str(work)])
        run(["git", "config", "user.email", "test@example.com"], cwd=work)
        run(["git", "config", "user.name", "Test"], cwd=work)
        (work / ".github" / "workflows").mkdir(parents=True)
        (work / ".github" / "workflows" / "ci.yml").write_text(
            "if: !contains(github.event.pull_request.labels.*.name, 'codex-precheck')\n",
            encoding="utf-8",
        )
        (work / "tersus" / "bootstrap").mkdir(parents=True)
        (work / "tersus" / "bootstrap" / "tersus.sha256").write_text("0" * 64 + "\n", encoding="utf-8")
        (work / "tersus" / "bootstrap" / "runtime.sha256").write_text("1" * 64 + "\n", encoding="utf-8")
        (work / "shared.txt").write_text("base\n", encoding="utf-8")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "base"], cwd=work)
        run(["git", "branch", "-M", "master"], cwd=work)
        m0 = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Clean Track 2 candidate (disjoint file)
        run(["git", "checkout", "-b", "t2-clean", m0], cwd=work)
        (work / "clean_feat.txt").write_text("clean\n", encoding="utf-8")
        run(["git", "add", "clean_feat.txt"], cwd=work)
        run(["git", "commit", "-m", "clean feat"], cwd=work)
        h_clean = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Conflicting Track 2 candidate (modifies shared.txt differently from m1)
        run(["git", "checkout", "-b", "t2-conflict", m0], cwd=work)
        (work / "shared.txt").write_text("conflict-branch\n", encoding="utf-8")
        run(["git", "add", "shared.txt"], cwd=work)
        run(["git", "commit", "-m", "conflict feat"], cwd=work)
        h_conf = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Advance master on shared.txt
        run(["git", "checkout", "master"], cwd=work)
        (work / "shared.txt").write_text("master-v2\n", encoding="utf-8")
        run(["git", "add", "shared.txt"], cwd=work)
        run(["git", "commit", "-m", "master v2"], cwd=work)
        m1 = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()
        run(["git", "push", "origin", "master"], cwd=work)

        mod = load_train_module(base / "train", str(remote))
        mod.ensure_mirror()
        state = mod.default_state()
        mod.sync_master(state, skip_seeds=True)
        assert state["master_sha"] == m1

        for item_id, br in (("MT-010", "t2-conflict"), ("MT-011", "t2-clean")):
            sdir = mod.STAGING_DIR / item_id
            sdir.mkdir(parents=True, exist_ok=True)
            run(["git", "bundle", "create", str(sdir / "pr.bundle"), f"{m0}..refs/heads/{br}"], cwd=work)

        t2_conf = {
            "id": "MT-010", "session_id": "s1", "branch": "t2-conflict", "title": "Conflicting",
            "status": "queued", "review_status": "passed", "review_count": 2,
            "reviews": [{"summary": "r1"}, {"summary": "r2"}],
            "base_sha": m0, "head_sha": h_conf, "depends_on": None,
        }
        t2_clean = {
            "id": "MT-011", "session_id": "s2", "branch": "t2-clean", "title": "Clean",
            "status": "queued", "review_status": "passed", "review_count": 2,
            "reviews": [{"summary": "r1"}, {"summary": "r2"}],
            "base_sha": m0, "head_sha": h_clean, "depends_on": None,
        }
        state["track2"] = [t2_conf, t2_clean]

        cmds_called: list[list[str]] = []
        orig_run_cmd = mod.run_cmd

        pr_seq = [910, 911]

        def fake_run_cmd(args, **kwargs):
            if args[0] == "gh" or (args[0] == "git" and "push" in args):
                cmds_called.append(list(args))
                if args[:3] == ["gh", "pr", "create"]:
                    num = pr_seq.pop(0)
                    return subprocess.CompletedProcess(args, 0, stdout=f"https://github.com/weirdev/tersus/pull/{num}\n", stderr="")
                return subprocess.CompletedProcess(args, 0, stdout="", stderr="")
            return orig_run_cmd(args, **kwargs)

        def fake_fetch_pr(pr_num):
            hsha = h_conf if pr_num == 910 else h_clean
            return {
                "state": "OPEN",
                "url": f"https://github.com/weirdev/tersus/pull/{pr_num}",
                "headRefOid": hsha,
                "comments": {"nodes": []},
                "reviewThreads": {
                    "nodes": [
                        {
                            "id": f"PRRT_t15_{pr_num}",
                            "isResolved": False,
                            "isOutdated": False,
                            "comments": {
                                "nodes": [
                                    {
                                        "path": "clean_feat.txt",
                                        "line": 1,
                                        "author": {"login": "chatgpt-codex-connector"},
                                        "body": "P1 finding on Track 1.5",
                                    }
                                ]
                            },
                        }
                    ]
                },
            }

        with mock.patch.object(mod, "run_cmd", side_effect=fake_run_cmd), \
             mock.patch.object(mod, "find_open_pr_for_branch", return_value=None), \
             mock.patch.object(mod, "ensure_codex_precheck_label", return_value=None), \
             mock.patch.object(mod, "fetch_pr_graphql", side_effect=fake_fetch_pr):
            findings = mod.poll_codex_precheck_slots(state)

        assert t2_conf.get("precheck_conflict") is True and t2_conf.get("pr_number") == 910, t2_conf
        assert t2_conf.get("precheck_base_branch") == "precheck-base/MT-010", t2_conf
        assert t2_clean["pr_number"] == 911 and t2_clean["codex_precheck_track"] == "track2", t2_clean
        assert t2_clean["status"] == "queued", "Track 1.5 findings must keep Track 2 status=queued"
        assert t2_clean["codex_precheck_status"] == "findings", t2_clean
        assert len(findings) == 2 and all(f["track"] == "track2" for f in findings), findings
        assert any("--label" in c and "codex-precheck" in c for c in cmds_called), cmds_called
        assert any("--base" in c and "precheck-base/MT-010" in c for c in cmds_called), cmds_called

        msgs = mod.build_pending_messages(state, findings)
        assert len(msgs) == 2 and all(m["kind"] == "fix" for m in msgs), msgs
        assert "Track 1.5 Codex Precheck" in msgs[0]["body"] and "no `NEEDS_EDITS` yield needed" in msgs[0]["body"], msgs[0]["body"]
    print("ALL TRACK 1.5 CODEX PRECHECK TESTS PASSED!")


def test_dynamic_track1_repair_exemption():
    import train as mod
    with tempfile.TemporaryDirectory() as td:
        mod.EVENTS_FILE = Path(td) / "events.jsonl"
        state = {
            "master_sha": "a" * 40,
            "active_item_id": None,
            "track1": [
                {"id": "MT-001", "session_id": "s1", "branch": "b1", "status": "needs_fix", "review_count": 2, "review_status": "passed"},
                {"id": "MT-002", "session_id": "s2", "branch": "b2", "status": "needs_rebase", "pinned_repair": True, "review_count": 2, "review_status": "passed"},
                {"id": "MT-003", "session_id": "s3", "branch": "b3", "status": "rebasing", "review_count": 2, "review_status": "passed"},
            ],
            "track2": [
                {"id": f"MT-{i:03d}", "session_id": f"s{i}", "branch": f"b{i}", "status": "queued", "review_count": 2, "reviews": [{"summary": "r1"}, {"summary": "r2"}], "review_status": "passed", "depends_on": None}
                for i in range(4, 16)
            ],
            "completed": [],
        }
        promoted = mod.promote_track2_to_track1(state)
        # 2 repair slots (MT-001 needs_fix, MT-002 pinned_repair) + 1 active (MT-003) -> promotes 4 more to reach 5 active (7 total <= 12 max)
        assert promoted == ["MT-004", "MT-005", "MT-006", "MT-007"], promoted
        assert mod._active_track1_count(state) == 5, mod._active_track1_count(state)
        assert len(state["track1"]) == 7, len(state["track1"])
        # Adding 6 more needs_fix slots still promotes up to TRACK1_MAX_TOTAL=12 without starving healthy racing!
        for k in range(2, 7):
            state["track1"][k]["status"] = "needs_fix"
        promoted2 = mod.promote_track2_to_track1(state)
        assert len(state["track1"]) == mod.TRACK1_MAX_TOTAL, (len(state["track1"]), promoted2)
        assert mod._active_track1_count(state) == 5, mod._active_track1_count(state)
    print("ALL DYNAMIC TRACK 1 REPAIR EXEMPTION TESTS PASSED!")


def test_post_findings_codex_precheck_gate():
    import train as mod
    from unittest import mock

    master = "a" * 40
    dirty_item = {
        "id": "MT-100",
        "session_id": "s1",
        "branch": "fix-after-codex",
        "title": "Fix after Codex",
        "status": "validated",
        "base_sha": master,
        "head_sha": "1" * 40,
        "validated_at": "2026-12-28T00:00:00Z",
        "had_codex_findings": True,
        "codex_precheck_sha": "0" * 40,
        "codex_precheck_status": "findings",
        "review_count": 2,
        "review_status": "passed",
    }
    clean_item = {
        "id": "MT-101",
        "session_id": "s2",
        "branch": "clean-branch",
        "title": "Clean PR",
        "status": "validated",
        "base_sha": master,
        "head_sha": "2" * 40,
        "validated_at": "2026-12-28T00:01:00Z",
        "review_count": 2,
        "review_status": "passed",
    }
    state = {"master_sha": master, "active_item_id": None, "track1": [dirty_item, clean_item], "track2": [], "completed": []}
    with mock.patch.object(mod, "ci_supports_codex_precheck", return_value=True), \
         mock.patch.object(mod, "open_codex_precheck_pr", return_value={"prechecked": True, "item_id": "MT-100"}) as m_pre:
        # Explicit publish of MT-100 must gate on 0-runner codex-precheck instead of active CI
        res = mod.publish_item(state, "MT-100")
        assert res["published"] is False and res["reason"] == "awaiting_codex_precheck", res
        assert m_pre.call_count == 1
        assert state["active_item_id"] is None

        # Tree-SHA exact match clears the gate (for <1s reparented heads!)
        dirty_item["codex_precheck_status"] = "clean"
        dirty_item["codex_precheck_tree_sha"] = "t" * 40
        with mock.patch.object(mod, "_commit_tree_sha", return_value="t" * 40):
            assert mod._requires_codex_precheck_before_ci(state, dirty_item) is False
        with mock.patch.object(mod, "_commit_tree_sha", return_value="x" * 40):
            assert mod._requires_codex_precheck_before_ci(state, dirty_item) is True
    print("ALL POST-FINDINGS CODEX PRECHECK GATE TESTS PASSED!")


def test_targeted_stage_b_checks():
    import train as mod
    from unittest import mock

    it = {"id": "MT-200", "branch": "mir-change", "base_sha": "a" * 40, "head_sha": "b" * 40}
    with mock.patch.object(mod, "_item_changed_paths", return_value=["tersus/lib/mir/reachability/prune.tersus"]), \
         mock.patch.object(mod, "compute_delta_tests", return_value=[]):
        msg = mod._format_rebase_message(it, "a" * 40, Path("/tmp/cache"), slot=1, total_slots=6)
        assert "Slot 1/6" in msg, msg
        assert "perf_guard.py check-alloc" in msg, msg
        assert "protected_payload_units.tersus" in msg, msg
        assert "summarize-unit emitter" in msg, msg
        assert "**DO NOT run** full 16-shard corpus, `ab`" in msg, msg

    with mock.patch.object(mod, "_item_changed_paths", return_value=["tersus/lib/std/io.tersus"]), \
         mock.patch.object(mod, "compute_delta_tests", return_value=[]):
        msg2 = mod._format_rebase_message(it, "a" * 40, Path("/tmp/cache"), slot=2, total_slots=5)
        assert "protected_payload_units.tersus" not in msg2, msg2
        assert "--freestanding-checked test --unit" in msg2, msg2
        assert "**DO NOT run** full 16-shard corpus, `check-alloc`" in msg2, msg2
    print("ALL TARGETED STAGE B CHECKS TESTS PASSED!")


if __name__ == "__main__":
    test_full_lifecycle()
    test_speculative_rebasing()
    test_review_gate()
    test_dashboard_session_queues()
    test_hold_merge_blocks_track1_and_publish()
    test_session_title_resolution()
    test_preflight_guards_and_delta_tests()
    test_codex_credit_limit_waiver()
    test_multiple_dependencies()
    test_five_slot_session_diversity()
    test_train_car_folding_and_dep_rewiring()
    test_track15_conflict_precheck()
    test_codex_precheck_and_t0_spec_unlock()
    test_select_caches_to_prune()
    test_track15_codex_precheck()
    test_dynamic_track1_repair_exemption()
    test_post_findings_codex_precheck_gate()
    test_targeted_stage_b_checks()
