#!/usr/bin/env python3
"""
Tests for import_handoff.py (stdlib unittest only).
Run with: python3 -B test_import_handoff.py
"""

from __future__ import annotations

import contextlib
import copy
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

TEST_TRAIN_DIR = Path(tempfile.mkdtemp(prefix="import-handoff-test-"))
os.environ["TERSUS_TRAIN_DIR"] = str(TEST_TRAIN_DIR)
os.environ["TERSUS_DISABLE_AUTO_DASHBOARD"] = "1"
sys.path.insert(0, str(Path(__file__).resolve().parent))

import train  # noqa: E402
import import_handoff as ih  # noqa: E402


def _item(**overrides: Any) -> dict[str, Any]:
    base = {
        "id": "MT-10",
        "session_short": "abcd1234",
        "session_topic": "Test session",
        "branch": "feature-ten",
        "title": "Feature ten",
        "status": "queued",
        "depends_on": None,
        "hold_merge": False,
        "fast_track": False,
        "logical_pr_count": 1,
        "folded_items": None,
        "review_status": "passed",
        "review_count": 2,
        "base_sha": "a" * 40,
        "head_sha": "b" * 40,
        "pr_number": None,
        "pr_url": None,
        "codex_precheck_status": None,
        "handoff_branch": "handoff/mt/MT-10-feature-ten",
        "handoff_sha": "b" * 40,
        "notes": "",
    }
    base.update(overrides)
    return base


def _completed(item_id: str = "MT-5", **overrides: Any) -> dict[str, Any]:
    base = {
        "id": item_id,
        "branch": "done-five",
        "pr_number": 100,
        "merge_commit_sha": "c" * 40,
        "merged_at": "2026-12-31T02:03:40Z",
        "logical_pr_count": 1,
    }
    base.update(overrides)
    return base


def _handoff(track1: list | None = None, track2: list | None = None, recent: list | None = None) -> dict[str, Any]:
    return {
        "schema": "tersus-merge-train-handoff-v1",
        "generated_at": "2027-01-01T04:50:15Z",
        "repo": "weirdev/tersus",
        "master_sha": "d" * 40,
        "master_tersus_pin": "e" * 64,
        "master_runtime_pin": "f" * 64,
        "active_item_id": None,
        "next_seq": 20,
        "completed_merges_count": 1,
        "track1": track1 or [],
        "track2": track2 or [],
        "recent_completed": recent or [],
        "remote_handoff_branches": {},
    }


class ImportHandoffTests(unittest.TestCase):
    def setUp(self) -> None:
        for path in (train.STATE_FILE, train.LOCK_FILE):
            if path.exists():
                path.unlink()
        self.work = Path(tempfile.mkdtemp(prefix="case-", dir=TEST_TRAIN_DIR))

    def tearDown(self) -> None:
        shutil.rmtree(self.work, ignore_errors=True)

    def write_handoff(self, data: dict[str, Any] | str) -> Path:
        path = self.work / "handoff.json"
        if isinstance(data, str):
            path.write_text(data, encoding="utf-8")
        else:
            path.write_text(json.dumps(data), encoding="utf-8")
        return path

    def run_main(self, argv: list[str]) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = ih.main(argv)
        return code, out.getvalue(), err.getvalue()

    def test_happy_path_writes_expected_state(self) -> None:
        handoff = _handoff(
            track1=[
                _item(
                    id="MT-1",
                    branch="rebase-one",
                    status="needs_rebase",
                    fast_track=True,
                    codex_precheck_status="findings",
                    pr_number=861,
                    pr_url="https://github.com/weirdev/tersus/pull/861",
                    depends_on="MT-5",
                    review_count=2,
                    handoff_branch="handoff/mt/MT-1",
                )
            ],
            track2=[
                _item(id="MT-2", branch="queued-two", depends_on=["MT-1", "MT-5"], codex_precheck_status="clean"),
                _item(id="MT-3", branch="queued-three", depends_on="MT-2", review_count=1, review_status="pending"),
            ],
            recent=[_completed("MT-5")],
        )
        path = self.write_handoff(handoff)

        code, out, err = self.run_main([str(path)])
        self.assertEqual(code, 0, err)
        state = train.load_state()

        self.assertEqual(state["next_seq"], 20)
        self.assertIsNone(state["master_sha"])
        self.assertIsNone(state["master_tersus_pin"])
        self.assertIsNone(state["master_runtime_pin"])
        self.assertIsNone(state["active_item_id"])
        self.assertEqual([it["id"] for it in state["track1"]], ["MT-1"])
        self.assertEqual([it["id"] for it in state["track2"]], ["MT-2", "MT-3"])

        t1 = state["track1"][0]
        self.assertEqual(t1["status"], "needs_rebase")
        self.assertEqual(t1["session_id"], "abcd1234")
        self.assertEqual(t1["session_title"], "Test session")
        self.assertEqual(t1["pr_number"], 861)
        self.assertEqual(t1["existing_pr"], 861)
        self.assertEqual(t1["depends_on"], "MT-5")
        self.assertIs(t1["priority_override"], True)
        self.assertIs(t1["had_codex_findings"], True)
        self.assertEqual(t1["head_sha"], t1["handoff_sha"])
        self.assertIsNone(t1["validated_at"])

        t2 = state["track2"][0]
        self.assertEqual(t2["depends_on"], ["MT-1", "MT-5"])
        self.assertNotIn("priority_override", t2)
        self.assertNotIn("had_codex_findings", t2)
        self.assertIsNone(t2["codex_triggered_for_sha"])
        self.assertTrue(train.is_review_ready(t2))
        self.assertEqual(len(t2["reviews"]), 2)
        self.assertIn("Carried over from the merge-train handoff", t2["reviews"][0]["summary"])

        self.assertEqual([it["id"] for it in state["completed"]], ["MT-5"])
        self.assertEqual(state["completed"][0]["status"], "merged")
        self.assertIn(f"wrote {train.STATE_FILE}", out)

    def test_review_readiness_follows_review_count(self) -> None:
        handoff = _handoff(
            track2=[
                _item(id="MT-11", branch="two-reviews", review_count=2, review_status="passed"),
                _item(id="MT-12", branch="one-review", review_count=1, review_status="passed"),
                _item(id="MT-13", branch="pending-review", review_count=0, review_status="pending"),
            ]
        )
        code, _, err = self.run_main([str(self.write_handoff(handoff))])
        self.assertEqual(code, 0, err)
        by_id = {it["id"]: it for it in train.load_state()["track2"]}
        self.assertTrue(train.is_review_ready(by_id["MT-11"]))
        self.assertFalse(train.is_review_ready(by_id["MT-12"]))
        self.assertEqual(train.item_review_count(by_id["MT-12"]), 1)
        self.assertFalse(train.is_review_ready(by_id["MT-13"]))
        self.assertEqual(by_id["MT-13"]["reviews"], [])

    def test_missing_dependency_is_refused_and_lists_all(self) -> None:
        handoff = _handoff(
            track2=[
                _item(id="MT-20", branch="a", depends_on="MT-999"),
                _item(id="MT-21", branch="b", depends_on=["MT-998", "MT-21x"]),
            ]
        )
        code, _, err = self.run_main([str(self.write_handoff(handoff))])
        self.assertEqual(code, 1)
        self.assertIn("MT-20 depends on MT-999", err)
        self.assertIn("MT-21 depends on MT-998", err)
        self.assertIn("MT-21 depends on MT-21x", err)
        self.assertFalse(train.STATE_FILE.exists())

    def test_merged_ids_satisfy_dependencies(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-30", branch="c", depends_on="MT-31")])
        code, _, err = self.run_main([str(self.write_handoff(handoff)), "--merged-ids", "MT-31"])
        self.assertEqual(code, 0, err)
        state = train.load_state()
        asserted = state["completed"][0]
        self.assertEqual(asserted["id"], "MT-31")
        self.assertEqual(asserted["status"], "merged")
        self.assertIn("--merged-ids", asserted["notes"])
        self.assertEqual(train.pending_dependencies(state, state["track2"][0]), [])

    def test_merged_id_that_is_queued_is_refused(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-40", branch="d")])
        code, _, err = self.run_main([str(self.write_handoff(handoff)), "--merged-ids", "MT-40"])
        self.assertEqual(code, 1)
        self.assertIn("also queued", err)
        self.assertFalse(train.STATE_FILE.exists())

    def test_non_empty_state_is_refused_and_untouched(self) -> None:
        existing = train.default_state()
        existing["track2"] = [_item(id="MT-50", branch="existing")]
        train.save_state(existing)
        before = train.STATE_FILE.read_text(encoding="utf-8")

        code, _, err = self.run_main([str(self.write_handoff(_handoff(track2=[_item(id="MT-51", branch="new")])))])
        self.assertEqual(code, 1)
        self.assertIn("not empty", err)
        self.assertEqual(train.STATE_FILE.read_text(encoding="utf-8"), before)

    def test_wrong_schema_is_refused(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-60", branch="e")])
        handoff["schema"] = "tersus-merge-train-handoff-v2"
        code, _, err = self.run_main([str(self.write_handoff(handoff))])
        self.assertEqual(code, 1)
        self.assertIn("unsupported schema", err)
        self.assertFalse(train.STATE_FILE.exists())

    def test_unexpected_track2_status_is_refused(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-61", branch="f", status="needs_fix")])
        code, _, err = self.run_main([str(self.write_handoff(handoff))])
        self.assertEqual(code, 1)
        self.assertIn("track2 status must be 'queued'", err)

    def test_track1_status_must_be_repair_state(self) -> None:
        handoff = _handoff(track1=[_item(id="MT-62", branch="g", status="queued")])
        code, _, err = self.run_main([str(self.write_handoff(handoff))])
        self.assertEqual(code, 1)
        self.assertIn("track1 status must be one of", err)

    def test_head_sha_mismatch_is_refused(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-63", branch="h", head_sha="1" * 40)])
        code, _, err = self.run_main([str(self.write_handoff(handoff))])
        self.assertEqual(code, 1)
        self.assertIn("differs from handoff_sha", err)

    def test_missing_field_is_refused(self) -> None:
        item = _item(id="MT-64", branch="i")
        del item["title"]
        code, _, err = self.run_main([str(self.write_handoff(_handoff(track2=[item])))])
        self.assertEqual(code, 1)
        self.assertIn("missing field(s): title", err)

    def test_dry_run_writes_nothing(self) -> None:
        handoff = _handoff(
            track2=[_item(id="MT-70", branch="j", depends_on="MT-71")],
            recent=[_completed("MT-71")],
        )
        code, out, err = self.run_main([str(self.write_handoff(handoff)), "--dry-run"])
        self.assertEqual(code, 0, err)
        self.assertIn("dry run: nothing written", out)
        self.assertIn("track2: 1 item(s)", out)
        self.assertFalse(train.STATE_FILE.exists())
        self.assertFalse(train.LOCK_FILE.exists())

    def test_dry_run_reports_missing_dependencies_without_writing(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-72", branch="k", depends_on="MT-73")])
        code, _, err = self.run_main([str(self.write_handoff(handoff)), "--dry-run"])
        self.assertEqual(code, 1)
        self.assertIn("MT-72 depends on MT-73", err)
        self.assertFalse(train.STATE_FILE.exists())

    def test_imported_completed_items_do_not_trigger_merged_notifications(self) -> None:
        handoff = _handoff(
            track2=[_item(id="MT-90", branch="p")],
            recent=[_completed("MT-91", merge_commit_sha="9" * 40)],
        )
        state, _ = ih.build_state(copy.deepcopy(handoff), ["MT-92"], train.default_state())
        state["master_sha"] = "d" * 40  # in memory only; build_pending_messages reads it

        messages = train.build_pending_messages(state, None)
        self.assertEqual([m for m in messages if m["kind"] == "merged"], [])
        self.assertIn(f"merged:MT-91:{'9' * 40}", state["sent_notifications"])
        self.assertIn("merged:MT-92:merged", state["sent_notifications"])

        # Control: with the pre-population removed, the same completed items are announced.
        state["sent_notifications"] = {}
        control = train.build_pending_messages(state, None)
        self.assertEqual(sorted(m["item_id"] for m in control if m["kind"] == "merged"), ["MT-91", "MT-92"])

    def test_existing_sent_notifications_are_kept(self) -> None:
        existing = train.default_state()
        existing["sent_notifications"] = {"rebase:MT-1:abc": "2026-12-01T00:00:00Z"}
        state, _ = ih.build_state(
            copy.deepcopy(_handoff(recent=[_completed("MT-3")])), [], existing
        )
        self.assertEqual(state["sent_notifications"]["rebase:MT-1:abc"], "2026-12-01T00:00:00Z")
        self.assertIn(f"merged:MT-3:{'c' * 40}", state["sent_notifications"])

    def test_pending_dependencies_are_summarized(self) -> None:
        handoff = _handoff(track2=[_item(id="MT-80", branch="l"), _item(id="MT-81", branch="m", depends_on="MT-80")])
        state, summary = ih.build_state(copy.deepcopy(handoff), [], train.default_state())
        self.assertEqual(summary["pending_dependencies"], {"MT-81": ["MT-80"]})
        self.assertEqual(state["next_seq"], 20)


if __name__ == "__main__":
    try:
        unittest.main(verbosity=2)
    finally:
        shutil.rmtree(TEST_TRAIN_DIR, ignore_errors=True)
