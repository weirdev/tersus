#!/usr/bin/env python3
"""Unit tests for scripts/bench_native_groups.py (no compiler invocation required)."""

from __future__ import annotations

from contextlib import redirect_stderr
import io
import os
from pathlib import Path
import re
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench_native_groups as bng

PURITY_STDERR_WP = "Validation failed: Could not prove: a1 = a2 (in main#2)\n"
PURITY_STDERR_NG = (
    "Validation failed: Could not prove: an obligation could not be proved "
    "by the Tersus validator (in main#2, block 2, step 0)\n"
    "native_groups: groups=6 built=2 cached=4 consumer_proof_reused=0 "
    "consumer_obj_reused=0 parallel_levels=0 max_inflight=1 fallback=0\n"
)


def _rss(tree_kb: int = 200_000, single_kb: int = 100_000) -> bng.RssMeasurement:
    return bng.RssMeasurement(
        whole_tree_peak_rss_kb=tree_kb,
        whole_tree_method="proc_tree_sum_vmrss",
        single_proc_peak_rss_kb=single_kb,
        single_proc_method="time_v_single_proc_maxrss",
        proc_samples=10,
        max_live_procs=4,
    )


def _trace(
    *,
    groups: int = 6,
    built: int = 6,
    cached: int = 0,
    proof: int = 0,
    obj: int = 0,
    parallel_levels: int = 2,
    max_inflight: int = 4,
    fallback: int = 0,
    reason: str = "",
) -> bng.NativeGroupsTrace:
    return bng.NativeGroupsTrace(
        groups=groups,
        built=built,
        cached=cached,
        consumer_proof_reused=proof,
        consumer_obj_reused=obj,
        parallel_levels=parallel_levels,
        max_inflight=max_inflight,
        fallback=fallback,
        reason=reason,
    )


def _measurement(
    *,
    rc: int = 0,
    stderr: str = "",
    trace: bng.NativeGroupsTrace | None = None,
    trace_count: int | None = None,
    bin_out: str | None = "6230\n",
    bin_err: str = "",
    bin_rc: int = 0,
    trace_error: str | None = None,
) -> bng.BuildMeasurement:
    tc = (1 if trace is not None else 0) if trace_count is None else trace_count
    outcome = bng.RunOutcome(returncode=bin_rc, stdout=bin_out, stderr=bin_err) if bin_out is not None else None
    return bng.BuildMeasurement(
        wall_s=1.0,
        rss=_rss(),
        returncode=rc,
        stdout="",
        stderr=stderr,
        trace=trace,
        trace_count=tc,
        binary_outcome=outcome,
        trace_error=trace_error,
    )


def _valid_gate_kwargs(*, include_positive: bool = False) -> dict:
    kw: dict = {
        "width": 4,
        "jobs": 4,
        "cold_baseline": _measurement(trace=None, bin_out="6230\n"),
        "cold_native": _measurement(
            trace=_trace(groups=6, built=6, cached=0, proof=0, obj=0, parallel_levels=2, max_inflight=4, fallback=0),
            bin_out="6230\n",
        ),
        "edit_baseline": _measurement(trace=None, bin_out="6240\n"),
        "edit_native": _measurement(
            trace=_trace(groups=6, built=1, cached=5, proof=1, obj=1, parallel_levels=0, max_inflight=1, fallback=0),
            bin_out="6240\n",
        ),
        "warm_baseline": _measurement(trace=None, bin_out="6240\n"),
        "warm_native": _measurement(
            trace=_trace(groups=6, built=0, cached=6, proof=1, obj=1, parallel_levels=0, max_inflight=0, fallback=0),
            bin_out="6240\n",
        ),
        "effect_native": _measurement(
            rc=1,
            stderr=PURITY_STDERR_NG,
            trace=_trace(groups=6, built=2, cached=4, proof=0, obj=0, parallel_levels=0, max_inflight=1, fallback=0),
            bin_out=None,
        ),
        "effect_baseline": _measurement(rc=1, stderr=PURITY_STDERR_WP, trace=None, bin_out=None),
    }
    if include_positive:
        kw["effect_positive_native"] = _measurement(
            rc=0,
            trace=_trace(groups=6, built=0, cached=6, proof=0, obj=0, parallel_levels=0, max_inflight=0, fallback=0),
            bin_out="6410\n",
        )
        kw["effect_positive_baseline"] = _measurement(rc=0, trace=None, bin_out="6410\n")
    return kw


class TraceParserTest(unittest.TestCase):
    def test_parse_valid_without_reason(self):
        line = (
            "native_groups: groups=6 built=1 cached=5 consumer_proof_reused=1 "
            "consumer_obj_reused=1 parallel_levels=1 max_inflight=4 fallback=0"
        )
        tr = bng.parse_trace_line(line)
        self.assertEqual(tr.groups, 6)
        self.assertEqual(tr.built, 1)
        self.assertEqual(tr.cached, 5)
        self.assertEqual(tr.consumer_proof_reused, 1)
        self.assertEqual(tr.consumer_obj_reused, 1)
        self.assertEqual(tr.parallel_levels, 1)
        self.assertEqual(tr.max_inflight, 4)
        self.assertEqual(tr.fallback, 0)
        self.assertEqual(tr.reason, "")

    def test_parse_valid_with_reason_containing_spaces(self):
        line = (
            "native_groups: groups=3 built=0 cached=0 consumer_proof_reused=0 "
            "consumer_obj_reused=0 parallel_levels=0 max_inflight=0 fallback=1 "
            "reason=package uses unsupported cross-package import: genpkg"
        )
        tr = bng.parse_trace_line(line)
        self.assertEqual(tr.fallback, 1)
        self.assertEqual(tr.reason, "package uses unsupported cross-package import: genpkg")

    def test_parse_from_stderr_counts_lines(self):
        self.assertEqual(bng.parse_trace_from_stderr("plain warning\n"), (None, 0))
        stderr = (
            "note: compiling\n"
            "native_groups: groups=6 built=6 cached=0 consumer_proof_reused=0 "
            "consumer_obj_reused=0 parallel_levels=2 max_inflight=4 fallback=0\n"
            "done\n"
        )
        tr, cnt = bng.parse_trace_from_stderr(stderr)
        self.assertEqual(cnt, 1)
        self.assertIsNotNone(tr)
        assert tr is not None
        self.assertEqual(tr.max_inflight, 4)

    def test_malformed_and_missing_fields_rejected(self):
        bad_lines = [
            "",
            "other_prefix: groups=6 built=6",
            "native_groups:",
            "native_groups: reason=only reason",
            "native_groups: groups=6 built=6 cached=0",
            "native_groups: groups=6 built=abc cached=0 consumer_proof_reused=0 consumer_obj_reused=0 parallel_levels=0 max_inflight=1 fallback=0",
            "native_groups: groups=6 built=-1 cached=0 consumer_proof_reused=0 consumer_obj_reused=0 parallel_levels=0 max_inflight=1 fallback=0",
            "native_groups: groups=6 built=1 cached=5 consumer_proof_reused=2 consumer_obj_reused=1 parallel_levels=0 max_inflight=1 fallback=0",
            "native_groups: groups=6 groups=6 built=1 cached=5 consumer_proof_reused=1 consumer_obj_reused=1 parallel_levels=0 max_inflight=1 fallback=0",
            "native_groups: straytoken groups=6 built=1 cached=5 consumer_proof_reused=1 consumer_obj_reused=1 parallel_levels=0 max_inflight=1 fallback=0",
        ]
        for line in bad_lines:
            with self.subTest(line=line):
                with self.assertRaises(ValueError):
                    bng.parse_trace_line(line)


class GateEvaluatorTest(unittest.TestCase):
    def _by_name(self, checks: list[bng.GateCheck]) -> dict[str, bng.GateCheck]:
        return {c.name: c for c in checks}

    def test_passes_all_checks_on_valid_traces_with_positive_control(self):
        checks = bng.evaluate_gate(**_valid_gate_kwargs(include_positive=True))
        self.assertEqual(len(checks), 10)
        self.assertTrue(all(c.passed for c in checks), [c for c in checks if not c.passed])

    def test_passes_width_one_without_parallel_requirement(self):
        kw = _valid_gate_kwargs()
        kw["width"] = 1
        kw["cold_native"] = _measurement(
            trace=_trace(groups=3, built=3, cached=0, proof=0, obj=0, parallel_levels=0, max_inflight=1, fallback=0),
            bin_out="6230\n",
        )
        kw["edit_native"] = _measurement(
            trace=_trace(groups=3, built=1, cached=2, proof=1, obj=1, parallel_levels=0, max_inflight=1, fallback=0),
            bin_out="6240\n",
        )
        kw["warm_native"] = _measurement(
            trace=_trace(groups=3, built=0, cached=3, proof=1, obj=1, parallel_levels=0, max_inflight=0, fallback=0),
            bin_out="6240\n",
        )
        kw["effect_native"] = _measurement(
            rc=1,
            stderr=PURITY_STDERR_NG,
            trace=_trace(groups=3, built=3, cached=0, proof=0, obj=0, parallel_levels=0, max_inflight=1, fallback=0),
            bin_out=None,
        )
        checks = bng.evaluate_gate(**kw)
        self.assertTrue(all(c.passed for c in checks), [c for c in checks if not c.passed])

    def test_cold_negative_invariants(self):
        cases = [
            ("consumer_proof_reused=1", _measurement(trace=_trace(groups=6, built=6, cached=0, proof=1, obj=0, parallel_levels=2, max_inflight=4), bin_out="6230\n")),
            ("consumer_obj_reused=1", _measurement(trace=_trace(groups=6, built=6, cached=0, proof=0, obj=1, parallel_levels=2, max_inflight=4), bin_out="6230\n")),
            ("max_inflight<2", _measurement(trace=_trace(groups=6, built=6, cached=0, proof=0, obj=0, parallel_levels=1, max_inflight=1), bin_out="6230\n")),
            ("parallel_levels=0", _measurement(trace=_trace(groups=6, built=6, cached=0, proof=0, obj=0, parallel_levels=0, max_inflight=4), bin_out="6230\n")),
            ("fallback=1", _measurement(trace=_trace(groups=6, built=6, cached=0, proof=0, obj=0, parallel_levels=2, max_inflight=4, fallback=1), bin_out="6230\n")),
            ("trace_count=2", _measurement(trace=_trace(groups=6, built=6, cached=0, proof=0, obj=0, parallel_levels=2, max_inflight=4), trace_count=2, bin_out="6230\n")),
            ("wrong_groups", _measurement(trace=_trace(groups=5, built=5, cached=0, proof=0, obj=0, parallel_levels=2, max_inflight=4), bin_out="6230\n")),
            ("wrong_built_cached", _measurement(trace=_trace(groups=6, built=5, cached=1, proof=0, obj=0, parallel_levels=2, max_inflight=4), bin_out="6230\n")),
        ]
        for label, bad_cold in cases:
            with self.subTest(case=label):
                kw = _valid_gate_kwargs()
                kw["cold_native"] = bad_cold
                res = self._by_name(bng.evaluate_gate(**kw))
                self.assertFalse(res["cold_telemetry"].passed)

    def test_body_edit_negative_invariants(self):
        cases = [
            ("consumer_proof_reused=0", _trace(groups=6, built=1, cached=5, proof=0, obj=1, max_inflight=1)),
            ("consumer_obj_reused=0", _trace(groups=6, built=1, cached=5, proof=1, obj=0, max_inflight=1)),
            ("built=2", _trace(groups=6, built=2, cached=4, proof=1, obj=1, max_inflight=1)),
            ("cached=4", _trace(groups=6, built=1, cached=4, proof=1, obj=1, max_inflight=1)),
            ("fallback=1", _trace(groups=6, built=1, cached=5, proof=1, obj=1, max_inflight=1, fallback=1)),
        ]
        for label, bad_tr in cases:
            with self.subTest(case=label):
                kw = _valid_gate_kwargs()
                kw["edit_native"] = _measurement(trace=bad_tr, bin_out="6240\n")
                res = self._by_name(bng.evaluate_gate(**kw))
                self.assertFalse(res["body_edit_telemetry"].passed)

    def test_warm_negative_invariants(self):
        kw_fail = _valid_gate_kwargs()
        kw_fail["warm_native"] = _measurement(
            rc=1,
            trace=_trace(groups=6, built=0, cached=6, proof=1, obj=1, max_inflight=0),
            bin_out=None,
        )
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_fail))["warm_telemetry"].passed)

        kw_built = _valid_gate_kwargs()
        kw_built["warm_native"] = _measurement(
            trace=_trace(groups=6, built=1, cached=5, proof=1, obj=1, max_inflight=1),
            bin_out="6240\n",
        )
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_built))["warm_telemetry"].passed)

        kw_diverge = _valid_gate_kwargs()
        kw_diverge["warm_baseline"] = _measurement(trace=None, bin_out="6230\n")
        kw_diverge["warm_native"] = _measurement(trace=kw_diverge["warm_native"].trace, bin_out="6230\n")
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_diverge))["warm_runtime_parity"].passed)

    def test_parity_mismatches_stdout_stderr_and_rc(self):
        kw_out = _valid_gate_kwargs()
        kw_out["cold_native"] = _measurement(trace=kw_out["cold_native"].trace, bin_out="9999\n")
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_out))["cold_runtime_parity"].passed)

        kw_err = _valid_gate_kwargs()
        kw_err["edit_native"] = _measurement(trace=kw_err["edit_native"].trace, bin_out="6240\n", bin_err="warn\n")
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_err))["body_edit_runtime_parity"].passed)

        kw_rc = _valid_gate_kwargs()
        kw_rc["warm_native"] = _measurement(trace=kw_rc["warm_native"].trace, bin_out="6240\n", bin_rc=2)
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_rc))["warm_runtime_parity"].passed)

        kw_unchanged = _valid_gate_kwargs()
        kw_unchanged["edit_baseline"] = _measurement(trace=None, bin_out="6230\n")
        kw_unchanged["edit_native"] = _measurement(trace=kw_unchanged["edit_native"].trace, bin_out="6230\n")
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw_unchanged))["body_edit_output_updated"].passed)

    def test_inferred_effect_negative_invariants(self):
        fx_good_tr = _trace(groups=6, built=2, cached=4, proof=0, obj=0, max_inflight=1, fallback=0)
        cases = [
            ("wrongly_succeeded", _measurement(rc=0, stderr="", trace=fx_good_tr, bin_out="6230\n"), None),
            ("signal_crash_rc", _measurement(rc=-11, stderr=PURITY_STDERR_NG, trace=fx_good_tr, bin_out=None), None),
            ("non_validation_rc1", _measurement(rc=1, stderr="Parse error: unexpected token\n", trace=fx_good_tr, bin_out=None), None),
            ("executor_error_with_validation_text", _measurement(rc=1, stderr="Validation failed: (in main#2)\nlib-build failed\n", trace=fx_good_tr, bin_out=None), None),
            ("reused_proof", _measurement(rc=1, stderr=PURITY_STDERR_NG, trace=_trace(groups=6, built=2, cached=4, proof=1, obj=0, max_inflight=1), bin_out=None), None),
            ("reused_obj", _measurement(rc=1, stderr=PURITY_STDERR_NG, trace=_trace(groups=6, built=2, cached=4, proof=0, obj=1, max_inflight=1), bin_out=None), None),
            ("wrong_built_1", _measurement(rc=1, stderr=PURITY_STDERR_NG, trace=_trace(groups=6, built=1, cached=5, proof=0, obj=0, max_inflight=1), bin_out=None), None),
            ("wrong_built_3", _measurement(rc=1, stderr=PURITY_STDERR_NG, trace=_trace(groups=6, built=3, cached=3, proof=0, obj=0, max_inflight=1), bin_out=None), None),
            ("baseline_wrongly_succeeded", None, _measurement(rc=0, stderr="", trace=None, bin_out="6230\n")),
            ("baseline_non_validation_rc1", None, _measurement(rc=1, stderr="Parse error\n", trace=None, bin_out=None)),
        ]
        for label, bad_ng, bad_base in cases:
            with self.subTest(case=label):
                kw = _valid_gate_kwargs()
                if bad_ng is not None:
                    kw["effect_native"] = bad_ng
                if bad_base is not None:
                    kw["effect_baseline"] = bad_base
                res = self._by_name(bng.evaluate_gate(**kw))
                self.assertFalse(res["inferred_effect_invalidation"].passed)

    def test_default_build_fails_on_baseline_or_effect_baseline_trace(self):
        kw1 = _valid_gate_kwargs()
        kw1["cold_baseline"] = _measurement(trace=_trace(groups=6, built=6), trace_count=1, bin_out="6230\n")
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw1))["default_build_no_trace"].passed)

        kw2 = _valid_gate_kwargs()
        kw2["effect_baseline"] = _measurement(rc=1, stderr=PURITY_STDERR_WP, trace=_trace(groups=6, built=2, cached=4), trace_count=1, bin_out=None)
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw2))["default_build_no_trace"].passed)

    def test_positive_control_fails_on_parity_or_rebuild(self):
        kw = _valid_gate_kwargs(include_positive=True)
        kw["effect_positive_native"] = _measurement(
            rc=0,
            trace=_trace(groups=6, built=1, cached=5, proof=0, obj=0, max_inflight=1),
            bin_out="6410\n",
        )
        self.assertFalse(self._by_name(bng.evaluate_gate(**kw))["inferred_effect_positive_control"].passed)


class DagGeneratorTest(unittest.TestCase):
    def test_deterministic_and_expected_topology(self):
        g1 = bng.generate_dag_sources(4)
        g2 = bng.generate_dag_sources(4)
        self.assertEqual(g1, g2)
        expected_keys = {
            "leaf0/package.tersus", "leaf0/m0.tersus",
            "leaf1/package.tersus", "leaf1/m1.tersus",
            "leaf2/package.tersus", "leaf2/m2.tersus",
            "leaf3/package.tersus", "leaf3/m3.tersus",
            "mid0/package.tersus", "mid0/a0.tersus",
            "mid1/package.tersus", "mid1/a1.tersus",
            "app.tersus",
        }
        self.assertEqual(set(g1.keys()), expected_keys)
        self.assertIn("import leaf0::m0 { compute0, accumulate0 };", g1["mid0/a0.tersus"])
        self.assertIn("import leaf2::m2 { compute2, accumulate2 };", g1["mid0/a0.tersus"])
        self.assertIn("import leaf1::m1 { compute1, accumulate1 };", g1["mid1/a1.tersus"])
        self.assertIn("import leaf3::m3 { compute3, accumulate3 };", g1["mid1/a1.tersus"])
        self.assertIn("affirm a1 = a2;", g1["app.tersus"])

    def test_body_edit_and_effect_edit_touch_only_leaf0(self):
        base = bng.generate_dag_sources(4, leaf0_body_variant=0)
        edited = bng.generate_dag_sources(4, leaf0_body_variant=1)
        fx = bng.generate_dag_sources(4, leaf0_effect_edit=True)
        fx_pos = bng.generate_dag_sources(4, leaf0_effect_edit=True, include_purity_check=False)

        self.assertEqual([k for k in base if base[k] != edited[k]], ["leaf0/m0.tersus"])
        self.assertEqual([k for k in base if base[k] != fx[k]], ["leaf0/m0.tersus"])
        self.assertEqual([k for k in fx if fx[k] != fx_pos[k]], ["app.tersus"])
        self.assertNotIn("argCount()", edited["leaf0/m0.tersus"])
        self.assertIn("argCount()", fx["leaf0/m0.tersus"])
        self.assertNotIn("affirm a1 = a2;", fx_pos["app.tersus"])

    def test_variant_offsets_strictly_monotonic_no_collisions(self):
        offsets: list[int] = []
        base_m0 = bng.generate_dag_sources(4, leaf0_body_variant=0)["leaf0/m0.tersus"]
        base_tail = base_m0.split("fn leafStep0h0", 1)[1]
        for variant in range(51):
            src = bng.generate_dag_sources(4, leaf0_body_variant=variant)["leaf0/m0.tersus"]
            m = re.search(r"fn leafOffset0\(\)[^\n]+\n\s+return (\d+);", src)
            self.assertIsNotNone(m)
            assert m is not None
            offsets.append(int(m.group(1)))
            # Only leafOffset0's return literal changes; all helpers, contracts, and ABI stay identical.
            self.assertEqual(src.split("fn leafStep0h0", 1)[1], base_tail)
        self.assertEqual(len(offsets), len(set(offsets)))
        self.assertEqual(offsets, sorted(offsets))

    def test_width_one_and_invalid_args(self):
        g1 = bng.generate_dag_sources(1)
        self.assertIn("import leaf0::m0 { compute0, accumulate0 };", g1["mid0/a0.tersus"])
        self.assertIn("import leaf0::m0 { compute0, accumulate0 };", g1["mid1/a1.tersus"])
        with self.assertRaises(ValueError):
            bng.generate_dag_sources(0)
        with self.assertRaises(ValueError):
            bng.generate_dag_sources(4, helpers_per_pkg=0)
        with self.assertRaises(ValueError):
            bng.generate_dag_sources(4, leaf0_body_variant=-1)

    def test_sync_workspace_preserves_untouched_mtimes(self):
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            base = bng.generate_dag_sources(2, leaf0_body_variant=0)
            bng.sync_dag_workspace(d, base)
            leaf1_path = d / "leaf1" / "m1.tersus"
            os.utime(leaf1_path, (1_000_000, 1_000_000))
            edited = bng.generate_dag_sources(2, leaf0_body_variant=1)
            bng.sync_dag_workspace(d, edited)
            self.assertEqual(int(leaf1_path.stat().st_mtime), 1_000_000)


class ProcessTreeRssTrackerTest(unittest.TestCase):
    def _write_fake_proc(
        self,
        proc_root: Path,
        pid: int,
        comm: str,
        ppid: int,
        pgrp: int,
        vmrss_kb: int,
        vmhwm_kb: int,
        *,
        state: str = "S",
        children: list[int] | None = None,
    ) -> None:
        pdir = proc_root / str(pid)
        pdir.mkdir(parents=True)
        (pdir / "stat").write_text(f"{pid} ({comm}) {state} {ppid} {pgrp} {pgrp} 0 -1 0\n", encoding="utf-8")
        (pdir / "status").write_text(
            f"Name:\t{comm}\nState:\t{state} (sleeping)\nVmHWM:\t{vmhwm_kb} kB\nVmRSS:\t{vmrss_kb} kB\n",
            encoding="utf-8",
        )
        if children is not None:
            tdir = pdir / "task" / str(pid)
            tdir.mkdir(parents=True)
            (tdir / "children").write_text(" ".join(str(c) for c in children), encoding="utf-8")

    def test_proc_scan_fallback_sums_live_tree_and_skips_zombies(self):
        with tempfile.TemporaryDirectory() as td:
            proc_root = Path(td)
            self._write_fake_proc(proc_root, 100, "time", 1, 100, 1_000, 1_200)
            self._write_fake_proc(proc_root, 101, "tersus", 100, 100, 50_000, 60_000)
            self._write_fake_proc(proc_root, 102, "clang++ (LTO)", 101, 100, 40_000, 45_000)
            self._write_fake_proc(proc_root, 103, "lib-build", 101, 100, 35_000, 38_000)
            self._write_fake_proc(proc_root, 104, "defunct", 101, 100, 0, 10_000, state="Z")
            self._write_fake_proc(proc_root, 999, "unrelated", 1, 999, 500_000, 500_000)

            rss_inc, hwm_inc, cnt_inc = bng.read_proc_tree_snapshot(100, proc_root=proc_root, root_pgid=100, exclude_root=False)
            self.assertEqual((rss_inc, hwm_inc, cnt_inc), (126_000, 60_000, 4))

            rss_exc, hwm_exc, cnt_exc = bng.read_proc_tree_snapshot(100, proc_root=proc_root, root_pgid=100, exclude_root=True)
            self.assertEqual((rss_exc, hwm_exc, cnt_exc), (125_000, 60_000, 3))

    def test_task_children_fast_walk_and_zombie_skip(self):
        with tempfile.TemporaryDirectory() as td:
            proc_root = Path(td)
            self._write_fake_proc(proc_root, 200, "time", 1, 200, 1_000, 1_000, children=[201])
            self._write_fake_proc(proc_root, 201, "tersus", 200, 200, 30_000, 35_000, children=[202, 203])
            self._write_fake_proc(proc_root, 202, "worker", 201, 200, 20_000, 25_000, children=[])
            self._write_fake_proc(proc_root, 203, "zombie", 201, 200, 5_000, 5_000, state="Z", children=[])
            self._write_fake_proc(proc_root, 999, "unrelated", 1, 999, 900_000, 900_000, children=[])

            rss, hwm, cnt = bng.read_proc_tree_snapshot(200, proc_root=proc_root, exclude_root=True)
            self.assertEqual((rss, hwm, cnt), (50_000, 35_000, 2))

    def test_rss_method_labels_match_actual_source(self):
        m_hwm = bng.build_rss_measurement(
            peak_tree_rss_kb=10_000,
            peak_proc_hwm_kb=25_000,
            single_time_v_kb=None,
            proc_samples=3,
            max_live_procs=2,
        )
        self.assertEqual(m_hwm.single_proc_method, "proc_max_vmhwm")
        self.assertEqual(m_hwm.whole_tree_method, "proc_tree_sum_vmrss_floored_by_proc_max_vmhwm")
        self.assertNotIn("time_v", m_hwm.whole_tree_method)

        m_fb = bng.build_rss_measurement(
            peak_tree_rss_kb=0,
            peak_proc_hwm_kb=0,
            single_time_v_kb=18_000,
            proc_samples=0,
            max_live_procs=0,
        )
        self.assertEqual(m_fb.whole_tree_method, "time_v_single_proc_maxrss_fallback")

    def test_parse_time_v_rss(self):
        sample = "\tUser time (seconds): 0.10\n\tMaximum resident set size (kbytes): 123456\n"
        self.assertEqual(bng.parse_time_v_max_rss_kb(sample), 123456)
        self.assertIsNone(bng.parse_time_v_max_rss_kb("no rss here"))

    def test_live_subprocess_tree_rss_with_demand_faulted_pages(self):
        script = (
            "import subprocess, sys, time; "
            "c = subprocess.Popen([sys.executable, '-c', 'import time; b = b\"\\x01\" * (8*1024*1024); time.sleep(0.25)']); "
            "p = b'\\x01' * (8*1024*1024); "
            "time.sleep(0.25); "
            "c.wait()"
        )
        rc, _, _, wall_s, rss = bng.run_command_with_rss(
            [sys.executable, "-c", script],
            cwd=Path.cwd(),
            env=os.environ.copy(),
            poll_interval_s=0.02,
        )
        self.assertEqual(rc, 0)
        self.assertGreater(wall_s, 0.15)
        self.assertGreater(rss.whole_tree_peak_rss_kb, 16_000)
        self.assertGreaterEqual(rss.max_live_procs, 2)
        if rss.single_proc_peak_rss_kb is not None:
            self.assertGreaterEqual(rss.whole_tree_peak_rss_kb, rss.single_proc_peak_rss_kb)

    def test_timeout_kills_whole_process_group_including_grandchild(self):
        with tempfile.TemporaryDirectory() as td:
            pid_file = Path(td) / "grandchild.pid"
            script = (
                "import pathlib, subprocess, sys, time; "
                "c = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)']); "
                f"pathlib.Path({str(pid_file)!r}).write_text(str(c.pid)); "
                "time.sleep(30)"
            )
            rc, _, stderr, wall_s, _ = bng.run_command_with_rss(
                [sys.executable, "-c", script],
                cwd=Path(td),
                env=os.environ.copy(),
                poll_interval_s=0.02,
                timeout_s=0.35,
            )
            self.assertEqual(rc, 124)
            self.assertIn("timed out", stderr)
            self.assertLess(wall_s, 5.0)
            self.assertTrue(pid_file.is_file())
            gpid = int(pid_file.read_text(encoding="utf-8").strip())
            # Give the OS a moment to finish reaping, then verify grandchild is dead.
            deadline = time.monotonic() + 2.0
            alive = True
            while time.monotonic() < deadline:
                try:
                    os.kill(gpid, 0)
                except ProcessLookupError:
                    alive = False
                    break
                time.sleep(0.05)
            self.assertFalse(alive, f"grandchild PID {gpid} survived process-group timeout kill")

    def test_execute_binary_timeout_returns_run_outcome(self):
        with tempfile.TemporaryDirectory() as td:
            sleeper = Path(td) / "sleep.sh"
            sleeper.write_text("#!/usr/bin/env sh\nsleep 10\n", encoding="utf-8")
            sleeper.chmod(0o755)
            out = bng.execute_binary(sleeper, timeout_s=0.2)
            self.assertEqual(out.returncode, 124)
            self.assertIn("timed out", out.stderr)


class EnvAndCliValidationTest(unittest.TestCase):
    def test_build_env_scrubs_pollution_and_sets_matched_workers(self):
        polluted = {
            "PATH": "/usr/bin",
            "TERSUS_PROFILE": "1",
            "TERSUS_ALLOC_STATS": "1",
            "TERSUS_DUMP_PASS_DIR": "/tmp/dump",
            "TERSUS_PROFILE_BUILD": "1",
            "TERSUS_NO_STD_CACHE": "1",
            "TERSUS_INPROC_WORKERS": "0",
            "TERSUS_CLANG_JOBS": "16",
        }
        env = bng.build_env(
            jobs=4,
            cache_dir=Path("/tmp/cache"),
            seed=Path("/tmp/tersus.ll"),
            runtime_seed=Path("/tmp/runtime.ll"),
            trace_enabled=True,
            base_env=polluted,
        )
        for var in bng.SCRUB_ENV_VARS:
            self.assertNotIn(var, env)
        self.assertEqual(env["TERSUS_VAL_WORKERS"], "4")
        self.assertEqual(env["TERSUS_FINISH_WORKERS"], "4")
        self.assertEqual(env["TERSUS_THINLTO_JOBS"], "4")
        self.assertEqual(env["TERSUS_JOBS"], "4")
        self.assertEqual(env["TERSUS_NATIVE_GROUPS_TRACE"], "1")

    def test_select_effective_cpu_list_auto_pins_to_jobs(self):
        pin, disp = bng.select_effective_cpu_list(None, jobs=4, available_cpus=set(range(96, 128)), has_taskset=True)
        self.assertEqual((pin, disp), ("96-99", "96-99"))

        pin2, disp2 = bng.select_effective_cpu_list(None, jobs=8, available_cpus={2, 3}, has_taskset=True)
        self.assertEqual((pin2, disp2), ("2-3", "2-3"))

        pin3, disp3 = bng.select_effective_cpu_list("96-103", jobs=4, available_cpus=set(range(96, 128)), has_taskset=True)
        self.assertEqual((pin3, disp3), ("96-103", "96-103"))

    def test_default_seed_cache_dir_prefers_env_then_xdg(self):
        self.assertEqual(bng.default_seed_cache_dir({"TERSUS_CACHE_DIR": "/tmp/c1"}), Path("/tmp/c1").resolve())
        self.assertEqual(bng.default_seed_cache_dir({"XDG_CACHE_HOME": "/tmp/xdg"}), Path("/tmp/xdg/tersus-native").resolve())
        self.assertEqual(bng.default_seed_cache_dir({}), (Path.home() / ".cache" / "tersus-native").resolve())

    def test_defaults_and_custom_flags(self):
        d = bng.parse_and_validate_args([])
        self.assertEqual((d.width, d.runs, d.jobs, d.gate, d.cpu_list, d.build_timeout), (4, 2, 4, False, None, 600.0))

        c = bng.parse_and_validate_args([
            "--width", "6",
            "--runs", "3",
            "--jobs", "8",
            "--cpu-list", "96-127",
            "--build-timeout", "120",
            "--json-out", "/tmp/out.json",
            "--gate",
            "--tersus-bin", "/tmp/tersus",
            "--seed", "/tmp/tersus.ll",
            "--runtime-seed", "/tmp/runtime.ll",
        ])
        self.assertEqual((c.width, c.runs, c.jobs, c.cpu_list, c.build_timeout, c.gate), (6, 3, 8, "96-127", 120.0, True))

    def test_invalid_cli_args_exit_2(self):
        bad_argvs = [
            ["--width", "0"],
            ["--runs", "0"],
            ["--jobs", "0"],
            ["--jobs", "9"],
            ["--build-timeout", "0"],
            ["--build-timeout", "-5"],
            ["--cpu-list", "not-cpus"],
            ["--cpu-list", "12-4"],
            ["--cpu-list", ""],
            ["--wid", "4"],
        ]
        for argv in bad_argvs:
            with self.subTest(argv=argv):
                buf = io.StringIO()
                with redirect_stderr(buf), self.assertRaises(SystemExit) as cm:
                    bng.parse_and_validate_args(argv)
                self.assertEqual(cm.exception.code, 2)
                self.assertIn("error:", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
