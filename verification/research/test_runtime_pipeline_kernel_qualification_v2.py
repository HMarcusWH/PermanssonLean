"""Harness contract checks. Synthetic evidence here is NEVER kernel qualification.

No test forks a worker or pretends to supply cgroup observations. Real controls
are explicitly separate in runtime_pipeline_kernel_qualification_v2 --run.
"""
from __future__ import annotations

import copy
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from verification.research import runtime_pipeline_kernel_qualification_v2 as harness


def arguments(root):
    return SimpleNamespace(delegation=Path("/sys/fs/cgroup/permansson-receiver"),
        runtime_parent=root, runtime_root=None, runtime_manifest_sha256=None,
        worker_uid=65536, run=True)


def synthetic_inner():
    # These literals only exercise rejection predicates; this function is not
    # imported by the executable harness and cannot emit its PASS status.
    return {"kernel_domain_removed": True, "private_runtime_removed": True,
        "kernel_after_cleanup": {"run_id": "0" * 32, "cgroup_identity": [1, 2],
            "cpu_us": 410_000, "memory_peak_bytes": 4096, "populated": False, "pids_current": 0,
            "memory_max_events": 0, "oom_events": 0, "pids_max_events": 0},
        "accounting": {"run_id": "0" * 32, "cgroup_identity": [1, 2], "cpu_us": 400_000,
            "memory_peak_bytes": 4096, "output_bytes": 0, "attempts": []},
        "failure": {"code": "AGGREGATE_EXHAUSTED"}, "result": None,
        "cleanup_error": None, "details": {}, "mathematical_result": None}


def synthetic_failure():
    value = synthetic_inner()
    return {"code": "AGGREGATE_EXHAUSTED", "observation": {
        "accounting": {**value["accounting"], "trusted_receiver_cpu_us": 20_000},
        "kernel_after_cleanup": value["kernel_after_cleanup"],
        "mathematical_result": None, "aggregate_enforcement_qualified": False, "release_authorized": False}}


def elf(dynamic):
    # ELF table bytes are parsed only. They are intentionally not runnable.
    count = 2 if dynamic else 1
    raw = bytearray(256)
    raw[:7] = b"\x7fELF\x02\x01\x01"
    struct.pack_into("<HHIQQQIHHHHHH", raw, 16, 3 if dynamic else 2, 62, 1, 0x401000,
                     64, 0, 0, 64, 56, count, 0, 0, 0)
    struct.pack_into("<IIQQQQQQ", raw, 64, 1, 5, 0, 0, 0, len(raw), len(raw), 4096)
    if dynamic:
        interpreter = b"/lib/ld-test.so\0"
        raw[192:192 + len(interpreter)] = interpreter
        struct.pack_into("<IIQQQQQQ", raw, 120, 3, 4, 192, 0, 0, len(interpreter), len(interpreter), 1)
    return bytes(raw)


def provision(root, dynamic):
    assets = {"bin/probe": (elf(dynamic), True), harness.FIXTURE_SOURCE: (harness.C_SOURCE.read_bytes(), False)}
    if dynamic:
        assets["lib/ld-test.so"] = (b"non-executed loader test bytes", True)
    rows = {}
    for name, (raw, executable) in assets.items():
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        rows[name] = {"sha256": sha256(raw).hexdigest(), "bytes": len(raw), "executable": executable}
    manifest = harness.wire({"format": "Permansson.App.RuntimeClosure.v2",
        "toolchain": "SYNTHETIC_PARSER_ONLY_NEVER_EXECUTED", "programs": {"probe": "bin/probe"}, "files": rows})
    (root / "runtime_manifest.v2.json").write_bytes(manifest)
    args = arguments(root)
    args.runtime_root, args.runtime_manifest_sha256 = root, sha256(manifest).hexdigest()
    return args


class RuntimePipelineHarnessContractTests(unittest.TestCase):
    def test_explicit_run_without_real_provision_remains_blocked_and_never_dispatches(self):
        with tempfile.TemporaryDirectory() as temporary:
            saved = []
            with patch.object(harness, "run_control", side_effect=AssertionError("must not launch")) as dispatch:
                result = harness.execute(arguments(Path(temporary)), lambda report: saved.append(copy.deepcopy(report)))
            dispatch.assert_not_called()
            self.assertEqual(result["status"], "BLOCKED_KERNEL_QUALIFICATION")
            self.assertTrue(saved)
            self.assertTrue(all(row["status"] == "NOT_EXECUTED" for row in result["controls"].values()))
            self.assertTrue(any("DYNAMIC_FIXTURE_PROVISION_REJECTED" in row for row in result["preflight"]["reasons"]))
            for name in harness.AUTHORITY:
                self.assertIs(result[name], False)

    def test_preflight_only_never_executes_even_with_operator_ready_state(self):
        with tempfile.TemporaryDirectory() as temporary:
            args = arguments(Path(temporary)); args.run = False
            ready = {"eligible_for_explicit_runtime_probe": True, "reasons": [], "platform": {}, "runtime": {}}
            with patch.object(harness, "preflight", return_value=ready), \
                 patch.object(harness, "run_control", side_effect=AssertionError("must not launch")) as dispatch:
                result = harness.execute(args, lambda value: None)
            dispatch.assert_not_called()
            self.assertEqual(result["status"], "PREFLIGHT_ONLY_NOT_EXECUTED")
            self.assertTrue(all(row["status"] == "NOT_EXECUTED" for row in result["controls"].values()))

    def test_cli_blocked_report_has_zero_executed_controls_and_nonzero_exit(self):
        with tempfile.TemporaryDirectory() as temporary:
            target = Path(temporary) / "observation.json"
            command = [sys.executable, "-B", "-m", "verification.research.runtime_pipeline_kernel_qualification_v2",
                       "--run", "--output", str(target)]
            completed = subprocess.run(command, cwd=harness.ROOT, capture_output=True, timeout=15)
            self.assertEqual(completed.returncode, 2, completed.stderr.decode())
            stdout = json.loads(completed.stdout)
            self.assertEqual(stdout["executed_controls"], 0)
            saved = json.loads(target.read_text())
            self.assertEqual(saved["status"], "BLOCKED_KERNEL_QUALIFICATION")
            self.assertTrue(all(row["status"] == "NOT_EXECUTED" for row in saved["controls"].values()))

    def test_static_probe_cannot_stand_in_for_dynamic_runtime_qualification(self):
        with tempfile.TemporaryDirectory() as temporary:
            args = provision(Path(temporary), dynamic=False)
            with self.assertRaisesRegex(ValueError, "static fixture"):
                harness.selected_runtime(args)

    def test_changed_source_and_unpinned_program_are_rejected_before_launch(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            args = provision(root, dynamic=True)
            (root / harness.FIXTURE_SOURCE).write_bytes(b"changed fixture")
            with self.assertRaises(harness.AppError):
                harness.selected_runtime(args)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            args = provision(root, dynamic=True)
            (root / "bin/probe").write_bytes(b"different runtime executable")
            with self.assertRaises(harness.AppError):
                harness.selected_runtime(args)

    def test_false_memory_pid_and_output_exhaustion_labels_are_rejected(self):
        for kind in ("memory", "pids", "output"):
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                harness.evaluate_inner(kind, synthetic_inner())

    def test_resource_event_cannot_hide_unrelated_loader_failure(self):
        for kind, field in (("memory", "memory_max_events"), ("pids", "pids_max_events")):
            value = synthetic_inner()
            value["kernel_after_cleanup"][field] = 1
            value["failure"]["code"] = "RUNTIME_PROGRAM"
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "not exhausted"):
                harness.evaluate_inner(kind, value)

    def test_retry_reset_and_failed_attempt_promotion_are_rejected(self):
        value = synthetic_inner()
        value["details"]["after_failed_attempt"] = {"cpu_us": 200_000}
        value["accounting"]["attempts"] = [
            {"status": "EXECUTION_FAILURE"}, {"cpu_start_us": 0, "status": "BUDGET_EXHAUSTED"}]
        with self.assertRaisesRegex(ValueError, "survive the retry"):
            harness.evaluate_inner("retry", value)
        value["accounting"]["attempts"][1]["cpu_start_us"] = 200_000
        value["accounting"]["attempts"][0]["status"] = "OBSERVED_PASS"
        with self.assertRaisesRegex(ValueError, "survive the retry"):
            harness.evaluate_inner("retry", value)

    def test_counter_identity_and_remaining_tasks_cannot_be_ignored(self):
        for mutation in ("identity", "pid_charge", "runtime_remains", "accepted_math"):
            value = synthetic_inner()
            if mutation == "identity": value["kernel_after_cleanup"]["cgroup_identity"] = [1, 999]
            elif mutation == "pid_charge": value["kernel_after_cleanup"]["pids_current"] = 1
            elif mutation == "runtime_remains": value["private_runtime_removed"] = False
            else: value["mathematical_result"] = {"status": "accepted"}
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                harness.checked_inner(value)

    def test_joint_cpu_requires_actual_whole_run_usage_and_matching_identity(self):
        for mutation in ("under_budget", "wrong_error", "identity", "no_kernel_sample"):
            value = synthetic_failure()
            if mutation == "under_budget": value["observation"]["kernel_after_cleanup"]["cpu_us"] = 100_000
            elif mutation == "wrong_error": value["code"] = "RUNTIME_CLOSURE"
            elif mutation == "identity": value["observation"]["kernel_after_cleanup"]["cgroup_identity"] = [8, 8]
            else: del value["observation"]["kernel_after_cleanup"]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                harness.checked_cpu_exhaustion(value, harness.CPU_LIMIT)

    def test_apparent_success_never_satisfies_a_negative_control(self):
        args = arguments(Path("/unused"))
        with patch.object(harness, "run_contained", return_value=(b"success", {})), \
             self.assertRaisesRegex(ValueError, "apparently successful"):
            harness.expect_contained_failure(args, lambda path: b"", limits=harness.outer_limits())

    def test_missing_cleanup_or_promoted_failure_is_not_an_observation(self):
        for mutation in ("absent", "still_live", "authority"):
            error = harness.AppError("AGGREGATE_EXHAUSTED", "synthetic predicate test")
            if mutation != "absent":
                error.whole_run_observation = synthetic_failure()["observation"]
                if mutation == "still_live": error.whole_run_observation["kernel_after_cleanup"]["populated"] = True
                else: error.whole_run_observation["release_authorized"] = True
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                harness.exception_evidence(error)

    def test_existing_publication_disqualifies_an_otherwise_rejected_run(self):
        with tempfile.TemporaryDirectory() as temporary:
            target = Path(temporary) / "forbidden"; target.mkdir()
            error = harness.AppError("AGGREGATE_EXHAUSTED", "synthetic predicate test")
            error.whole_run_observation = synthetic_failure()["observation"]
            with patch.object(harness, "run_contained", side_effect=error), \
                 self.assertRaisesRegex(ValueError, "published an output"):
                harness.expect_contained_failure(arguments(Path(temporary)), lambda path: b"",
                    limits=harness.outer_limits(), publication=target)

    def test_lifecycle_and_emergency_cleanup_reject_unowned_paths_before_open(self):
        args = arguments(Path("/receiver/runtime"))
        ready = {"outer": {"path": "/unrelated/cgroup", "cgroup_identity": [1, 2]}}
        with patch.object(harness, "_raw_domain", side_effect=AssertionError("must not touch unrelated domain")) as read:
            with self.assertRaises(ValueError): harness.valid_outer(args, ready)
            with self.assertRaises(ValueError): harness.cleanup_abandoned(args, ready)
            read.assert_not_called()

    def test_descendant_count_without_completed_setsid_is_not_lifecycle_readiness(self):
        processes = [
            {"pid": 10, "ppid": 9, "state": "S", "session": 10, "process_group": 10},
            {"pid": 11, "ppid": 10, "state": "S", "session": 10, "process_group": 10},
            {"pid": 12, "ppid": 10, "state": "S", "session": 10, "process_group": 10}]
        self.assertEqual(harness.detached_identities(processes), [])
        for value in processes[1:]:
            value["session"] = value["pid"]; value["process_group"] = value["pid"]
        # A session-leader parent is not one of its own detached descendants.
        processes[0]["session"] = processes[0]["process_group"] = 9
        self.assertEqual([row["pid"] for row in harness.detached_identities(processes)], [11, 12])
        processes[2]["state"] = "Z"
        self.assertEqual(harness.detached_identities(processes), [])

    def test_lifetime_control_cannot_wait_for_the_later_wall_deadline(self):
        started = 100_000_000_000
        wall = started / 1_000_000_000 + harness.LIFETIME_WALL_NS / 1_000_000_000
        for kind in ("cancel", "death", "guard_death"):
            deadline = harness.interruption_deadline(kind, started, 101)
            self.assertLessEqual(deadline, 103)
            self.assertLess(deadline, wall)
            with self.assertRaises(ValueError):
                harness.interruption_deadline(kind, started, wall - 0.1)
        self.assertGreater(harness.interruption_deadline("stop", started, 101), wall)

    def test_counter_read_crossing_the_deadline_cannot_satisfy_prompt_cleanup(self):
        deadline = harness.interruption_deadline("death", 100_000_000_000, 101)
        with self.assertRaisesRegex(ValueError, "after the selected lifetime deadline"):
            harness.check_quiescence_time(int((deadline + 0.001) * 1_000_000_000), deadline)

    def test_generic_pipeline_failure_cannot_satisfy_deliberate_provider_rejection(self):
        value = synthetic_failure(); value["code"] = "PIPELINE_EXECUTION"
        value["receiver_failure"] = {"code": "RUNTIME_PROGRAM", "mathematical_result": None}
        with patch.object(harness, "expect_contained_failure", return_value=value), \
             self.assertRaisesRegex(ValueError, "unrelated receiver failure"):
            harness.ordinary_case(arguments(Path("/unused")), "I05.RUNTIME.FAILED_PUBLICATION", Path("/unused"))

    def test_required_control_dispatch_has_both_real_boundary_and_lifetime_paths(self):
        expected = {"I05.D01": "joint_cpu", "I05.D02": "cancel", "I05.D03": "pids",
                    "I05.D04": "nested_reset", "I05.D05": "output"}
        self.assertEqual({key: harness.CONTROLS[key][1] for key in expected}, expected)
        # This supports routing coverage only. It never writes an OBSERVED_PASS
        # row and cannot satisfy the real-kernel workorder discriminator.
        with tempfile.TemporaryDirectory() as temporary:
            args = arguments(Path(temporary))
            with patch.object(harness, "ordinary_case", return_value={"status": "SYNTHETIC_ROUTING_ONLY"}) as ordinary, \
                 patch.object(harness, "lifecycle_case", return_value={"status": "SYNTHETIC_ROUTING_ONLY"}) as lifetime:
                for control in expected:
                    result = harness.run_control(args, control)
                    self.assertEqual(result["status"], "SYNTHETIC_ROUTING_ONLY")
            self.assertEqual(ordinary.call_count, 4)
            self.assertEqual(lifetime.call_count, 1)


if __name__ == "__main__":
    unittest.main()
