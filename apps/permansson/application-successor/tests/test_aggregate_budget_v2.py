"""Aggregate-accounting adversaries; these do not claim kernel containment."""
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import os
import stat
import sys
import unittest
from unittest.mock import patch

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / "src"))
from permansson_app.errors import AppError
from permansson_app.federation.aggregate_budget_v2 import (
    AggregateLedger, AggregateLimits, KernelObservation, kernel_fields,
)
from permansson_app.federation.platform_contract_v2 import (
    ADMITTED_AGGREGATE_BACKENDS, REQUIRED_KERNEL_CONTROLS, inspect_platform,
)
from permansson_app.federation.worker_supervisor_v2 import (
    ReceiverProgram, execute_registered_pipeline, execution_failure,
    verify_preprovisioned_program,
)


def ledger(**changes):
    initial = KernelObservation("a" * 32, (1, 23), 1_000_000, 0, 0, 0, False)
    return AggregateLedger(AggregateLimits(cpu_us=10, wall_ns=10_000_000,
                                          memory_bytes=1000, output_bytes=10,
                                          pids=2, work_units=10, **changes), initial)


def observation(run, *, cpu=0, memory=0, pids=0, populated=False, elapsed=100,
                **changes):
    return KernelObservation(run.run_id, run.cgroup_identity, 1_000_000 + elapsed,
                             cpu, memory, pids, populated, **changes)


class AggregateBudgetV2Tests(unittest.TestCase):
    def test_authentic_zombie_pid_charges_are_allowed_but_block_completion(self):
        run = ledger()
        run.begin_attempt("producer")
        run.observe(observation(run, pids=1, populated=False))
        with self.assertRaises(AppError):
            run.finish_attempt(exit_code=0, independent_check_passed=True)
        run.observe(observation(run, pids=0, populated=False, elapsed=200))
        self.assertTrue(run.finish_attempt(exit_code=0, independent_check_passed=True))

    def test_strict_limits_only_lower_receiver_caps(self):
        for values in ({"cpu_us": True}, {"cpu_us": 0}, {"unknown": 2},
                       {"pids": 33}, {"output_bytes": 2**64}):
            with self.subTest(values=values), self.assertRaises(AppError):
                AggregateLimits.parse(values)

    def test_two_workers_joint_cpu_is_cumulative_not_per_process(self):
        run = ledger()
        run.begin_attempt("producer")
        run.observe(observation(run, cpu=6, pids=1, populated=True))
        with self.assertRaises(AppError) as rejected:
            run.observe(observation(run, cpu=12, pids=2, populated=True, elapsed=200))
        self.assertEqual(rejected.exception.code, "AGGREGATE_EXHAUSTED")
        self.assertEqual(run.snapshot()["cpu_us"], 12)
        self.assertFalse(run.snapshot()["kernel_enforcement_verified"])

    def test_joint_memory_and_kernel_resource_events_exhaust(self):
        for changes in ({"memory": 1001}, {"pids": 3, "populated": True},
                        {"memory_max_events": 1}, {"oom_kill_events": 1},
                        {"pids_max_events": 1}):
            run = ledger()
            with self.subTest(changes=changes), self.assertRaises(AppError):
                run.observe(observation(run, **changes))
            self.assertEqual(run.snapshot()["status"], "BUDGET_EXHAUSTED")

    def test_failed_attempt_cannot_reset_total_cpu(self):
        run = ledger()
        run.begin_attempt("producer")
        run.observe(observation(run, cpu=1))
        self.assertTrue(run.finish_attempt(exit_code=0, independent_check_passed=True))
        run.begin_attempt("provider")
        run.observe(observation(run, cpu=6, elapsed=200))
        self.assertFalse(run.finish_attempt(exit_code=1, independent_check_passed=False))
        run.begin_attempt("provider")
        with self.assertRaises(AppError):
            run.observe(observation(run, cpu=12, elapsed=300))
        self.assertEqual(run.snapshot()["attempts"][1]["status"], "EXECUTION_FAILURE")
        self.assertEqual(run.snapshot()["cpu_us"], 12)

    def test_nested_attempt_counter_reset_and_foreign_cgroup_fail(self):
        run = ledger()
        run.begin_attempt("producer")
        with self.assertRaises(AppError):
            run.begin_attempt("producer")
        run.observe(observation(run, cpu=4))
        for sample in (observation(run, cpu=3, elapsed=200),
                       replace(observation(run, cpu=4), cgroup_identity=(1, 24)),
                       replace(observation(run, cpu=4), run_id="b" * 32)):
            with self.subTest(sample=sample), self.assertRaises(AppError):
                run.observe(sample)

    def test_all_outputs_and_failed_attempts_share_one_byte_budget(self):
        run = ledger()
        run.begin_attempt("producer")
        run.charge_output(6)
        run.finish_attempt(exit_code=1, independent_check_passed=False)
        run.begin_attempt("producer")
        with self.assertRaises(AppError):
            run.charge_output(5)
        self.assertEqual(run.snapshot()["output_bytes"], 11)

    def test_stage_cannot_finish_while_descendants_remain(self):
        run = ledger()
        run.begin_attempt("producer")
        run.observe(observation(run, pids=1, populated=True))
        with self.assertRaises(AppError) as rejected:
            run.finish_attempt(exit_code=0, independent_check_passed=True)
        self.assertEqual(rejected.exception.code, "AGGREGATE_DESCENDANTS")

    def test_cancellation_is_terminal_without_inventing_cleanup(self):
        run = ledger()
        run.begin_attempt("producer")
        run.observe(observation(run, cpu=4, pids=1, populated=True))
        run.cancel()
        self.assertEqual(run.snapshot()["status"], "CANCELLED_CLEANUP_UNVERIFIED")
        self.assertFalse(run.snapshot()["descendant_cleanup_verified"])
        with self.assertRaises(AppError):
            run.begin_attempt("provider")
        with self.assertRaises(AppError):
            run.seal_observations()

    def test_complete_accounting_never_claims_enforcement(self):
        run = ledger()
        for role in ("producer", "provider", "native_verifier", "independent_checker", "finalize"):
            run.begin_attempt(role)
            run.charge_work(1)
            run.finish_attempt(exit_code=0, independent_check_passed=True)
        result = run.seal_observations()
        self.assertEqual(result["status"], "OBSERVATIONS_COMPLETE_NOT_ENFORCEMENT")
        self.assertEqual(result["receiver_work_units"], 5)
        self.assertFalse(result["kernel_enforcement_verified"])
        self.assertFalse(result["descendant_cleanup_verified"])
        self.assertFalse(result["release_authorized"])

    def test_cpu_max_rate_is_not_a_cumulative_cpu_counter(self):
        self.assertEqual(kernel_fields("usage_usec 12\nuser_usec 9\nsystem_usec 3\n",
                                       required=("usage_usec",))["usage_usec"], 12)
        for raw in ("100000 100000\n", "usage_usec 1\nusage_usec 2\n",
                    "usage_usec -1\n", "usage_usec 01\n", "user_usec 2\n"):
            with self.subTest(raw=raw), self.assertRaises(AppError):
                kernel_fields(raw, required=("usage_usec",))

    def test_caller_cannot_promote_platform_or_spawn_an_arbitrary_program(self):
        self.assertEqual(ADMITTED_AGGREGATE_BACKENDS, ())
        with patch("os.fork", side_effect=AssertionError("must not spawn")):
            with self.assertRaises(AppError) as rejected:
                execute_registered_pipeline("provider.checked.v2",
                                            b'{"qualified":true,"command":"anything"}')
        self.assertEqual(rejected.exception.code, "PLATFORM_UNQUALIFIED")
        result = inspect_platform()
        self.assertFalse(result["aggregate_enforcement_qualified"])
        self.assertEqual(result["unexecuted_kernel_controls"], list(REQUIRED_KERNEL_CONTROLS))

    def test_executable_digest_does_not_authorize_execution(self):
        path = Path("/usr/bin/true")
        if not path.exists():
            # The entry point still fails closed, without a platform skip.
            with self.assertRaises(AppError):
                execute_registered_pipeline("provider.checked.v2", b"{}")
            return
        expected = sha256(path.read_bytes()).hexdigest()
        metadata = [os.lstat(item) for item in (path, *path.parents)]
        sealed = all(info.st_uid == 0 and not info.st_mode & 0o022 and
                     not stat.S_ISLNK(info.st_mode) for info in metadata)
        if sealed:
            result = verify_preprovisioned_program(ReceiverProgram("system.true", path, expected))
            self.assertEqual(result["status"], "IDENTITY_CHECKED_NOT_EXECUTION_ADMITTED")
            self.assertFalse(result["dependency_closure_checked"])
        else:
            # Some isolated filesystems remap owners. Preselect that real
            # condition before execution and require rejection, not a bypass.
            with self.assertRaises(AppError) as rejected:
                verify_preprovisioned_program(ReceiverProgram("system.true", path, expected))
            self.assertEqual(rejected.exception.code, "PROVIDER_IDENTITY")
        with self.assertRaises(AppError):
            verify_preprovisioned_program(ReceiverProgram("system.true", path, "0" * 64))
        with self.assertRaises(AppError):
            execute_registered_pipeline("system.true", b"{}")

    def test_provider_failure_never_becomes_a_mathematical_result(self):
        for code in (-9, 1, 2):
            result = execution_failure(code, "bounded provider did not return a checked receipt")
            self.assertEqual(result["status"], "EXECUTION_FAILURE")
            self.assertIsNone(result["mathematical_result"])
            self.assertIsNone(result["infeasible"])
            self.assertFalse(result["certificate_accepted"])


if __name__ == "__main__":
    unittest.main()
