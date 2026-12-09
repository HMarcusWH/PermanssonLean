"""Admission-boundary tests, explicitly distinct from unexecuted kernel controls.

No backend is admitted in v2. These checks verify fail-closed routing and honest
qualification reporting. They do not test a real process tree or claim that a
descendant was killed. Such controls remain enumerated as unexecuted.
"""
from pathlib import Path
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.errors import AppError
from permansson_app.federation.platform_contract_v2 import (
    REQUIRED_KERNEL_CONTROLS, inspect_platform,
)
from permansson_app.federation.aggregate_budget_v2 import AggregateLimits
from permansson_app.federation.worker_supervisor_v2 import CgroupBudgetDomain, execute_registered_pipeline


class ProviderProcessTreeAdmissionTests(unittest.TestCase):
    def test_unqualified_kernel_observation_stays_blocked(self):
        result = inspect_platform()
        self.assertEqual(result["status"], "BLOCKED_KERNEL_QUALIFICATION")
        self.assertEqual(result["admitted_backends"], [])
        self.assertFalse(result["aggregate_enforcement_qualified"])
        self.assertIn("supervisor_death_kills_all_descendants", result["unexecuted_kernel_controls"])
        self.assertIn("worker_cannot_move_out_of_cgroup", result["unexecuted_kernel_controls"])
        self.assertEqual(set(result["unexecuted_kernel_controls"]), set(REQUIRED_KERNEL_CONTROLS))

    def test_no_environment_switch_can_enable_unsupported_process_execution(self):
        with patch.dict("os.environ", {"PERMANSSON_AGGREGATE_QUALIFIED": "1",
                                      "PERMANSSON_ALLOW_UNQUALIFIED": "1"}):
            with self.assertRaises(AppError) as rejected:
                execute_registered_pipeline("external.provider.v2", b'{"release_authorized":true}')
        self.assertEqual(rejected.exception.code, "PLATFORM_UNQUALIFIED")

    def test_ordinary_files_cannot_impersonate_a_kernel_cgroup(self):
        # This is an actual statfs rejection, not a mock kernel qualification.
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            for name in ("cgroup.controllers", "cgroup.subtree_control"):
                (root / name).write_text("cpu memory pids\n")
            (root / "cpu.stat").write_text("usage_usec 0\n")
            fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
            try:
                with self.assertRaises(AppError) as rejected:
                    CgroupBudgetDomain._require_cgroup2(fd)
            finally:
                os.close(fd)
            self.assertEqual(rejected.exception.code, "PLATFORM_UNQUALIFIED")

    def test_unprivileged_provisioning_fails_before_kernel_writes(self):
        with patch("os.geteuid", return_value=65534), \
             patch("os.mkdir", side_effect=AssertionError("must not create a domain")):
            with self.assertRaises(AppError) as rejected:
                CgroupBudgetDomain(Path("/sys/fs/cgroup"), AggregateLimits())
        self.assertEqual(rejected.exception.code, "PLATFORM_UNQUALIFIED")


if __name__ == "__main__":
    unittest.main()
