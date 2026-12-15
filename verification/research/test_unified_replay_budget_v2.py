"""W1 measures observations, never hosted qualification."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verification.research import unified_replay_budget_v2 as budget
from verification.research.test_unified_policy_transition_v2 import STAGING_HEAD, STAGING_TREE, staged_checkout


class ReplayBudget(unittest.TestCase):
    def test_staged_budget_alone_is_unknown(self):
        report = budget._summary(budget.inspect_staging(staged_checkout(self)), {})
        self.assertEqual((report["source_commit"], report["source_tree"]), (STAGING_HEAD, STAGING_TREE))
        with self.assertRaisesRegex(ValueError, "historical gate or metadata changed: .*pyproject"):
            budget.inspect_staging()
        self.assertEqual(report["staging"], "INACTIVE_POLICY_AND_WORKFLOW_VERIFIED")
        self.assertEqual(report["active_workflows_preserved"], 26)
        self.assertEqual(report["producer_step_ceiling_minutes"], 346)
        self.assertEqual(report["historical_command_ceiling_minutes"], 520)
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertIsNone(report["slowest_step"])
        self.assertEqual(report["observations"], {})
        self.assertIn("pr155", report["missing"])
        self.assertIn("receiving", report["missing"])
        self.assertIn("verifier.verify", report["missing"])

    def observer(self):
        root = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(patch.object(budget, "inspect_staging",
                                       return_value={"source_commit": "a"*40, "source_tree": "b"*40}))
        self.enterContext(patch.object(budget.q, "source_identity"))
        return budget.Rehearsal(root)

    def test_sequential_sampling_covers_both_jobs_without_authority(self):
        watch = self.observer()
        with watch.stage("producer"):
            for name in budget.PRODUCER:
                with watch.stage(name):
                    if name == "replay":
                        for inner in budget.INNER:
                            with watch.stage(inner):
                                Path(watch.scratch, inner).write_bytes(b"probe")
        self.assertEqual(watch.report()["status"], "UNKNOWN")
        with watch.stage("verifier"):
            for name in budget.VERIFIER:
                with watch.stage(name):
                    Path(watch.scratch).stat()
        report = watch.report()
        self.assertEqual(report["status"], "OBSERVED_WITHIN_LIMITS")
        self.assertEqual(report["missing"], [])
        self.assertIn(report["slowest_step"], budget.STAGES)
        self.assertEqual(report["hosted_cold_feasibility"], "UNKNOWN")
        self.assertFalse(report["activation_authorized"] or report["release_authorized"])
        for row in report["observations"].values():
            self.assertGreater(row["wall_seconds"], 0)
            self.assertGreaterEqual(row["cpu_seconds"], 0)
            self.assertGreater(row["process_peak_rss_bytes"], 0)
            self.assertLessEqual(row["min_sampled_free_bytes"], row["free_bytes_end"])

    def test_failure_and_bad_order_are_terminal(self):
        watch = self.observer()
        with self.assertRaises(TimeoutError):
            with watch.stage("producer"), watch.stage("source"):
                raise TimeoutError()
        self.assertCountEqual(watch.report()["failed"], ["producer", "source"])
        with self.assertRaises(ValueError), watch.stage("producer"):
            self.fail()
        watch = self.observer()
        with self.assertRaises(ValueError), watch.stage("producer"), watch.stage("replay"):
            self.fail()
        self.assertEqual(watch.report()["status"], "FAILED_OR_EXHAUSTED")

    def test_source_is_rechecked_and_warm_directory_rejected(self):
        watch = self.observer()
        Path(watch.scratch, "cache").touch()
        with self.assertRaisesRegex(ValueError, "fresh scratch"):
            budget.Rehearsal(watch.scratch)
        with patch.object(budget, "inspect_staging", return_value={}):
            with self.assertRaisesRegex(ValueError, "staging changed"):
                watch.report()

    def test_timeout_at_limit_fails_even_with_other_observations_missing(self):
        for name, minutes in (("replay", 245), ("producer", 360), ("verifier", 20), ("pr155", 240)):
            with self.subTest(name=name):
                row = {"wall_seconds": minutes * 60, "completed": True}
                report = budget._summary({}, {name: row})
                self.assertEqual(report["exhausted"], [name])
                self.assertEqual(report["status"], "FAILED_OR_EXHAUSTED")
