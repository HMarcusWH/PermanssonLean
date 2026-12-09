"""Partial observation must retain failures and never grant full authority."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from verification.research import unified_installed_observation as observer
from verification.research.unified_installed_observation import Observation, NOT_EXECUTED, suite_summary


class PartialArtifactObservationControls(unittest.TestCase):
    def test_failure_retained_across_later_success_without_authority_promotion(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)
            obs = Observation(out, {"commit": "a" * 40, "tree": "b" * 40})
            def failed():
                raise ValueError("literal installed-suite failure")
            self.assertIsNone(obs.phase("failed-suite", failed))
            self.assertEqual(obs.phase("later-replay", lambda: {"arithmetic": "passed"}), {"arithmetic": "passed"})
            record = json.loads((out / "observation.json").read_text())
            self.assertEqual(record["phases"]["failed-suite"]["status"], "FAIL")
            self.assertIn("literal installed-suite failure", record["phases"]["failed-suite"]["message"])
            self.assertEqual(record["status"], "PARTIAL_ARTIFACT_OBSERVATION")
            self.assertTrue(all(v is False for v in record["authority"].values()))
            self.assertEqual(record["unexecuted_gates"], NOT_EXECUTED)
            self.assertTrue(all(v == "NOT_EXECUTED" for v in NOT_EXECUTED.values()))

    def test_resume_rejects_granted_authority_and_already_started_routes(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td); output = root / "observation"; output.mkdir()
            source = {"commit": "a" * 40, "tree": "b" * 40}
            for change in ("authority", "prior-route"):
                obs = Observation(output, source)
                if change == "authority":
                    obs.report["authority"]["production_qualified"] = True
                else:
                    obs.report["installed"]["existing-route"] = {"cases": {}}
                obs.save()
                with self.subTest(change=change), patch.object(observer.q, "source_identity", return_value=source):
                    with self.assertRaises(ValueError):
                        observer.resume_built_observation(root, Path("/synthetic/python"), root, output,
                            head=source["commit"], tree=source["tree"])
                self.assertFalse((output / "observation_before_checker_correction.json").exists())

    def test_suite_summary_preserves_method_level_failures_skips_and_missing_output(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "suite.json"
            self.assertEqual(suite_summary(out)["status"], "NOT_EXECUTED")
            out.write_text(json.dumps({"ran": 3, "discovered": ["a", "b", "c", "d"],
                "excluded": ["d"], "outcomes": {"a": "PASS", "b": "ERROR", "c": "SKIPPED"},
                "loader_errors": ["literal loader failure"]}))
            result = suite_summary(out)
            self.assertEqual(result["counts"], {"PASS": 1, "ERROR": 1, "SKIPPED": 1})
            self.assertEqual(result["nonpass_methods"], {"b": "ERROR", "c": "SKIPPED"})
            self.assertEqual(result["excluded"], ["d"])
            self.assertEqual(result["loader_errors"], ["literal loader failure"])
            self.assertEqual(result["discovered"], 4)


if __name__ == "__main__":
    unittest.main()
