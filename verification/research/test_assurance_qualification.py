import copy
from dataclasses import asdict
import json
import os
from pathlib import Path
import tempfile
import sys
import unittest
from types import SimpleNamespace
from unittest.mock import Mock

from verification.integrity.ci_context import CheckContext, REPOSITORY
from verification.integrity.policy import ACCEPTED_RELEASE
from verification.research.assurance_qualification import FORMAT, compare_pr, qualify, read_registry, run_tests


class AssuranceQualification(unittest.TestCase):
    def test_registry_keeps_external_authorities_separate(self):
        scope = read_registry()
        rows = scope["scenarios"]
        self.assertEqual(len({r["id"] for r in rows}), len(rows))
        self.assertEqual({r["kind"] for r in scope["external_replays"]},
                         {"encabulator-native", "portable-linear", "signed-gram", "opica", "ffbbp"})
        self.assertIn("ffbbp_distribution", scope["external_decisions"])
        self.assertIn("independent_acceptance", scope["external_decisions"])
        self.assertFalse(scope["active"])

    def test_cross_tree_or_incomplete_report_rejected(self):
        scope = read_registry()
        row = scope["scenarios"][0]
        base, head, merge, tree = (c * 40 for c in "abcd")
        context = CheckContext(REPOSITORY, ACCEPTED_RELEASE, merge, tree, "pull_request",
                               pr_number=153, head_sha=head, base_sha=base, run_id=1, run_attempt=1)
        repo = Mock()
        repo.commit.return_value = SimpleNamespace(parents=(base, head), tree=tree)
        checksum = "1" * 64
        report = {"format": FORMAT, "context": asdict(context), "scope_sha256": checksum,
                  "modules": sorted(row["lean_modules"]), "build_log_sha256": checksum,
                  "scenarios": [{"id": row["id"], "status": "EXECUTED", "authority": row["authority"],
                                 "lean_probe_logs": {p: checksum for p in row.get("lean_probes", [])}, "tests": row["tests"],
                                 "passed": len(row["tests"]), "log_sha256": checksum}]}
        self.assertTrue(compare_pr(repo, context, report, head, checksum, [row])["same_tree"])
        bad = copy.deepcopy(report)
        bad["scenarios"][0]["tests"] = ["unrelated"]
        with self.assertRaises(ValueError):
            compare_pr(repo, context, bad, head, checksum, [row])
        repo.commit.return_value = SimpleNamespace(parents=(base, head), tree=head)
        with self.assertRaises(ValueError):
            compare_pr(repo, context, report, head, checksum, [row])

    @unittest.skipUnless(sys.platform == "linux", "Linux native profile")
    def test_provider_failure_can_retry_and_racing_output_survives(self):
        from verification.research.assurance_provider_run import stage_evidence
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "result"
            with self.assertRaises(ValueError), stage_evidence(out) as pending:
                (pending / "partial").write_text("partial")
                raise ValueError("provider rejected")
            self.assertFalse(out.exists())
            with self.assertRaises(FileExistsError), stage_evidence(out):
                with stage_evidence(out) as first:
                    (first / "complete").write_text("qualified")
            self.assertEqual([p.name for p in out.iterdir()], ["complete"])

    def test_unknown_inventory_is_a_failure(self):
        with self.assertRaises(ValueError):
            run_tests(["test_benchmark_candidate.BenchmarkCandidate.test_missing_required_method"])

    @unittest.skipUnless(os.environ.get("GITHUB_ACTIONS") == "true", "requires an actual hosted check")
    def test_source_bound_hosted_qualification(self):
        result = qualify()
        self.assertIn(result["context"]["event"], ("pull_request", "push"))
        print("PROVIDER_ASSURANCE_QUALIFICATION " + json.dumps(result, sort_keys=True), flush=True)
