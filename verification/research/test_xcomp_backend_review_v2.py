"""Synthetic role, scope and matrix checks. No kernel claim or admission is produced."""
from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from verification.research.xcomp import backend_review_v2 as b
from verification.research import runtime_pipeline_kernel_qualification_v2 as h
from verification.research import static_supervisor_kernel_qualification_v2 as s
from permansson_app.federation.platform_contract_v2 import require_aggregate_backend
from permansson_app.identity import canonical_bytes


class BackendReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.key = Path(tmp.name) / "synthetic.pem"
        cls.openssl("genpkey", "-algorithm", "ED25519", "-out", cls.key)
        cls.public = cls.openssl("pkey", "-in", cls.key, "-pubout", "-outform", "DER")[-32:].hex()

    @staticmethod
    def openssl(*args):
        return subprocess.run(["/usr/bin/openssl", *args], env={"OPENSSL_CONF": "/dev/null"},
                              capture_output=True, check=True, timeout=5).stdout

    def setUp(self):
        self.data = {"mode": "candidate", "selected_tuples": ["wire-v2", "lp-v2"],
                     "source": {"clean": True}, "execution_plan": {}}
        self.scope = {"backend": b.BACKEND, "commit": "a" * 40, "tree": "b" * 40,
                      "host_sha256": "0" * 64, "static_sha256": "1" * 64,
                      "runtime_sha256": "2" * 64, "provider_sources_sha256": "3" * 64,
                      "plan_binding_sha256": "4" * 64, "tuples": ["lp-v2"]}
        self.policy = {"format": "Permansson.XComp.BackendPolicy.v2", "public_key": self.public,
            "reviewer_id": "reviewer", "source_author_ids": ["engineer"], "independence_reviewed": True,
            "key_id": "test", "key_revoked": False, "latest_review_id": "abc", "revoked_review_ids": [],
            "issued_at": 90, "expires_at": 110, "scope_sha256": b.q.digest(self.scope)}
        self.statement = {"format": "Permansson.XComp.BackendReview.v2", "reviewer_id": "reviewer",
            "review_id": "abc", "key_id": "test", "issued_at": 85, "expires_at": 125,
            "decision": "APPROVE_CANDIDATE_ONLY", "scope": deepcopy(self.scope)}

    def sign(self):
        path = self.key.with_suffix(".json")
        path.write_bytes(canonical_bytes(self.statement))
        return {"statement": deepcopy(self.statement), "signature": self.openssl(
            "pkeyutl", "-sign", "-inkey", self.key, "-rawin", "-in", path).hex()}

    def test_approval_must_be_frozen_and_current_and_never_changes_public_dispatch(self):
        files = {"policy.json": self.policy, "review.json": self.sign(), "static.json": {}, "runtime.json": {}}
        def read(name):
            return b.q.encoded(files[name]), files[name]
        with patch.object(b, "_read", side_effect=read), patch.object(b, "_scope", return_value=self.scope), \
                patch.object(b.time, "time", return_value=100):
            self.assertEqual(b.recheck(self.data)["status"], "BLOCKED")
            self.data["candidate_backend_review"] = b.snapshot(self.data)
            self.assertEqual(b.recheck(self.data)["status"], b.APPROVED)
            self.assertFalse(b.inspect_platform()["aggregate_enforcement_qualified"])
            with self.assertRaises(b.AppError):
                require_aggregate_backend()
            self.policy["issued_at"] += 1
            self.assertEqual(b.recheck(self.data)["reason"], "BACKEND_REVIEW_CHANGED_AFTER_FREEZE")
            self.policy["revoked_review_ids"].append("abc")
            self.assertEqual(b.recheck(self.data)["status"], "BLOCKED")

    def test_missing_evidence_or_unqualified_plan_keeps_s2_closed(self):
        with patch.object(b, "_read", side_effect=FileNotFoundError):
            self.assertEqual(b.snapshot(self.data)["status"], "BLOCKED")
            self.data["candidate_backend_review"] = {"status": b.APPROVED}
            self.assertEqual(b.recheck(self.data)["status"], "BLOCKED")
            self.assertEqual(b.snapshot(dict(self.data, selected_tuples=["wire-v2"]))["status"], "NOT_APPLICABLE")

    def test_policy_and_signature_bind_exact_host_source_runtime_provision_and_evidence(self):
        envelope = self.sign()
        b._verify(self.policy, envelope, self.scope, 100)
        for key in self.scope:
            altered = dict(self.scope, **{key: "other"})
            with self.subTest(key=key), self.assertRaises(ValueError):
                b._verify(self.policy, envelope, altered, 100)
        envelope["statement"]["expires_at"] += 1
        with self.assertRaises(b.AppError):
            b._verify(self.policy, envelope, self.scope, 100)

    def test_rejected_expired_revoked_self_reviewed_and_superseded_decisions(self):
        signed = self.sign()
        for key, value in (("expires_at", 100), ("issued_at", 101), ("key_revoked", True),
                           ("source_author_ids", ["REVIEWER"]), ("source_author_ids", []),
                           ("independence_reviewed", False), ("latest_review_id", "later"),
                           ("revoked_review_ids", ["abc"]), ("expires_at", True), ("allow", True)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                b._verify(dict(self.policy, **{key: value}), signed, self.scope, 100)
        for key, value in (("decision", "WITHDRAWN"), ("expires_at", 100), ("issued_at", 101)):
            envelope = deepcopy(signed)
            envelope["statement"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                b._verify(self.policy, envelope, self.scope, 100)

    def matrices(self):
        def static_row(name):
            row = {"status": "OBSERVED_PASS_STATIC_SCOPE_ONLY", **h.AUTHORITY}
            if name in b.STATIC_LIFECYCLE:
                return dict(row, receiver_exit_code=-9 if name == "supervisor_death_kills_all_descendants" else 0,
                            ready={"cgroup": "synthetic"})
            raw = {"populated": False, "pids_current": 0}
            ledger = {"run_id": f"{b.REQUIRED_KERNEL_CONTROLS.index(name)+1:032x}"}
            row.update(accounting=ledger, kernel_after_cleanup=raw, details={}, cleanup_error=None,
                       failure={"code": "AGGREGATE_EXHAUSTED"}, result=None)
            if name in ("joint_cpu_usage_exceeds_single_run_budget", "failed_attempt_usage_remains_charged"):
                raw["cpu_us"] = 300001
                if name == "failed_attempt_usage_remains_charged":
                    ledger["attempts"] = [{"status": "EXECUTION_FAILURE"}, {"cpu_start_us": 200000}]
                    row["details"]["after_failed_attempt"] = {"cpu_us": 200000}
            elif name == "joint_memory_peak_exceeds_single_run_budget":
                raw.update(memory_max_events=1, oom_events=0)
            elif name == "fork_expansion_hits_pids_max":
                raw["pids_max_events"] = 1
            elif name == "combined_stream_and_artifact_output_exhaustion":
                ledger["output_bytes"] = 1025
            elif name == "descendant_survives_leader_exit_is_killed":
                row.update(failure=None, result={"reason": "DESCENDANTS_AFTER_LEADER_EXIT"})
            else:
                row.update(failure=None, result={"status": "LITERAL_OBSERVED_PASS"})
                if name == "atomic_publication_only_after_quiescent_success":
                    attempts = [dict(row["result"], role=role) for role in s.ROLES]
                    row.update(result=attempts[-1], details={"published_path": "published-" + ledger["run_id"],
                               "publication": {"accounting": deepcopy(ledger), "attempts": attempts}})
            return row
        static = {"format": "Permansson.StaticKernelCandidateObservation.v2",
                  "status": "LOCAL_STATIC_KERNEL_CONTROLS_OBSERVED_REVIEW_REQUIRED",
                  "controls": {k: static_row(k) for k in b.REQUIRED_KERNEL_CONTROLS},
                  "supplemental": {b.STATIC_EXTRA: static_row(b.STATIC_EXTRA)}}
        runtime = h.report_for({})
        runtime["status"] = "LOCAL_RUNTIME_PIPELINE_CONTROLS_OBSERVED_REVIEW_REQUIRED"
        for row in runtime["controls"].values():
            row.update(status=h.PASS, mathematical_result=None, evidence_directory="synthetic", **h.AUTHORITY)
        return static, runtime

    def test_intact_matrix_rejects_one_changed_static_measurement(self):
        static, runtime = self.matrices()
        with patch.object(b, "_dynamic"):
            b._check_reports(static, runtime)
            control = static["controls"]["joint_cpu_usage_exceeds_single_run_budget"]
            control["kernel_after_cleanup"]["cpu_us"] = 300000
            with self.assertRaisesRegex(ValueError, "cumulative CPU"):
                b._check_reports(static, runtime)

    def test_no_partial_static_or_runtime_matrix_and_no_promotion(self):
        static, runtime = self.matrices()
        with patch.object(b, "_dynamic") as check:
            b._check_reports(static, runtime)
            self.assertEqual(check.call_count, 18)
            for group in (static["controls"], static["supplemental"], runtime["controls"]):
                for name in list(group):
                    row = group.pop(name)
                    with self.subTest(name=name), self.assertRaises(ValueError):
                        b._check_reports(static, runtime)
                    group[name] = row
            runtime["controls"]["I05.D05"]["release_authorized"] = True
            with self.assertRaises(ValueError):
                b._check_reports(static, runtime)

    def test_discriminator_labels_alone_do_not_prove_i05(self):
        for ident in ("I05.D01", "I05.D02", "I05.D03", "I05.D04", "I05.D05"):
            with self.subTest(ident=ident), self.assertRaises((KeyError, ValueError)):
                b._dynamic({"status": h.PASS, "details": {}}, h.CONTROLS[ident][1])
        with self.assertRaises(ValueError):
            b._dynamic({"details": {"outer_failure": {"code": "AGGREGATE_EXHAUSTED", "observation": {
                "kernel_after_cleanup": {"pids_current": 0, "populated": False, "pids_max_events": 0}
            }}}}, "pids")

    def test_s2_requires_verified_review_even_if_platform_boolean_is_true(self):
        q = b.q
        data = q.freeze(tuples=["lp-v2"]).data()
        data.update(mode="candidate", execution_plan={}, candidate_backend_review={"status": b.APPROVED})
        data["source"]["clean"] = True
        frozen = q.FrozenSelection(q.encoded(data), q.ROOT)
        controls = q.ControlRun(frozen.identity, tuple({"test_id": name, "status": "PASS"}
            for name in q._required_tests(data)), b"synthetic", True)
        with patch.object(q, "source_snapshot", return_value=data["source"]), \
                patch.object(q, "inspect_platform", return_value={"aggregate_enforcement_qualified": True}), \
                patch.object(b, "_read", side_effect=FileNotFoundError):
            report = q.qualify(frozen, controls)
            self.assertIn("AGGREGATE_KERNEL_BACKEND_NOT_QUALIFIED",
                          report["tuples"]["lp-v2"]["stages"]["S2"]["blockers"])
            self.assertFalse(report["selected_candidate_S3_qualified"])
            with patch.object(b, "recheck", return_value={"status": b.APPROVED, "tuples": ["lp-v2"]}):
                report = q.qualify(frozen, controls)
                blockers = report["tuples"]["lp-v2"]["stages"]["S2"]["blockers"]
                self.assertNotIn("AGGREGATE_KERNEL_BACKEND_NOT_QUALIFIED", blockers)
                self.assertIn("EXECUTION_EVIDENCE_NOT_OBSERVED:native", blockers)
                self.assertFalse(report["selected_candidate_S3_qualified"])
                self.assertFalse(report["release_authorized"])


if __name__ == "__main__":
    unittest.main()
