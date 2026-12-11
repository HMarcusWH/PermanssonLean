"""Actual Ed25519 verification around synthetic v2 transcript fixtures.

The signature tests authenticate ephemeral test-key statements; the fixtures do
not represent actual compiler events or independently certified mathematics.
"""
from contextlib import closing
from copy import deepcopy
import sqlite3
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_candidate_evidence_routes import Receiver
from test_subject_binding_v2 import DESCRIPTOR, fixture

from permansson_app.bundle import create_detached_manifest
from permansson_app.errors import AppError
from permansson_app.federation.trust_policy_v2 import PURPOSE, verify_execution
from permansson_app.identity import canonical_bytes
from permansson_app.proof.receiving_execution_v2 import assess


class ProviderOriginV2Tests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        parent = Path(self.temp.name)
        self.selected, self.artifacts, self.expected = fixture()
        self.root = parent / "bundle"
        self.root.mkdir()
        for name, raw in self.artifacts.items():
            (self.root / name).write_bytes(raw)
        self.receiver = Receiver(parent, PURPOSE, self.expected["source"])
        self.receiver.scope.update(capability=self.selected.profile, subject_sha256=self.selected.subject_sha256)
        self.receiver.policy["keys"]["key1"]["capability"] = self.selected.profile
        self.receiver.write("policy", self.receiver.policy)
        self.receiver.write("request", self.receiver.request)
        self.receiver.write("proof_subject.v2", DESCRIPTOR)
        self.receiver.write("proof_expectation.v2", self.expected)

    def manifest(self):
        return create_detached_manifest(self.root, scope=self.selected.profile,
                                        source_commit=self.expected["source"]["source_commit"],
                                        source_tree=self.expected["source"]["source_tree"])

    def verify(self, manifest=None, envelope=None):
        manifest = self.manifest() if manifest is None else manifest
        envelope = self.receiver.envelope(manifest) if envelope is None else envelope
        return verify_execution(self.receiver.receiver, self.root, manifest, envelope)

    def test_I03_D06_signed_intake_is_read_only_and_consumes_nonce_once(self):
        manifest = self.manifest()
        envelope = self.receiver.envelope(manifest)
        # Observe real SQLite connections, rather than mocking transactions.
        # Both successful consumption and the rejected replay must close.
        connect = sqlite3.connect
        connections = []
        def tracked(*args, **kwargs):
            connection = connect(*args, **kwargs)
            connections.append(connection)
            self.addCleanup(connection.close)
            return connection
        with patch("permansson_app.federation.origin.sqlite3.connect", side_effect=tracked):
            with patch("permansson_app.proof.receiving_execution_v2.run_local",
                       side_effect=AssertionError("intake attempted to execute source")):
                result = self.verify(manifest, envelope)
            self.assertTrue(result["origin_authenticated"])
            self.assertEqual(result["status"], "SIGNED_RECEIVING_EVIDENCE_MATCHED_REVIEW_REQUIRED")
            self.assertFalse(result["hosted_run_authenticated"])
            self.assertFalse(result["permission_to_execute"])
            self.assertFalse(result["independent_math_certification"])
            self.assertFalse(result["application_release_authorized"])
            with self.assertRaisesRegex(AppError, "already consumed"):
                self.verify(manifest, envelope)
        self.assertEqual(len(connections), 2)
        for connection in connections:
            with self.assertRaisesRegex(sqlite3.ProgrammingError, "closed database"):
                connection.execute("SELECT 1")
        # A separate real connection must see the committed first use and no
        # extra row from the rejected replay. Close this test connection too.
        with closing(connect(self.receiver.receiver / "seen.sqlite3")) as db:
            self.assertEqual(db.execute("SELECT audience, nonce FROM seen").fetchall(),
                             [(envelope["statement"]["audience"], envelope["statement"]["nonce"])])

    def test_valid_signature_does_not_fix_wrong_goal_source(self):
        (self.root / "Instance.lean").write_text("theorem unrelated : True := trivial\n")
        with self.assertRaises(AppError):
            self.verify()
        self.assertFalse((self.receiver.receiver / "seen.sqlite3").exists())

    def test_valid_signature_does_not_fix_stale_attempt_or_executable(self):
        import json
        meta = json.loads(self.artifacts["Execution.json"])
        for field in ("attempt", "binary"):
            wrong = deepcopy(meta)
            if field == "attempt":
                wrong["attempt"]["run_attempt"] += 1
            else:
                wrong["source"]["compiler_executable_sha256"] = "9" * 64
            (self.root / "Execution.json").write_bytes(canonical_bytes(wrong))
            with self.subTest(field=field), self.assertRaises(AppError):
                self.verify()
        self.assertFalse((self.receiver.receiver / "seen.sqlite3").exists())

    def test_I03_D03_expired_revoked_wrong_nonce_and_wrong_purpose_are_rejected(self):
        manifest = self.manifest()
        for changed in ({"expires_at": self.receiver.now - 1}, {"nonce": "7" * 64},
                        {"purpose": "detached_data"}, {"purpose": "proof_execution"},
                        {"audience": "foreign"}):
            with self.subTest(changed=changed), self.assertRaises(AppError):
                self.verify(manifest, self.receiver.envelope(manifest, **changed))
        signed = self.receiver.envelope(manifest)
        bad = deepcopy(self.receiver.policy)
        bad["keys"]["key1"]["revoked"] = True
        self.receiver.write("policy", bad)
        with self.assertRaises(AppError):
            self.verify(manifest, signed)
        self.receiver.write("policy", self.receiver.policy)
        bad = deepcopy(self.receiver.policy)
        bad["revoked_manifests"] = [signed["statement"]["manifest_sha256"]]
        self.receiver.write("policy", bad)
        with self.assertRaises(AppError):
            self.verify(manifest, signed)

    def test_receiver_expected_types_cannot_change_during_intake(self):
        def changed(*args):
            result = assess(*args)
            other = deepcopy(self.expected)
            other["declarations"][0]["elaborated_type"] = "changed expected type"
            self.receiver.write("proof_expectation.v2", other)
            return result
        with patch("permansson_app.federation.trust_policy_v2.assess", side_effect=changed):
            with self.assertRaisesRegex(AppError, "changed"):
                self.verify()
        self.assertFalse((self.receiver.receiver / "seen.sqlite3").exists())

    def test_hosted_identifiers_in_signed_statement_do_not_authenticate_github(self):
        import json
        attempt = {"kind": "github_actions", "id": "test-provider-job", "run_id": 123,
                   "run_attempt": 2, "job_id": 456,
                   "checkout_commit": self.expected["source"]["source_commit"]}
        expected = deepcopy(self.expected)
        expected["attempt"] = attempt
        meta = json.loads(self.artifacts["Execution.json"])
        meta["attempt"] = attempt
        (self.root / "Execution.json").write_bytes(canonical_bytes(meta))
        self.receiver.write("proof_expectation.v2", expected)
        result = self.verify()
        self.assertTrue(result["origin_authenticated"])
        self.assertEqual(result["attempt"]["run_attempt"], 2)
        self.assertFalse(result["hosted_run_authenticated"])


if __name__ == "__main__":
    unittest.main()
