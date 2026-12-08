import copy
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

from permansson_app.bundle import create_detached_manifest
from permansson_app.errors import AppError
from permansson_app.expert.nonfinite_contract import ATTAINMENT, CAPABILITY, DUALITY, FORMAT, instance
from permansson_app.federation.origin import verify_origin
from permansson_app.identity import canonical_bytes
from permansson_app.proof.evidence_consumer import DECLARATION, REPO, TOOLCHAIN, _assess, audit_source, hash_bytes, verify_execution

MODEL = {"format": FORMAT, "theorem": DUALITY, "left_dirac_atom": -2, "right_dirac_atom": 3, "anchor": 0}


class Receiver:
    """Ephemeral test authority, held outside the exchanged directory."""
    def __init__(self, parent, purpose, source, model=MODEL):
        self.model = model
        self.receiver = parent / "receiver"
        self.receiver.mkdir()
        self.key = parent / "ephemeral.pem"
        subprocess.run(["/usr/bin/openssl", "genpkey", "-algorithm", "Ed25519", "-out", self.key], check=True)
        public = subprocess.check_output(["/usr/bin/openssl", "pkey", "-in", self.key, "-pubout", "-outform", "DER"])
        self.scope = {"provider": "test-builder", "repository": REPO, "capability": CAPABILITY,
                      "source_commit": source["source_commit"], "source_tree": source["source_tree"],
                      "subject_sha256": instance(model).subject_sha256}
        self.now = int(time.time())
        self.policy = {"format": "Permansson.App.OriginPolicy.v1", "audience": "test-receiver",
                       "keys": {"key1": {"public_key": public[-32:].hex(), "provider": "test-builder",
                                         "repository": REPO, "capability": CAPABILITY, "purpose": purpose,
                                         "valid_from": self.now - 3000, "valid_until": self.now + 3000,
                                         "revoked": False}}, "max_age_seconds": 900, "revoked_manifests": []}
        self.request = {"scope": self.scope, "nonce": "8" * 64}
        self.write("request", self.request)
        self.write("policy", self.policy)
        self.write("model", model)
        self.write("source", source)

    def write(self, name, obj):
        (self.receiver / (name + ".json")).write_bytes(canonical_bytes(obj))

    def envelope(self, manifest, **updates):
        statement = {"format": "Permansson.App.DetachedAttestation.v1", "algorithm": "Ed25519",
                     "audience": self.policy["audience"], "key_id": "key1", "scope": self.scope,
                     "purpose": self.policy["keys"]["key1"]["purpose"], "nonce": self.request["nonce"],
                     "issued_at": self.now - 15, "expires_at": self.now + 120,
                     "manifest_sha256": hash_bytes(canonical_bytes(manifest)), **updates}
        msg = self.receiver.parent / "sign-input"
        msg.write_bytes(canonical_bytes(statement))
        signature = subprocess.check_output(["/usr/bin/openssl", "pkeyutl", "-sign", "-inkey", self.key,
                                              "-rawin", "-in", msg])
        return {"statement": statement, "signature": signature.hex()}


class CandidateEvidenceRoutes(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.parent = Path(self.tmp.name)
        self.root = self.parent / "bundle"
        self.root.mkdir()
        self.source = {"source_commit": "1" * 40, "source_tree": "2" * 40}
        (self.root / "text").write_bytes(b"data only")
        self.manifest = create_detached_manifest(self.root, scope=CAPABILITY, **self.source)
        self.rcv = Receiver(self.parent, "detached_data", self.source)

    def call(self, envelope):
        return verify_origin(self.rcv.receiver, self.root, self.manifest, envelope)

    def test_origin_verifies_bytes_and_consumes_challenge_once(self):
        envelope = self.rcv.envelope(self.manifest)
        result = self.call(envelope)
        self.assertTrue(result["origin_authenticated"])
        self.assertFalse(result["permission_to_execute"])
        self.assertFalse(result["independent_math_certification"])
        with self.assertRaisesRegex(AppError, "already consumed"):
            self.call(envelope)

    def test_concurrent_receivers_commit_at_most_once(self):
        envelope = self.rcv.envelope(self.manifest)
        def verify():
            try:
                return self.call(envelope)["origin_authenticated"]
            except AppError as exc:
                self.assertEqual(exc.code, "ATTESTATION_REPLAY")
                return False
        with ThreadPoolExecutor(4) as pool:
            self.assertEqual(sum(pool.map(lambda _: verify(), range(4))), 1)

    def test_revocation_wrong_source_purpose_scope_stale_and_forgery(self):
        now = self.rcv.now
        for change in ({"expires_at": now}, {"issued_at": now + 10}, {"expires_at": now + 2000},
                       {"purpose": "proof_execution"}, {"key_id": "other"}, {"audience": "foreign"},
                       {"nonce": "7" * 64}, {"manifest_sha256": "7" * 64},
                       {"scope": {**self.rcv.scope, "capability": "other"}},
                       {"scope": {**self.rcv.scope, "source_tree": "0" * 40}},
                       {"scope": {**self.rcv.scope, "provider": "other"}}):
            with self.subTest(change=change), self.assertRaises(AppError):
                self.call(self.rcv.envelope(self.manifest, **change))
        envelope = self.rcv.envelope(self.manifest)
        with self.assertRaisesRegex(AppError, "signature"):
            self.call({**envelope, "signature": "0" * 128})
        original = copy.deepcopy(self.rcv.policy)
        for policy in ({**original, "revoked_manifests": [envelope["statement"]["manifest_sha256"]]},
                       {**original, "keys": {"key1": {**original["keys"]["key1"], "revoked": True}}},
                       {**original, "keys": {"key1": {**original["keys"]["key1"], "capability": "other"}}}):
            self.rcv.write("policy", policy)
            with self.assertRaises(AppError):
                self.call(envelope)
        self.rcv.write("policy", original)
        (self.root / "text").write_bytes(b"substitution")
        with self.assertRaises(AppError):
            self.call(envelope)

    def test_nonfinite_requests_bind_models_and_allow_only_closed_premises(self):
        baseline = instance(MODEL)
        for name in ("left_dirac_atom", "right_dirac_atom", "anchor"):
            variant = instance({**MODEL, name: 11})
            self.assertNotEqual(baseline.source, variant.source)
            self.assertNotEqual(baseline.subject_sha256, variant.subject_sha256)
        self.assertIn("normalizedPotentials", instance({**MODEL, "theorem": ATTAINMENT}).theorem_type)
        for request in ({"theorem": DUALITY}, {**MODEL, "left_dirac_atom": True}, {**MODEL, "anchor": 10**9},
                        {**MODEL, "proof": "sorry"}, {**MODEL, "theorem": "evaluate_supremum"}):
            with self.assertRaises(AppError):
                instance(request)

    def test_proof_gate_rejects_bare_data_origin_and_math_substitutions(self):
        with self.assertRaises(AppError):
            verify_execution(self.rcv.receiver, self.root, self.manifest, self.rcv.envelope(self.manifest))
        model = instance(MODEL)
        version = b"Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit " + b"a" * 40 + b", Release)\n"
        source = {**self.source, "toolchain": TOOLCHAIN, "manifest_sha256": "5" * 64,
                  "dependencies_sha256": "4" * 64, "compiler_sha256": hash_bytes(version)}
        meta = {"format": "Permansson.App.ProofExecution.v1", "source": source,
                "subject_sha256": model.subject_sha256, "theorem": model.theorem,
                "declaration": DECLARATION, "compiler_exit": 0, "audit_exit": 0, "mutation_exit": 1}
        line = next(i for i, s in enumerate(model.mutant.splitlines(), 1) if s.startswith("  exact "))
        bundle = {"Execution.json": canonical_bytes(meta), "Instance.lean": model.source.encode(),
                  "Mutation.lean": model.mutant.encode(), "Audit.lean": audit_source(model).encode(),
                  "compiler.log": version, "build.log": b"fixture", "positive.log": b"",
                  "negative.log": (f"Mutation.lean:{line}:9: error: Type mismatch\n  {DUALITY} ...\n"
                                   "has type\n  fixture\nbut is expected to have type\n  False\n").encode(),
                  "audit.log": f"'{DECLARATION}' depends on axioms: [propext]\n".encode()}
        self.assertEqual(_assess(bundle, MODEL, source, provider="fixture")["status"], "TRANSCRIPT_CONSISTENT_ONLY")
        for mutation in ({"Execution.json": canonical_bytes({**meta, "subject_sha256": "2" * 64})},
                         {"Execution.json": canonical_bytes({**meta, "mutation_exit": 0})},
                         {"Execution.json": canonical_bytes({**meta, "approved": True})},
                         {"Execution.json": canonical_bytes({**meta, "source": {**source, "dependencies_sha256": "9"*64}})},
                         {"Audit.lean": b"example : True := trivial"}, {"negative.log": b"failed to import"},
                         {"Mutation.lean": b"malformed"}, {"Instance.lean": b"axiom wrong : False"},
                         {"audit.log": f"'{DECLARATION}' depends on axioms: [sorryAx]".encode()}):
            with self.subTest(mutation=list(mutation)), self.assertRaises(AppError):
                _assess({**bundle, **mutation}, MODEL, source, provider="test-builder")


if __name__ == "__main__":
    unittest.main()
