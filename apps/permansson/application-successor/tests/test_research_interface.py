"""Public research requests, result verification and projection regressions."""
from copy import deepcopy
from hashlib import sha256
import unittest
from unittest.mock import patch

from permansson_app.identity import canonical_bytes
from permansson_app.research import catalogue, example, projection_check
from permansson_app.successor_candidate_v2 import compute


class ResearchInterface(unittest.TestCase):
    def setUp(self):
        self.body = example("projected_certificate")
        self.raw = canonical_bytes(self.body)

    def test_paper_index(self):
        calculations = {"4.2", "5.2", "4.6", "4.7", "10.2", "24.5", "35.1", "12.3",
                        "13.2", "16.2", "16.3", "H.2", "6.3", "6.4", "6.5", "6.6",
                        "28.6", "25.1", "28.5", "N.2", "N.4"}
        rows = catalogue()
        self.assertFalse(calculations - {ref for row in rows.values() for ref in row["paper"]})
        for name, info in rows.items():
            self.assertTrue(info["purpose"])
            self.assertIn("subject", example(name))

    def test_unknown_operation_and_invalid_shape(self):
        for delta in [{"extra": True}, {"operation": ".."}, {"operation": []},
                      {"operation": True}, {"subject": 1}]:
            with self.subTest(delta=delta), self.assertRaises(ValueError):
                compute(canonical_bytes(dict(self.body, **delta)))

    def test_literal_and_semantic_identity(self):
        a, b = compute(self.raw), compute(self.raw + b"\n")
        self.assertEqual(a["request_bytes_sha256"], sha256(self.raw).hexdigest())
        self.assertEqual(a["request_semantic_sha256"], b["request_semantic_sha256"])
        self.assertEqual(a, compute(self.raw, a))
        with self.assertRaises(ValueError):
            compute(self.raw, b)

    def test_reject_modified_claims_result_and_type(self):
        receipt = compute(self.raw)
        for key, value in (("claims", {"release_authorized": True}), ("checked", 1),
                           ("result", {}), ("paper", ["4.2"])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                compute(self.raw, dict(receipt, **{key: value}))

    def test_checker_must_agree_without_mutating(self):
        def rewrite(_, __, result):
            result.clear()
            return True
        for effect in (rewrite, lambda *args: False, lambda *args: 1):
            with patch.object(projection_check, "verify", side_effect=effect), self.assertRaises(ValueError):
                compute(self.raw)

    def test_projection_is_a_comparison_of_two_checked_certificates(self):
        result = compute(self.raw)["result"]
        for level in ("fine", "coarse"):
            self.assertEqual(result[level]["certificate_status"], "FINITE_CONSTITUTIVE_CERTIFICATE")
        self.assertEqual(result["row_tv"], ["0", "0"])
        self.assertEqual(result["margin_floor"], "1")
        self.assertEqual(result["persistence_floor"], "1")
        for key in ("margin_floor", "persistence_floor"):
            self.assertFalse(projection_check.verify("projected_certificate", self.body["subject"],
                                                     dict(result, **{key: "0"})))

    def test_coarse_model_can_lose_the_certificate(self):
        coarse = self.body["subject"]["coarse"]
        for m in (coarse["baseline"], coarse["intervention"]["treated"]):
            for row in m["P"]:
                if row["x"] == "ab" and row["a"] == "move":
                    row["weights"] = {"ab": "1", "c": "0", "out": "0"}
        r = compute(canonical_bytes(self.body))["result"]
        self.assertEqual(r["fine"]["uniform_margin"], "1")
        self.assertEqual(r["coarse"]["certificate_status"], "NOT_CERTIFIED")
        self.assertEqual(r["row_tv"], ["0", "1"])
        self.assertEqual(r["margin_floor"], "0")
        self.assertEqual(r["coarse"]["uniform_margin"], "0")
        self.assertEqual(canonical_bytes(example("projected_certificate")), self.raw)

    def test_projection_rejects_misalignment(self):
        for mapping in ([False, 0, 1, 2], [0, 1, 2], [0, 0, 1, 1], [0, 0, 2, 1]):
            self.body["subject"]["projection"] = mapping
            with self.subTest(p=mapping), self.assertRaises(ValueError):
                compute(canonical_bytes(self.body))
        for key, value in (("eta", "1"), ("horizon", 1)):
            body = example("projected_certificate")
            body["subject"]["coarse"][key] = value
            with self.assertRaises(ValueError):
                compute(canonical_bytes(body))
