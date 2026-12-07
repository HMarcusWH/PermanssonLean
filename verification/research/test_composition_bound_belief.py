"""R5b actual provider receipt composition and fixed-scope tamper regressions."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
for p in (ROOT, APP):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from permansson_app.engines.belief_tree import propose_belief_tree
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes
from permansson_app.proof.belief_emit import emit_source
from verification.research.composition.belief_tree_binding import (
    wrap_request, compose_belief_tree, verify_belief_composition)
from verification.research.composition.belief_tree_emit import (
    emit_bound_belief, GEN_DECLS)

FIXTURE = APP / "permansson_app/data/examples/belief_tree.v1.json"


def provider_request():
    return json.loads(FIXTURE.read_bytes())


def candidate():
    p = provider_request()
    raw = wrap_request(p)
    wire = compose_belief_tree(raw, canonical_bytes(propose_belief_tree(p)))
    return raw, wire, verify_belief_composition(raw, wire)


class BoundBeliefCompositionTests(unittest.TestCase):
    def test_actual_provider_and_literal_path_oracle(self):
        raw, wire, checked = candidate()
        obj = json.loads(wire)
        self.assertEqual(checked["status"], "VERIFIED_EXACT_RATIONAL_CANDIDATE")
        self.assertEqual(checked["result"], {
            "law": ["55/64", "9/64"], "selected_value": "55/64",
            "optimum": "55/64", "blind": "3/4", "gain": "7/64",
            "initial_observation_law": ["1/2", "1/2", "0"],
            "complete_plans": 64, "blind_plans": 4, "positive_alphabet_size": 2})
        self.assertEqual(checked["request_bytes_sha256"], sha256(raw).hexdigest())
        self.assertEqual(checked["receipt_bytes_sha256"], sha256(wire).hexdigest())
        self.assertEqual(checked["provider_receipt_sha256"],
                         sha256(canonical_bytes(obj["provider_receipt"])).hexdigest())
        self.assertEqual(checked["lean_status"], "NOT_EXECUTED")
        self.assertFalse(checked["origin_authenticated"])
        self.assertFalse(checked["independent_acceptance"])

    def test_tampered_result_and_nonpromotion_flags(self):
        raw, wire, _ = candidate()
        for key, value in (("lean_status", "PASS"), ("origin_authenticated", True),
                           ("independent_acceptance", True),
                           ("request_bytes_sha256", "0" * 64),
                           ("provider_request_sha256", "0" * 64)):
            obj = json.loads(wire)
            obj[key] = value
            with self.assertRaises(AppError):
                verify_belief_composition(raw, canonical_bytes(obj))
        for key, value in (("gain", "0"), ("law", ["9/64", "55/64"]),
                           ("initial_observation_law", ["0", "1/2", "1/2"])):
            obj = json.loads(wire)
            obj["result"][key] = value
            with self.assertRaises(AppError):
                verify_belief_composition(raw, canonical_bytes(obj))

    def test_rehashed_wrong_actual_parent(self):
        raw, wire, _ = candidate()
        for key, value in (("optimal_expected_terminal_reward", "7/8"),
                           ("best_blind_action_sequence_reward", "55/64"),
                           ("terminal_joint_law", ["9/64", "55/64"])):
            obj = json.loads(wire)
            obj["provider_receipt"][key] = value
            obj["provider_receipt_sha256"] = sha256(
                canonical_bytes(obj["provider_receipt"])).hexdigest()
            with self.assertRaises(AppError):
                verify_belief_composition(raw, canonical_bytes(obj))

    def test_semantic_subject_changes_rejected(self):
        raw, wire, _ = candidate()
        for key, value in (("chronology", "ACT_BEFORE_INITIAL_OBSERVATION"),
                           ("scope", "RESIDENCE_HISTORY_EVENT")):
            obj = json.loads(raw)
            obj[key] = value
            with self.assertRaises(AppError):
                verify_belief_composition(canonical_bytes(obj), wire)
        for key, value in (("horizon", True), ("horizon", 1),
                           ("observations", ["red", "green", "unseen"]),
                           ("observations", ["red", {}, "unseen"]),
                           ("observations", ["red", "red", "unseen"])):
            obj = json.loads(raw)
            obj["provider_request"][key] = value
            with self.assertRaises(AppError):
                verify_belief_composition(canonical_bytes(obj), wire)

    def test_valid_provider_outside_fixed_indicator_scope_rejected(self):
        p = provider_request()
        p["terminal_rewards"][0]["value"] = "2"
        receipt = propose_belief_tree(p)
        with self.assertRaises(AppError):
            compose_belief_tree(wrap_request(p), canonical_bytes(receipt))

    def test_generated_source_binding_and_provider_preservation(self):
        raw, wire, checked = candidate()
        source, meta = emit_bound_belief(raw, wire)
        obj = json.loads(wire)
        original, _ = emit_source(json.loads(raw)["provider_request"], obj["provider_receipt"])
        anchor = "import PermanssonResearch.ApplicationBridge.BeliefTreeReceipt\n"
        expected = original.replace(anchor, anchor +
            "import PermanssonResearch.Composition.BoundBeliefComposition\n", 1)
        self.assertTrue(source.startswith(expected))
        self.assertEqual(meta["theorem_qualified_names"], GEN_DECLS)
        self.assertEqual(len(GEN_DECLS), 17)
        self.assertEqual(meta["source_sha256"], sha256(source.encode("utf-8")).hexdigest())
        self.assertEqual(meta["request_bytes_sha256"], sha256(raw).hexdigest())
        self.assertEqual(meta["receipt_bytes_sha256"], sha256(wire).hexdigest())
        self.assertEqual(meta["provider_receipt_sha256"], checked["provider_receipt_sha256"])
        self.assertEqual(meta["lean_status"], "NOT_EXECUTED")
        self.assertFalse(meta["origin_authenticated"])
        self.assertFalse(meta["independent_acceptance"])


if __name__ == "__main__":
    unittest.main()
