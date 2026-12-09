"""Finite history evidence and literal receiving-source discriminator controls.

These are Python/source tests. Native Lean compilation belongs to the actual
receiving executor and is never inferred from successful source generation.
"""
import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
sys.path.insert(0, str(APP))

from permansson_app.history_contract import PROFILE
from permansson_app.proof.history_quotient_v2 import emit_source
from permansson_app.receipts.history_evidence_v2 import compute, verify


def rational_fixture():
    states = ["a", "b", "c", "d"]
    return {
        "profile": PROFILE, "states": states,
        "labels": ["baseline", "treat", "hold"], "marks": ["zero", "one", "two"],
        "baseline": "baseline", "readouts": {"a": "r", "b": "r", "c": "s", "d": "r"},
        "initial": {s: "1/4" for s in states}, "stage": 2, "horizon": 2,
        "pair": ["a", "b"], "comparison": states,
        "rows": {
            "baseline": {
                "a": [["zero", "c", "1/2"], ["one", "a", "1/2"]],
                "b": [["zero", "c", "1/2"], ["one", "b", "1/2"]],
                "c": [["two", "c", "1"]],
                "d": [["zero", "a", "1/2"], ["one", "d", "1/2"]],
            },
            "treat": {
                "a": [["zero", "b", "3/4"], ["two", "c", "1/4"]],
                "b": [["zero", "a", "3/4"], ["two", "c", "1/4"]],
                "c": [["two", "c", "1"]],
                "d": [["zero", "b", "3/4"], ["two", "c", "1/4"]],
            },
            "hold": {s: [["one", s, "1"]] for s in states},
        },
    }


def one_tick_fixture():
    states = ["a", "b", "c", "d"]
    return {
        "profile": PROFILE, "states": states, "labels": ["baseline"], "marks": ["zero", "one"],
        "baseline": "baseline", "readouts": {s: "r" for s in states},
        "initial": {s: "1/4" for s in states}, "stage": 0, "horizon": 1,
        "pair": ["a", "b"], "comparison": states,
        "rows": {"baseline": {
            "a": [["zero", "c", "1"]], "b": [["zero", "d", "1"]],
            "c": [["zero", "c", "1"]], "d": [["one", "d", "1"]],
        }},
    }


class HistoryReflectionV2(unittest.TestCase):
    def test_full_rational_marked_protocol_and_property_source(self):
        request = rational_fixture()
        evidence = compute(request)
        self.assertTrue(verify(request, evidence))
        self.assertEqual(evidence["result"]["classes"], [["a", "b"], ["c"], ["d"]])
        self.assertEqual(evidence["result"]["pair_support"], ["3/16", "1/16"])
        self.assertEqual(evidence["result"]["max_tv"], "0")
        source = emit_source(request, evidence)
        for token in (
            "Fin 3 → Fin 4 → Fin 3 × Fin 4 → ℚ", "((3 : ℚ) / (4 : ℚ))",
            "RefinementChecks mass code0 code1", "exact_stable_partition",
            "actual_restart_support", "actual_complete_law", "quotient_rows_actual",
            "comparison_image", "exact_signature", "actual_label_halfL1",
            "score : (Fin n → Fin 3) → ℕ → ℝ", "labels : Fin n → Fin 3",
        ):
            self.assertIn(token, source)
        self.assertNotIn("sorry", source)
        self.assertNotIn("native_decide", source)
        self.assertEqual(evidence["verification"]["lean_status"], "NOT_EXECUTED")

    def test_one_tick_signature_equality_does_not_imply_stability(self):
        request = one_tick_fixture()
        evidence = compute(request)
        self.assertTrue(evidence["result"]["equal_signature"])
        self.assertEqual(len(evidence["refinement_trace"]), 3)
        classes = evidence["result"]["classes"]
        self.assertNotEqual(next(b for b in classes if "a" in b),
                            next(b for b in classes if "b" in b))
        source = emit_source(request, evidence)
        self.assertIn("RefinementChecks mass code1 code2", source)
        self.assertIn("same : code2 x = code2 y", source)
        self.assertIn("signature model 1", source)

    def test_skipped_refinement_round_is_rejected(self):
        request = one_tick_fixture()
        evidence = compute(request)
        evidence["refinement_trace"].pop(1)
        self.assertFalse(verify(request, evidence))
        with self.assertRaises(ValueError):
            emit_source(request, evidence)

    def test_baseline_match_does_not_erase_intervention(self):
        request = json.loads((APP / "permansson_app/data/generalized_history.v1.json").read_bytes())["subject"]
        evidence = compute(request)
        self.assertEqual(evidence["result"]["max_tv"], "1")
        self.assertFalse(evidence["result"]["equal_signature"])
        changed = copy.deepcopy(request)
        changed["rows"]["treat"]["b"] = [["0", "b", "1"]]
        self.assertFalse(verify(changed, evidence))
        with self.assertRaises(ValueError):
            emit_source(changed, evidence)

    def test_same_laws_with_different_readout_remain_distinct(self):
        request = rational_fixture()
        request["readouts"]["b"] = "other"
        evidence = compute(request)
        self.assertEqual(evidence["result"]["max_tv"], "0")
        self.assertFalse(evidence["result"]["equal_signature"])
        self.assertNotEqual(evidence["result"]["classes"], [["a", "b"], ["c"], ["d"]])

    def test_receiving_declarations_bind_both_signature_truth_values(self):
        # The real receiver found a Bool-equality/Prop normalization mismatch.
        # Source controls preserve both sides of that public Boolean contract;
        # successful Lean elaboration is still checked by the separate replay.
        from permansson_app.federation.provider_registry_v2 import _declarations
        for equal in (True, False):
            request = rational_fixture()
            if not equal:
                request["readouts"]["b"] = "other"
            evidence = compute(request)
            source = emit_source(request, evidence)
            with self.subTest(equal=equal):
                self.assertIs(evidence["result"]["equal_signature"], equal)
                self.assertEqual(source.count(f"      {str(equal).lower()} = true :="), 2)
                declarations = _declarations(source)
                self.assertEqual(len(declarations), 8)
                self.assertTrue(any(name.endswith(".quotient_property") for name in declarations))
                self.assertTrue(any(name.endswith(".exact_signature") for name in declarations))
                self.assertNotIn("sorry", source)
                self.assertNotIn("native_decide", source)

    def test_off_support_restart_is_rejected(self):
        request = rational_fixture()
        request["initial"] = {s: str(int(s == "a")) for s in request["states"]}
        request["stage"] = 0
        with self.assertRaises(ValueError):
            compute(request)

    def test_monitor_must_factor_through_declared_readout(self):
        request = rational_fixture()
        evidence = compute(request)
        evidence["verification"]["property_scope"] = "ALL_STATE_MONITORS"
        self.assertFalse(verify(request, evidence))
        request["terminal_monitor"] = {s: str(int(s == "a")) for s in request["states"]}
        with self.assertRaises(ValueError):
            compute(request)

    def test_forward_or_persistent_richness_is_not_inferred(self):
        request = rational_fixture()
        original = compute(request)
        for claim in ("FORWARD_RICH", "PERSISTENT_RICH", "UNIVERSAL_UNIQUENESS"):
            evidence = copy.deepcopy(original)
            evidence["verification"]["richness"] = claim
            self.assertFalse(verify(request, evidence))

    def test_support_rows_readout_classes_and_comparison_bind(self):
        request = rational_fixture()
        original = compute(request)
        for field in ("support", "row", "readout", "class", "comparison", "law"):
            evidence = copy.deepcopy(original)
            if field == "support":
                evidence["result"]["pair_support"][0] = "1"
            elif field == "row":
                evidence["result"]["quotient_rows"]["baseline"][0][0] = "1"
            elif field == "readout":
                evidence["result"]["readouts"][0] = "wrong"
            elif field == "class":
                evidence["result"]["classes"] = [["a", "b", "c", "d"]]
            elif field == "comparison":
                evidence["result"]["comparison_image"] = [0]
            else:
                evidence["result"]["laws"]["treat"][0][0] = "1"
            with self.subTest(field=field):
                self.assertFalse(verify(request, evidence))
                with self.assertRaises(ValueError):
                    emit_source(request, evidence)

    def test_declared_finite_domain_bounds_remain_available(self):
        states, labels, marks = ([f"s{i}" for i in range(12)],
                                 [f"j{i}" for i in range(6)], [f"m{i}" for i in range(8)])
        request = {
            "profile": PROFILE, "states": states, "labels": labels, "marks": marks,
            "baseline": labels[0], "readouts": {s: "r" for s in states},
            "initial": {s: "1/12" for s in states}, "stage": 32, "horizon": 1,
            "pair": states[:2], "comparison": states,
            "rows": {j: {s: [[marks[(i+k) % 8], s, "1"]] for i, s in enumerate(states)}
                     for k, j in enumerate(labels)},
        }
        evidence = compute(request)
        source = emit_source(request, evidence)
        self.assertIn("Fin 6 → Fin 12 → Fin 8 × Fin 12 → ℚ", source)
        self.assertIn("pastMass mass baseline initial 32", source)
        self.assertEqual(evidence["result"]["pair_support"], ["1/12", "1/12"])

    def test_horizon_zero_and_sixteen_are_not_one_tick_substitutes(self):
        request = one_tick_fixture()
        request["marks"] = ["zero"]
        request["rows"]["baseline"]["d"] = [["zero", "d", "1"]]
        for horizon in (0, 16):
            with self.subTest(horizon=horizon):
                request["horizon"] = horizon
                evidence = compute(request)
                source = emit_source(request, evidence)
                self.assertIn(f"wordMass mass j {horizon}", source)
                self.assertIn(f"signature model {horizon}", source)
                self.assertEqual(len(evidence["result"]["words"]), 1)

    def test_exact_prior_receipt_replay_and_authority_rejection(self):
        request = rational_fixture()
        evidence = compute(request)
        self.assertEqual(compute(request, evidence), evidence)
        evidence["verification"]["lean_status"] = "COMPILED"
        with self.assertRaises(ValueError):
            compute(request, evidence)


if __name__ == "__main__":
    unittest.main()
