"""Finite law typing, independent arithmetic and non-promotion controls for I08."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.federation.finite_law_v2 import REQUEST, compute
from permansson_app.federation.typed_exchange_v2 import OBJECT


def counts(atoms=None):
    return {"format": OBJECT, "kind": "count_measure", "unit": "counts", "time": "fixed-stage",
            "labels": ["a", "b", "null"],
            "atoms": [["a", "1"], ["a", "2"], ["b", "3"], ["null", "0"]] if atoms is None else atoms}


def request(operation="describe", source=None, **extra):
    return {"format": REQUEST, "operation": operation,
            "source": counts() if source is None else source, **extra}


class FiniteLawV2Tests(unittest.TestCase):
    def test_channel_unit_change_cannot_reuse_source_convention(self):
        rows = {label: counts() for label in counts()["labels"]}
        rows["a"]["unit"] = "foreign_unit"
        with self.assertRaisesRegex(ValueError, "unit or time"):
            compute(request("channel", target=counts()["labels"], rows=rows))

    def test_exact_core_is_the_unchanged_original_provider(self):
        packaged = ROOT / "apps/permansson/application-successor/src/permansson_app/federation/_finite_law_core_v1.py"
        self.assertEqual(packaged.read_bytes(), (ROOT / "research/post_v201/compatibility/finite_law.py").read_bytes())

    def test_duplicate_raw_atoms_and_complete_zero_labels_preserved(self):
        result = compute(request())["result"]
        self.assertEqual(result["raw_mass"], ["3", "3", "0"])
        self.assertEqual(result["probability"], ["1/2", "1/2", "0"])
        self.assertEqual(result["total"], "6")

    def test_zero_measure_cannot_be_normalized(self):
        zero = counts([["a", "0"]])
        result = compute(request(source=zero))["result"]
        self.assertIsNone(result["probability"])
        self.assertEqual(result["normalization"], "UNDEFINED_ZERO_TOTAL")
        for operation, extra in (("normalize", {}), ("event", {"event": ["a"]}),
                                 ("condition", {"event": ["a"]})):
            with self.subTest(operation=operation), self.assertRaises(ValueError):
                compute(request(operation, zero, **extra))

    def test_scaled_and_split_counts_agree_as_laws_but_not_data(self):
        for other in (counts([["a", "3"], ["b", "3"]]), counts([["a", "6"], ["b", "6"]])):
            result = compute(request("same_law", other=other))["result"]
            self.assertTrue(result["same_probability_law"])
            self.assertFalse(result["same_input_data"])
        self.assertTrue(compute(request("same_law", other=counts()))["result"]["same_input_data"])

    def test_wrong_denominator_and_missing_label_cannot_replay(self):
        raw = request()
        receipt = compute(raw)
        raw["source"]["atoms"][0][1] = "2"
        with self.assertRaises(ValueError):
            compute(raw, receipt)
        raw = request()
        raw["source"]["labels"].remove("b")
        with self.assertRaises(Exception):
            compute(raw)

    def test_survival_mass_remains_subprobability(self):
        p = {"format": OBJECT, "kind": "probability", "labels": ["a", "b"],
             "values": ["1/4", "3/4"], "unit": "mass", "time": "t1"}
        result = compute(request("kill", p, event=["a"]))["result"]
        self.assertEqual(result["values"], ["1/4", "0"])
        self.assertEqual(result["total"], "1/4")
        self.assertFalse(result["normalized"])
        killed = {**p, "kind": "subprobability", "values": result["values"]}
        self.assertIsNone(compute(request(source=killed))["result"]["probability"])
        with self.assertRaises(ValueError):
            compute(request("event", killed, event=["a"]))
        normalized = compute(request("normalize", killed))["result"]
        self.assertEqual(normalized["probability"], ["1", "0"])
        self.assertEqual(normalized["original_total"], "1/4")

    def test_full_l1_is_not_event_total_variation(self):
        other = counts([["a", "3"], ["b", "1"]])
        query = request("tv", other=other)
        self.assertEqual(compute(query)["result"]["event_total_variation"], "1/4")
        with patch("permansson_app.federation._finite_law_core_v1.Probability.tv", return_value=Fraction(1, 2)):
            with self.assertRaisesRegex(ValueError, "independent"):
                compute(query)

    def test_common_channel_uses_actual_separate_positive_normalizers(self):
        def row(atoms):
            return {**counts(atoms), "labels": ["u", "v"]}
        query = request("channel", target=["u", "v"], rows={
            "a": row([["u", "1"], ["v", "1"]]),
            "b": row([["v", "10"]]), "null": row([["u", "1"]])})
        self.assertEqual(compute(query)["result"]["probability"], ["1/4", "3/4"])
        query["rows"]["null"]["atoms"] = []
        with self.assertRaises(ValueError):
            compute(query)

    def test_missing_channel_row_is_not_zero_error(self):
        query = request("channel", target=["a", "b", "null"], rows={"a": counts(), "b": counts()})
        with self.assertRaises(ValueError):
            compute(query)

    def test_null_condition_has_no_default_posterior(self):
        result = compute(request("condition", event=["null"]))["result"]
        self.assertIsNone(result["probability"])
        self.assertEqual(result["posterior_status"], "UNDEFINED_NULL_ATOM")
        result = compute(request("condition", event=["a", "null"]))["result"]
        self.assertEqual(result["probability"], ["1", "0", "0"])

    def test_pushforward_aggregates_all_fibers_and_preserves_zero_target(self):
        result = compute(request("pushforward", target=["both", "zero"],
                                 mapping={"a": "both", "b": "both", "null": "zero"}))["result"]
        self.assertEqual(result["probability"], ["1", "0"])
        with self.assertRaises(ValueError):
            compute(request("pushforward", target=["both"], mapping={"a": "both", "b": "both"}))

    def test_dependent_joint_law_not_replaced_by_marginals(self):
        p = {**counts([["00", "1"], ["11", "1"]]), "labels": ["00", "01", "10", "11"]}
        q = {**p, "atoms": [["01", "1"], ["10", "1"]]}
        for coordinate in (0, 1):
            mapping = {a: a[coordinate] for a in p["labels"]}
            left = compute(request("pushforward", p, target=["0", "1"], mapping=mapping))["result"]
            right = compute(request("pushforward", q, target=["0", "1"], mapping=mapping))["result"]
            self.assertEqual(left, right)
        self.assertEqual(compute(request("tv", p, other=q))["result"]["event_total_variation"], "1")
        with self.assertRaises(ValueError):
            compute({**request(source=p), "independent": True})

    def test_rational_inverse_has_only_probability_equivalence(self):
        result = compute(request("as_counts"))["result"]
        self.assertEqual(result["atoms"], [["a", "1"], ["b", "1"], ["null", "0"]])
        self.assertEqual(result["inverse_scope"], "PROBABILITY_EQUIVALENCE_ONLY")
        self.assertNotEqual(result["atoms"], counts()["atoms"])

    def test_signed_nonexact_and_undeclared_scope_rejected(self):
        for value in ("1.5", "sqrt(2)", "-1", True):
            obj = counts([["a", value]])
            with self.subTest(value=value), self.assertRaises(Exception):
                compute(request(source=obj))
        raw = request()
        prior = compute(raw)
        prior["authority"]["receiving_lean_executed"] = True
        with self.assertRaises(ValueError):
            compute(raw, prior)

    def test_complete_domain_order_units_and_time_are_bound(self):
        for key, value in (("labels", ["b", "a", "null"]), ("unit", "different"), ("time", "other-stage")):
            other = counts()
            other[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                compute(request("tv", other=other))


if __name__ == "__main__":
    unittest.main()
