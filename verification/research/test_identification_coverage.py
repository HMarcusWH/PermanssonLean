"""Finite conditional coverage and identification tests on neutral synthetic machines."""
import copy
import itertools
from fractions import Fraction
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.identification.checker import check, design_digest
from permansson_app.identification.replay import verify
from permansson_app.identification.coverage import accepts_counts, count_mass


def fixture():
    actions, states, categories = ["rest", "switch"], ["left", "right"], ["a", "b"]
    left, right = dict(zip(states, [1, 0])), dict(zip(states, [0, 1]))
    bland = dict(zip(categories, ["1/2", "1/2"]))
    def machine(reverse):
        return {"states": states, "prior": {"initial": left, "later": right},
                "transition": {"rest": {"left": left, "right": right},
                               "switch": {"left": right, "right": left}},
                "sensor": {a: {z: bland.copy() for z in states} for a in actions},
                "reward": {"left": int(reverse), "right": int(not reverse)}}
    design = {"starts": ["initial", "later"], "actions": actions, "categories": categories,
              "reference": "rest", "intervention": "switch", "alpha": "1/10",
              "rows": {"registered": {"start": "initial", "action": "rest", "n": 20}},
              "models": {"first": machine(False), "second": machine(True)}}
    exact = {"kind": "exact_law", "rows": {"registered": bland}}
    counts = {"kind": "categorical_counts", "rows": {"registered": {"a": 10, "b": 10}},
              "collection_started_at": "2026-01-02T00:00:00+00:00",
              "sampling_design": "fixed_size_independent_iid_categorical_rows"}
    freeze = {"design_sha256": design_digest(design), "frozen_at": "2026-01-01T00:00:00+00:00"}
    return design, exact, counts, freeze


class IdentifiedSetTests(unittest.TestCase):
    def test_equal_observation_different_effect_and_full_start_domain(self):
        design, data, _, _ = fixture()
        result = check(design, data)
        self.assertEqual(result["comparison_count"], 4)
        bounds = result["bounds"]
        self.assertEqual((bounds["signed_lower"], bounds["signed_upper"], bounds["min_absolute"]),
                         ("-1", "1", "1"))
        self.assertEqual(bounds["signs"], [-1, 1])
        self.assertFalse(any(bounds["identified_by_start"].values()))
        self.assertIsNone(bounds["zero_witness"])

    def test_small_positive_and_zero(self):
        design, data, _, _ = fixture()
        m = design["models"].pop("second")
        design["models"]["first"]["reward"]["right"] = "1/100000000000000000000"
        self.assertEqual(check(design, data)["bounds"]["min_absolute"], "1/100000000000000000000")
        m["reward"] = dict.fromkeys(m["states"], 0)
        design["models"]["zero"] = m
        self.assertEqual(check(design, data)["bounds"]["zero_witness"][0], "zero")

    def test_empty_incompatible_intersection(self):
        design, data, _, _ = fixture()
        data["rows"]["registered"] = {"a": 1, "b": 0}
        self.assertIsNone(check(design, data)["bounds"])

    def test_model_start_and_label_totality(self):
        design, data, _, _ = fixture()
        for mutate in [lambda d: d["models"]["first"]["prior"].pop("later"),
                       lambda d: d.update(intervention="unregistered"),
                       lambda d: d["models"]["first"]["transition"].pop("switch")]:
            altered = copy.deepcopy(design)
            mutate(altered)
            with self.assertRaises(ValueError):
                check(altered, data)

    def test_prospective_and_retrospective(self):
        design, _, counts, freeze = fixture()
        self.assertEqual(check(design, counts, freeze)["familywise_alpha"], "1/10")
        freeze["frozen_at"] = counts["collection_started_at"]
        self.assertIsNone(check(design, counts, freeze)["familywise_alpha"])
        design["alpha"] = "1/4"
        with self.assertRaises(ValueError):
            check(design, counts, freeze)

    def test_false_iid_missing_category_posterior_or_sample_size(self):
        design, _, counts, freeze = fixture()
        for mutate in [lambda x: x.update(sampling_design="dependent_history"),
                       lambda x: x.update(kind="posterior"),
                       lambda x: x["rows"].pop("registered"),
                       lambda x: x["rows"]["registered"].pop("b"),
                       lambda x: x["rows"]["registered"].update(a=1)]:
            altered = copy.deepcopy(counts)
            mutate(altered)
            with self.assertRaises(ValueError):
                check(design, altered, freeze)

    def test_raw_count_scale_and_multiplicity(self):
        # The same empirical proportions carry different sampling evidence.
        row = {"a": "1/2", "b": "1/2"}
        self.assertFalse(accepts_counts({"x": row}, {"x": {"a": 1, "b": 0}}, "1/10"))
        self.assertTrue(accepts_counts({"x": row}, {"x": {"a": 20, "b": 0}}, "1/10"))
        row = {"a": "1/16", "b": "15/16"}
        one = accepts_counts({"x": row}, {"x": {"a": 1, "b": 0}}, "1/4")
        self.assertEqual(len(one), 2)
        two = accepts_counts({"x": row, "y": row},
                             {"x": {"a": 1, "b": 0}, "y": {"a": 0, "b": 1}}, "1/4")
        self.assertFalse(two)

    def test_independent_receipt_replay_and_mutations(self):
        design, exact, counts, freeze = fixture()
        for data in (exact, counts):
            subject = {"design": design, "data": data, "freeze": freeze}
            report = check(**subject)
            self.assertTrue(verify(subject, report))
            for key, wrong in [("comparison_count", 3), ("familywise_alpha", "1/2"),
                               ("excluded", {"first": []}), ("accepted_models", ["first"])]:
                self.assertFalse(verify(subject, {**report, key: wrong}))
            changed = copy.deepcopy(report)
            changed["bounds"]["upper_witness"] = ["first", "later"]
            self.assertFalse(verify(subject, changed))
        counts["rows"]["registered"] = {"b": 0, "a": 20}
        subject = {"design": design, "data": counts, "freeze": freeze}
        self.assertTrue(verify(subject, check(**subject)))

    def test_coverage_without_identification(self):
        design, _, counts, freeze = fixture()
        result = check(design, counts, freeze)
        self.assertEqual(result["familywise_alpha"], "1/10")
        self.assertEqual(set(result["accepted_models"]), {"first","second"})
        self.assertEqual(result["bounds"]["signs"], [-1,1])
        self.assertFalse(any(result["bounds"]["identified_by_start"].values()))

    def test_exact_familywise_exclusion_probability(self):
        # Enumerate the complete joint two-row sample distribution, including boundary p.
        alpha = Fraction(1, 5)
        for p, q in itertools.product([Fraction(0), Fraction(1, 9), Fraction(1, 2), Fraction(1)], repeat=2):
            rows = {"x": {"a": p, "b": 1-p}, "y": {"a": q, "b": 1-q}}
            total = excluded = Fraction(0)
            for i, j in itertools.product(range(6), range(5)):
                mass = count_mass(5, i, p) * count_mass(4, j, q)
                total += mass
                observed = {"x": {"a": i, "b": 5-i}, "y": {"a": j, "b": 4-j}}
                if accepts_counts(rows, observed, alpha):
                    excluded += mass
            self.assertEqual(total, 1)
            self.assertLessEqual(excluded, alpha)
