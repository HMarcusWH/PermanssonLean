"""Installed schema and exact receiving checks for full-domain clock subjects."""
from copy import deepcopy
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from jsonschema import Draft202012Validator
from permansson_app.composition_v2.clock_margin import compute
from permansson_app.errors import AppError


class R7CompositionContractV2Tests(unittest.TestCase):
    def setUp(self):
        data = files("permansson_app").joinpath("data")
        self.cases = json.loads(data.joinpath("successor_candidate_examples.v2.json").read_bytes())["cases"]
        schema = json.loads(data.joinpath("schemas/ct_composition.v2.schema.json").read_bytes())
        Draft202012Validator.check_schema(schema)
        self.validator = Draft202012Validator(schema)

    def test_all_literal_point_mixture_and_property_subjects_validate(self):
        selected = [r["subject"] for r in self.cases.values() if r["profile"] == "r7_clock_margin"]
        self.assertEqual({r["property"]["kind"] for r in selected}, {"endpoint", "signed_endpoint", "killed"})
        for raw in selected:
            with self.subTest(kind=raw["property"]["kind"]):
                self.validator.validate(raw)
                self.assertEqual(compute(raw)["verification"]["native_lean"], "NOT_EXECUTED")

    def test_boolean_clock_missing_signed_bound_and_mixed_property_fields_fail(self):
        raw = next(r["subject"] for r in self.cases.values()
                   if r["profile"] == "r7_clock_margin" and r["subject"]["property"]["kind"] == "signed_endpoint")
        changes = []
        value = deepcopy(raw); value["order"] = True; changes.append(value)
        value = deepcopy(raw); value["property"].pop("score_bound"); changes.append(value)
        value = deepcopy(raw); value["property"]["region"] = [True, True, False]; changes.append(value)
        value = deepcopy(raw); value["comparison"].pop(); value["comparison"].pop(); changes.append(value)
        for value in changes:
            self.assertTrue(list(self.validator.iter_errors(value)))
            with self.assertRaises((ValueError, TypeError, AppError)):
                compute(value)


if __name__ == "__main__":
    unittest.main()
