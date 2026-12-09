"""Compile a consumer-owned conditional enclosure and its actual two-law receiver."""
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"apps/permansson/application-successor/src"))
from application_bridge_replay import audited_axioms, compile_source
from permansson_app.generalized_candidate import compute
from permansson_app.proof.generalized import instance


class BudgetPort(unittest.TestCase):
    def test_literal_two_leg_window_receiver(self):
        raw = json.loads(files("permansson_app").joinpath("data/generalized_ct_endpoint.v1.json").read_text())
        s = raw["subject"]
        raw["subject"] = {key:s[key] for key in ("profile","clock_rate","time","threshold")}
        raw["subject"].update(quantity="margin",order=2,reference_margin="1",
                              baseline={"initial_tv":"1/4","tick_tv":"1/3"},
                              intervention={"initial_tv":"1/8","tick_tv":"1/2"})
        receipt = compute(raw)
        code = instance(raw, receipt)
        status, log = compile_source(code, "Budget.lean")
        self.assertEqual(status,0,log[-4500:])
        name = "ClockBudget_"+receipt["result"]["subject_sha256"]
        audited_axioms(log, [name+"."+n for n in ("leg_0","leg_1","conditional_margin","compared_margin")])
        raw["subject"]["baseline"]["tick_tv"] = "0"
        with self.assertRaises(ValueError):
            instance(raw, receipt)
