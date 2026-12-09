"""Compile the receiving R6 port and a subject-specific false primitive bound."""
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"apps/permansson/application-successor/src"))
from permansson_app.generalized_candidate import compute
from permansson_app.proof.equilibrium_transport import emit_source, MODULE
from application_bridge_replay import assert_semantic_rejection, audited_axioms, compile_source


class EquilibriumPortReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = json.loads((ROOT/"apps/permansson/application-successor/src/permansson_app/data/generalized_r6.v1.json").read_text())
        cls.code = emit_source(raw,compute(raw))
        cls.filename = "ReifiedR6.lean"

    def test_receiving_port_with_both_budgets(self):
        rc,log = compile_source(self.code,self.filename)
        self.assertEqual(rc,0,log[-6000:])
        audited_axioms(log,[MODULE+".original_margin_transport",MODULE+".lower_arithmetic"])

    def test_understated_treatment_tv_rejected(self):
        needle = "  treatedErrors := ⟨((1 : ℚ) / (10 : ℚ))"
        self.assertIn(needle,self.code)
        mutated = self.code.replace(needle,"  treatedErrors := ⟨((1 : ℚ) / (11 : ℚ))")
        assert_semantic_rejection(self,self.code,mutated,"premises_checked",self.filename)
