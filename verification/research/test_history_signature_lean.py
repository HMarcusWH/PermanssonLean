import unittest

from history_lean_probe import verify, reject


class SignatureProofs(unittest.TestCase):
    def test_supported_marked_law_and_budget(self):
        ns = "PermanssonResearch.HistorySemantics."
        verify(self, [ns+"ReachableHistory", ns+"InterventionDiscrepancy", ns+"Countermodels"],
               [ns+n for n in ("supported_signature_iff","signature_minimal","discrepancy_triangle",
                               "discrepancy_le_iff_halfL1","future_eventTV_halfL1","Countermodels.separated_treatment")])

    def test_false_intervention_invariance_rejected(self):
        reject(self, """import PermanssonResearch.HistorySemantics.Countermodels
open PermanssonResearch.HistorySemantics
open PermanssonResearch.HistorySemantics.Countermodels
example : signature experiment 1 false = signature experiment 1 true := by
  exact separated_treatment
""")

    def test_literal_binary_receipt_replayed_from_input_rows(self):
        from importlib.resources import files
        import json
        from history_lean_probe import _compile
        from permansson_app.generalized_candidate import compute
        from permansson_app.proof.generalized import instance

        raw = files("permansson_app").joinpath("data/generalized_history.v1.json").read_text()
        request = json.loads(raw)
        receipt = compute(request)
        source = instance(request, receipt)
        result = _compile(source)
        log = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, log[-3000:])
        self.assertEqual(log.count("depends on axioms") + log.count("does not depend on any axioms"), 8)
        self.assertNotIn("sorryAx", log)
