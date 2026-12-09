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
        from fractions import Fraction
        from itertools import product
        from history_lean_probe import _compile
        from test_history_signature import protocol, produce
        from permansson_app.history_contract import parse

        request = protocol()
        request["rows"]["treat"]["b"] = [["1", "b", "1"]]
        result = produce(request)
        s = parse(request)
        bits = ("false","true")
        definitions = []
        checks = []
        for j, state in product(s.labels, s.states):
            mark, target, weight = s.rows[j][state][0]
            self.assertEqual((len(s.rows[j][state]),weight), (1,Fraction(1)))
            jb, sb = bits[s.labels.index(j)], bits[s.states.index(state)]
            mb, tb = bits[s.marks.index(mark)], bits[s.states.index(target)]
            definitions.append(f"  | {jb}, {sb} => Row.pure ({mb}, {tb})")
            for idx, word in enumerate(result["words"]):
                expected = Fraction(result["laws"][j][s.pair.index(state)][idx])
                self.assertIn(expected, [0,1])
                word_bit = bits[s.marks.index(word[0])]
                checks.append(f"""example :
  (future p 1 (fun _ => {jb}) {sb}).expect
    (fun w => if w 0 = {word_bit} then 1 else 0) = {expected} := by
  simp [future, p, kernel]
""")
        source = """import PermanssonResearch.HistorySemantics.Signature
open PermanssonResearch.ActionTrace PermanssonResearch.HistorySemantics
noncomputable def kernel : Bool → Bool → Row (Bool × Bool)
""" + "\n".join(definitions) + """
noncomputable def p : Protocol Bool Bool Bool Unit := ⟨fun _ => (), false, kernel⟩
""" + "\n".join(checks)
        run = _compile(source)
        self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[-3000:])
