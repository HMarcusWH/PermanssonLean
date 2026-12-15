"""Finite witness, clock-boundary and deliberate forgery tests."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import unittest

from permansson_app.errors import AppError
from permansson_app.research.survival import EXAMPLES, OPERATIONS, compute
from permansson_app.research.survival_check import verify


class SurvivalTests(unittest.TestCase):
    def checked(self, op, **changes):
        request = dict(EXAMPLES[op], **changes)
        result = compute(op, request)
        self.assertIs(verify(op, request, result), True)
        return result

    def reject(self, op, **changes):
        subject = dict(EXAMPLES[op], **changes)
        with self.assertRaises((ValueError, AppError)):
            compute(op, subject)
        self.assertIs(verify(op, subject, {}), False)

    def test_examples_and_mutations(self):
        self.assertEqual(set(EXAMPLES), set(OPERATIONS))
        for op, subject in EXAMPLES.items():
            with self.subTest(op=op):
                result = self.checked(op)
                self.reject(op, unknown=True)
                self.reject(op, initial=[True] * len(subject["kernel"]))
                self.reject(op, kernel=[["1/2"]])
                for key in result:
                    forged = dict(result, **{key: []})
                    self.assertFalse(verify(op, subject, forged), (op, key))
                self.assertFalse(verify(op, subject, dict(result, extra="1")))
        self.reject("class_entry", horizon=True)
        self.reject("class_entry", horizon=17)
        self.reject("class_entry", initial=["2/2", "0", "0"])
        self.reject("class_entry", initial=["0", "0", "0"])
        self.reject("class_entry", initial=["1/4294967296", "4294967295/4294967296", "0"])

    def test_strategic_switch_margin_boundaries(self):
        default = EXAMPLES["scoped_switch"]
        full = self.checked("scoped_switch")
        self.assertTrue(full["switch_certificate"])
        self.assertEqual(full["margin"], "1")
        self.assertEqual(full["routed_occupation"], ["1", "1"])
        half = deepcopy(default["intervened"])
        half[0] = ["0", "0", "1/2", "0", "1/2"]
        half[1] = ["0", "0", "0", "1/2", "1/2"]
        partial = self.checked("scoped_switch", intervened=half, eta="1/2")
        self.assertTrue(partial["switch_certificate"])
        self.assertEqual(partial["margin"], "1/2")
        self.assertEqual(partial["retained"], ["1/2", "1/2"])
        self.assertFalse(self.checked("scoped_switch", intervened=half, eta="1/3")["switch_certificate"])
        vacuous = self.checked("scoped_switch", intervened=default["kernel"], eta="1")
        self.assertTrue(vacuous["switch_certificate"])
        self.assertFalse(vacuous["uniform_relative_pr"])
        self.assertEqual(vacuous["guaranteed_margin"], "0")
        self.reject("scoped_switch", comparison=[0])
        self.reject("scoped_switch", comparison=[0, 4])
        self.reject("scoped_switch", target_basin=[1, 2])

    def test_switch_occupation_failure_despite_routing(self):
        default = EXAMPLES["scoped_switch"]
        wrong = self.checked("scoped_switch", target_true_mass="1/2")
        self.assertFalse(wrong["switch_certificate"])
        self.assertIsNone(wrong["routed_occupation"])
        leak = deepcopy(default["intervened"])
        leak[2] = ["1", "0", "0", "0", "0"]
        failed = self.checked("scoped_switch", intervened=leak)
        self.assertEqual(failed["routed"], ["1", "1"])
        self.assertEqual(failed["retained"], ["0", "1"])
        self.assertFalse(failed["switch_certificate"])
        result = self.checked("scoped_switch")
        result["target"]["stationary"][0][0] = "1/2"
        self.assertFalse(verify("scoped_switch", default, result))
        # Two closed target classes have true masses 0 and 1, despite a possible half-half mixture.
        leak[2] = ["0", "0", "1", "0", "0"]
        mixed = self.checked("scoped_switch", intervened=leak, target_true_mass="1/2")
        self.assertFalse(mixed["target"]["exact_gr"])
        self.assertEqual(mixed["target"]["true_mass"], ["0", "1"])

    def test_poisson_joint_bounds_and_unresolved_threshold(self):
        result = self.checked("poisson_pair")
        self.assertEqual(result["survival_test"], "above")
        self.assertEqual(self.checked("poisson_pair", order=0, threshold="1/2")["survival_test"], "open")
        self.assertEqual(self.checked("poisson_pair", threshold="1/2")["survival_test"], "at_or_below")
        zero = self.checked("poisson_pair", observe="0", time="0", order=0)
        self.assertEqual(zero["survival"], ["1", "1"])
        self.assertEqual(zero["joint"][0][0], ["1", "1"])
        equal = self.checked("poisson_pair", observe="1")
        self.assertEqual(equal["joint"][1][0], ["0", "0"])
        self.assertEqual(equal["joint"][0][1], ["0", "0"])
        self.assertGreater(Fraction(equal["joint"][0][0][0]), Fraction(equal["survival"][1]))
        self.reject("poisson_pair", observe="-1")
        self.reject("poisson_pair", time="2", order=0)
        self.reject("poisson_pair", order=11)
        self.reject("poisson_pair", order=True)

    def test_positive_block_and_closed_periodic_chain(self):
        result = self.checked("class_entry")
        self.assertEqual(result["entry"], ["1/2", "1", "1"])
        self.assertEqual((result["block"], result["tail_bound"], result["outside_mass"]), (2, "1/4", "1/16"))
        result = self.checked("class_entry", initial=["1", "0"], kernel=[["0", "1"], ["1", "0"]], horizon=0)
        self.assertEqual((result["classes"], result["epsilon"], result["outside_mass"]), ([[0, 1]], "1", "0"))
        self.assertFalse(verify("class_entry", EXAMPLES["class_entry"], dict(self.checked("class_entry"), block=True)))

    def test_geometric_routing_and_threshold(self):
        result = self.checked("quasi_stationary")
        self.assertTrue(result["qsd_quasi_regime"])
        self.assertEqual(result["geometric"]["mean_steps"], "3")
        self.assertEqual(result["geometric"]["destination"], ["0", "0", "1/2", "1/2"])
        self.assertEqual(result["finite_exit"], ["0", "0", "19/54", "19/54"])
        self.assertEqual(result["conditional"][3], EXAMPLES["quasi_stationary"]["initial"])
        self.assertFalse(self.checked("quasi_stationary", eta="2/3")["persistent"])
        self.assertIsNone(self.checked("quasi_stationary", theta="1/2")["geometric"])
        self.assertFalse(self.checked("quasi_stationary", initial=["1", "0", "0", "0"])["qsd"])
        self.assertFalse(verify("quasi_stationary", EXAMPLES["quasi_stationary"], dict(result, qsd=1)))
        self.reject("quasi_stationary", theta="3/2")
        self.reject("quasi_stationary", initial=["0", "0", "0", "1"])
        self.reject("quasi_stationary", region=[0, 0])
        self.reject("quasi_stationary", region=[False, 1])

    def test_closed_subclass_and_zero_survival(self):
        common = dict(kernel=[["1", "0", "0"], ["0", "0", "1"], ["0", "0", "1"]],
                      region=[0, 1], theta="1", eta="0", horizon=1)
        result = self.checked("quasi_stationary", initial=["1", "0", "0"], **common)
        self.assertTrue(result["qsd"])
        self.assertFalse(result["qsd_quasi_regime"])
        self.assertEqual(result["start_survival"], ["1", "0"])
        self.assertEqual(result["geometric"], dict(mean_steps="infinity", destination=None,
                                                  eventual_exit=["0", "0", "0"]))
        common.update(theta="0")
        result = self.checked("quasi_stationary", initial=["0", "1", "0"], **common)
        self.assertFalse(result["qsd"])
        self.assertIsNone(result["conditional"][-1])
        self.assertIsNone(result["geometric"])
        self.assertEqual(self.checked("quasi_stationary", horizon=0)["step_exit"], [])

    def test_exit_retention_and_nonunique_harmonic_boundary(self):
        result = self.checked("exit_restart")
        self.assertEqual((result["never_exit"], result["target_mass"], result["retained_forever"]),
                         ("1/3", "2/3", "1/3"))
        self.assertEqual(result["conditional_restart"], ["1/2", "0", "1/2", "0"])
        # A closed state admits many formal harmonic solutions. Its exit probability is zero.
        forged = deepcopy(result)
        forged["exit_rows"][1][2] = "1"
        self.assertFalse(verify("exit_restart", EXAMPLES["exit_restart"], forged))
        result = self.checked("exit_restart", initial=["0", "1", "0", "0"], lag=0)
        self.assertIsNone(result["conditional_restart"])
        self.assertIsNone(result["destination"])
        result = self.checked("exit_restart", region=[0], lag=0)
        self.assertEqual(result["mean_steps"], "4/3")
        self.assertEqual(result["target_mass"], "2/3")
        self.reject("exit_restart", target=[1, 2])

    def test_time_zero_exact_arrival_and_return(self):
        zero = self.checked("holding_clock", observe="0", time="0")["first"]
        self.assertEqual(zero["duration"], ["0", "0"])
        boundary = self.checked("holding_clock", observe="1", time="1")
        self.assertEqual(boundary["first"]["joint"], [["0", "0"], ["0", "1"]])
        self.assertEqual(boundary["first"]["duration"], ["1", "0"])
        self.assertEqual(boundary["second"]["survival"], "1")
        returned = self.checked("holding_clock", observe="1", time="3")["first"]
        self.assertEqual(returned["survival"], "0")
        self.assertEqual(returned["joint"], [["0", "0"], ["1", "0"]])
        self.assertEqual(returned["first_exit"], [{"time": "1", "mass": ["0", "1"]}])
        random = self.checked("holding_clock", kernel=[["1/2", "1/2"], ["1/3", "2/3"]],
                              time="7/2", other_dwell=["2", "1"])
        self.assertEqual(random["first"]["survival"], "1/8")
        self.assertFalse(random["first_no_slower"])
        self.assertEqual(sum(map(Fraction, random["first"]["duration"])), Fraction(7, 2))
        self.reject("holding_clock", dwell=["0", "1"])
        self.reject("holding_clock", other_dwell=["-1", "1"])
        self.reject("holding_clock", time="7")
        self.reject("holding_clock", observe="2")

    def test_discount_and_lifetime(self):
        result = self.checked("discounted_clock")
        self.assertEqual((result["mean_time"], result["normalized_score"]), ("1/2", "1/5"))
        self.assertEqual((result["endpoint"][0], result["survival"]), ("3/5", "1/3"))
        self.assertEqual(result["first_exit"], ["0", "2/3"])
        closed = self.checked("discounted_clock", region=[0, 1], discount="3", reward=["-2", "-2"])
        self.assertEqual((closed["mean_time"], closed["normalized_score"]), ("infinity", "-2"))
        self.assertEqual(closed["score_integral"], "-2/3")
        self.reject("discounted_clock", discount="0")
        self.reject("discounted_clock", rate="-1")

    def test_renewal(self):
        result = self.checked("regenerative_chain")
        self.assertEqual(result["stationary"], ["3/5", "2/5"])
        self.assertEqual(result["renewal_abs_budget"], "21/5")
        self.assertEqual(result["poisson"], ["3/5", "12/5"])
        reset = dict(r="0", kernel=[["1", "0"], ["1", "0"]])
        self.assertEqual(self.checked("regenerative_chain", **reset)["tv_bound"], "0")
        self.assertEqual(self.checked("regenerative_chain", **reset, horizon=0)["tv"], "1")
        self.reject("regenerative_chain", r="1")
        self.reject("regenerative_chain", seed=["0", "1"])

    def test_marked_self_loops_impossible_records_and_erasure(self):
        self.assertEqual(self.checked("marked_clock")["horizon_word_mass"], "8/243")
        self.assertEqual(self.checked("marked_clock", word=[])["horizon_word_mass"], "1/3")
        result = self.checked("marked_clock", marks=[[["0"]], [["1"]]])
        self.assertIsNone(result["conditional"])
        args = dict(kernel=[["1/2", "1/2"], ["1", "0"]], initial=["1", "0"],
                    marks=[[["1/2", "0"], ["1", "0"]], [["0", "1/2"], ["0", "0"]]])
        rows = [self.checked("marked_clock", word=list(w), **args) for w in product(range(2), repeat=3)]
        self.assertEqual([str(sum(Fraction(row["joint"][j]) for row in rows)) for j in range(2)],
                         rows[0]["erased"])
        self.reject("marked_clock", marks=[[["1"]], [["1"]]])
        self.reject("marked_clock", word=[True])


if __name__ == "__main__":
    unittest.main()
