"""Finite witness, perturbation and projection regressions for installed packages."""
from copy import deepcopy
import unittest

from permansson_app.errors import AppError
from permansson_app.research.transport import EXAMPLES, OPERATIONS, compute
from permansson_app.research.transport_check import verify


class TransportTests(unittest.TestCase):
    def checked(self, op, subject):
        result = compute(op, subject)
        self.assertTrue(verify(op, subject, result))
        return result

    def reject(self, op, subject):
        with self.assertRaises((ValueError, AppError)):
            compute(op, subject)
        self.assertFalse(verify(op, subject, compute(op, EXAMPLES[op])))

    def test_strict_dispatch_and_receipt_fields(self):
        self.assertEqual(set(EXAMPLES), set(OPERATIONS))
        for op, s in EXAMPLES.items():
            with self.subTest(op=op):
                receipt = self.checked(op, s)
                self.assertFalse(verify(op, s, dict(receipt, extra=0)))
                self.reject(op, dict(s, extra=None))
                self.reject(op, {})
                for field in receipt:
                    self.assertFalse(verify(op, s, dict(receipt, **{field: None})))
        with self.assertRaises(ValueError):
            compute("bogus", {})
        self.assertFalse(verify("bogus", {}, {}))

    def test_sequential_witness_and_unreachable_row(self):
        op = "sequential_metric"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, s)
        self.assertEqual(r["errors"], ["1/4", "0", "0"])
        self.assertEqual(r["sensitivity"], ["2", "1", "1/2"])
        self.assertEqual(r["costs"], ["1/4", "1/2", "0"])
        self.assertEqual((r["weighted_cost"], r["weighted_bound"]), ("1/2", "3/2"))
        s["plans"] = deepcopy(r["plans"])
        self.assertEqual(self.checked(op, s), r)
        r["coupling"][0][0] = "0"
        self.assertFalse(verify(op, s, r))
        s["plans"]["world"][3] = [["1", "0"], ["0", "0"]]
        self.reject(op, s)

    def test_right_marginals_wrong_cost(self):
        op = "sequential_metric"
        s = deepcopy(EXAMPLES[op])
        s["left"]["action"] = ["1/2", "1/2"]
        s["right"] = deepcopy(s["left"])
        s["plans"] = self.checked(op, s)["plans"]
        s["plans"]["action"][0] = [["0", "1/2"], ["1/2", "0"]]
        self.reject(op, s)
        s["plans"] = None
        self.reject(op, dict(s, weights=["1", "0"]))

    def test_three_point_metric(self):
        op = "sequential_metric"
        model = dict(action=["1", "0", "0"], world=[["1"]]*3, update=[["1"]]*3)
        s = dict(action_distance=EXAMPLES["lipschitz_extension"]["distance"], plans=None,
                 world_distance=[["0"]], update_distance=[["0"]], weights=["1/2", "1"],
                 left=model, right=dict(model, action=["0", "1/2", "1/2"]))
        r = self.checked(op, s)
        self.assertEqual(r["errors"], ["2", "0", "0"])
        self.assertEqual(r["weighted_cost"], "0")
        r["plans"]["action"][0][0][0] = "0/2"
        self.assertFalse(verify(op, s, r))

    def test_history_visit_uses_each_evolving_fine_law(self):
        op = "history_transport"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, s)
        self.assertEqual(r["baseline"]["steps"][1]["bad_mass"], "1/100")
        self.assertEqual(r["treated"]["steps"][1]["bad_mass"], "1/2")
        self.assertEqual((r["fine_effect"], r["coarse_effect"]), ("49/100", "21/40"))
        self.assertEqual(r["lower"], "761/2000")
        self.assertTrue(r["above_threshold"])
        self.assertFalse(self.checked(op, dict(s, threshold=r["lower"]))["above_threshold"])
        r["baseline"]["steps"][1]["shared"][0] = "1"
        self.assertFalse(verify(op, s, r))
        s["treated"]["good"][0][0] = 1
        self.reject(op, s)

    def test_history_initial_discrepancy_no_steps(self):
        op = "history_transport"
        leg = dict(fine=[], coarse=[], good=[])
        s = dict(maps=[[0, 0]], coarse_sizes=[2], fine_initial=["1/2", "1/2"],
                 coarse_initial=["0", "1"], baseline=leg, treated=leg,
                 score=["0", "1"], threshold="0")
        r = self.checked(op, s)
        self.assertEqual(r["baseline"]["initial_tv"], "1")
        self.assertEqual(r["baseline"]["budget"], "1")
        self.assertFalse(r["above_threshold"])
        self.reject(op, dict(s, threshold="2"))
        self.reject(op, dict(s, coarse_sizes=[True]))

    def test_full_prefix_and_discounted_equation(self):
        op = "projected_prefix"
        s = EXAMPLES[op]
        r = self.checked(op, s)
        self.assertEqual(r["baseline"]["prefix_tv"], ["0", "19/100", "0"])
        self.assertEqual(r["margin"]["lower"], "31/50")
        self.assertEqual(r["discounted_margin"]["lower"], "7/22")
        self.assertTrue(r["transfer"])
        self.assertFalse(verify(op, s, dict(r, transfer=1)))
        r["baseline"]["discounted_fine"][1] = "1"
        self.assertFalse(verify(op, s, r))
        r = self.checked(op, dict(s, horizon=0, discount="0"))
        self.assertFalse(r["transfer"])
        self.assertFalse(r["discounted_margin"]["positive"])
        for bad in (dict(starts=[0, 1]), dict(starts=[0, 2, 2]), dict(horizon=True),
                    dict(horizon=6), dict(discount="1"), dict(map=[0, 1, 0, 1])):
            self.reject(op, dict(s, **bad))

    def test_persistence_all_fibers_and_strict_residual(self):
        op = "projected_prefix"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, dict(s, starts=[0, 2], persistence_error="0"))
        self.assertTrue(r["margin"]["positive"])
        self.assertFalse(r["fine_persistent"])
        self.assertFalse(r["transfer"])
        s["baseline"]["fine"][1] = ["0", "1/2", "0", "1/2"]
        r = self.checked(op, dict(s, horizon=1, persistence_error="1/2"))
        self.assertTrue(r["fine_persistent"])
        self.assertEqual(r["margin"]["lower"], "0")
        self.assertFalse(r["transfer"])

    def test_extension_clipping_aliases_and_metric(self):
        op = "lipschitz_extension"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, s)
        self.assertEqual(r["extension"], ["-1/4", "1/2", "3/4"])
        self.assertEqual((r["mean_error"], r["mean_bound"]), ("1/8", "1"))
        r["extension"][2] = "1/2"
        self.assertFalse(verify(op, s, r))
        self.reject(op, dict(s, centers=[0, 0]))
        self.reject(op, dict(s, values=["2/4", "1/2"]))
        self.reject(op, dict(s, assignment=[False, 1, 1]))
        aliases = dict(s, centers=[0, 0], values=["0", "0"])
        self.assertEqual(self.checked(op, aliases)["extension"], ["0"]*3)
        s["distance"][2][0] = s["distance"][0][2] = "4"
        self.reject(op, s)

    def test_partition_empty_cell_lift(self):
        op = "partition_transport"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, s)
        self.assertEqual(r["cells"], [["3/4", "1/4", "0"], ["1/4", "3/4", "0"]])
        self.assertEqual(r["errors"], ["1/2", "0"])
        self.assertEqual((r["cost"], r["plan_bound"], r["anchor_bound"]), ("4/3", "2", "2"))
        self.assertEqual(self.checked(op, dict(s, plan=r["plan"])), r)
        r["lift"][0][0] = "0"
        self.assertFalse(verify(op, s, r))
        r["plan"][2][2] = "1/4"
        self.reject(op, dict(s, plan=r["plan"]))
        self.reject(op, dict(s, anchor=True))

    def test_partition_supplied_plan_can_exceed_anchor_estimate(self):
        op = "partition_transport"
        s = dict(distance=[["0", "1"], ["1", "0"]], centers=[0, 1], assignment=[0, 1],
                 anchor=0, left=["1/2", "1/2"], right=["1/2", "1/2"],
                 plan=[["0", "1/2"], ["1/2", "0"]])
        r = self.checked(op, s)
        self.assertEqual((r["cost"], r["plan_bound"], r["anchor_bound"]), ("1", "1", "0"))
        self.assertEqual(self.checked(op, dict(s, plan=None))["cost"], "0")

    def test_discounted_mixed_laws_and_full_minimizer_sets(self):
        op = "discounted_projection"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, s)
        self.assertEqual(r["epsilon"], ["1/5", "0"])
        self.assertEqual(r["baseline"]["budgets"], ["13/45", "1/9"])
        self.assertEqual(r["treated"]["budgets"], ["1/5", "0"])
        self.assertEqual(r["baseline"]["coarse_values"], ["1/13", "9/13"])
        self.assertEqual(r["fine"]["minimizers"], ["first", "second"])
        self.assertEqual(r["coarse"]["minimizers"], ["first"])
        self.assertEqual(r["reported"]["minimizers"], ["first", "second"])
        self.assertEqual((r["model_bound"], r["reporting_bound"]), ("22/45", "1/65"))
        self.assertEqual(r["total_bound"], "59/117")
        self.assertFalse(r["above_threshold"])
        s["pairs"][0]["common"] = None
        s["baseline"]["subkernel"] = None
        self.assertEqual(self.checked(op, s), r)
        for group, key, wrong in (("baseline", "budgets", "14/45"),
                                  ("treated", "fine_values", "1/2"),
                                  ("fine", "minimizers", "second")):
            forged = deepcopy(r)
            forged[group][key][0] = wrong
            self.assertFalse(verify(op, s, forged))

    def test_discounted_initial_only_and_zero_overlap(self):
        op = "discounted_projection"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, dict(s, discount="0"))
        self.assertEqual(r["baseline"]["budgets"], r["epsilon"])
        self.assertEqual(r["fine"]["margin"], "0")
        self.assertEqual(r["baseline"]["coarse"], ["1/5", "1/2"])
        s["pairs"][0]["common"] = ["0", "0", "0"]
        r = self.checked(op, s)
        self.assertEqual(r["treated"]["budgets"][0], "1")
        self.assertEqual(r["baseline"]["budgets"][0], "1")
        self.reject(op, dict(s, discount="1"))

    def test_discounted_point_starts_and_reporting_equality(self):
        op = "discounted_projection"
        s = deepcopy(EXAMPLES[op])
        self.reject(op, dict(s, comparison="points"))
        s["comparison"] = "points"
        s["pairs"] = [dict(label="a", fine=["1","0","0"], coarse=["1","0"], common=None),
                      dict(label="b", fine=["0","0","1"], coarse=["0","1"], common=None)]
        s["baseline"]["reported"] = None
        s["baseline"]["coarse"] = [["1","0"],["1","0"]]
        s["baseline"]["subkernel"] = None
        r = self.checked(op, s)
        self.assertEqual((r["model_bound"], r["fine_lower"]), ("0", "1/3"))
        self.assertTrue(r["above_threshold"])
        self.assertFalse(self.checked(op, dict(s, threshold="1/3"))["above_threshold"])
        s["baseline"]["reported"] = ["1/12", "2/3"]
        s["treated"]["reported"] = ["1/4", "1"]
        r = self.checked(op, s)
        self.assertEqual((r["reporting_bound"], r["reported"]["margin"]), ("1/6", "1/6"))
        self.assertFalse(r["above_threshold"])
        self.assertEqual(r["fine_lower"], "0")
        s["pairs"][0]["fine"] = ["1/2", "1/2", "0"]
        self.reject(op, s)  # projects exactly but is not a point

    def test_discounted_source_and_target_domination(self):
        op = "discounted_projection"
        s = deepcopy(EXAMPLES[op])
        duplicate = deepcopy(s)
        duplicate["pairs"][0]["label"] = "second"
        self.reject(op, duplicate)
        for wrong in (["9/10", "0", "0"], ["0", "4/5", "0"]):
            s["pairs"][0]["common"] = wrong
            self.reject(op, s)
        s["pairs"][0]["common"] = None
        s["baseline"]["subkernel"][1] = ["0", "1", "0"]
        self.reject(op, s)  # exceeds the coarse row
        s["baseline"]["subkernel"] = None
        s["treated"]["subkernel"] = deepcopy(s["treated"]["fine"])
        s["treated"]["subkernel"][0] = ["1", "0", "0"]
        self.reject(op, s)
        s["treated"]["subkernel"] = None
        s["treated"]["reported"] = ["1"]
        self.reject(op, s)

    def test_occupation_equations_and_contraction(self):
        op = "occupation_transport"
        s = deepcopy(EXAMPLES[op])
        r = self.checked(op, s)
        self.assertEqual((r["reference_effect"], r["approximate_effect"]), ("1", "2/3"))
        self.assertEqual((r["error_bound"], r["lower"]), ("2/5", "3/5"))
        self.assertEqual(r["baseline"]["reference"]["recurrent"], [0])
        self.assertEqual(r["treated"]["reference"]["recurrent"], [1])
        self.assertEqual(r["treated"]["approximate"]["recurrent"], [0, 1])
        self.assertFalse(verify(op, s, dict(r, positive=False)))
        r["baseline"]["reference"]["invariant"] = ["1/2", "1/2"]
        self.assertFalse(verify(op, s, r))
        r = self.checked(op, dict(s, score=["1/2", "1/2"]))
        self.assertEqual(r["error_bound"], "0")
        self.assertFalse(r["positive"])
        s["treated"]["approximate"] = [["1", "0"], ["0", "1"]]
        self.reject(op, s)


if __name__ == "__main__":
    unittest.main()
