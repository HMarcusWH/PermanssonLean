"""Finite witness, non-closure, arithmetic and protocol regressions."""

from copy import deepcopy
from fractions import Fraction
import unittest

from permansson_app.errors import AppError
from permansson_app.research.games import EXAMPLES, OPERATIONS, compute
from permansson_app.research.games_check import verify


class ResearchGames(unittest.TestCase):
    def checked(self, op, **changes):
        request = deepcopy(EXAMPLES[op])
        request.update(changes)
        result = compute(op, request)
        self.assertTrue(verify(op, request, result))
        return result

    def rejected(self, op, subject):
        with self.assertRaises((ValueError, AppError)):
            compute(op, subject)
        self.assertFalse(verify(op, subject, {}))

    def test_strict_requests(self):
        self.assertEqual(set(OPERATIONS), set(EXAMPLES))
        for op, data in EXAMPLES.items():
            self.rejected(op, {**data, "extra": 0})
            self.assertFalse(verify(op, data, {}))
        self.rejected("mode_resistance", {**EXAMPLES["mode_resistance"], "discount": ["1", "1/2"]})
        self.rejected("action_record", {**EXAMPLES["action_record"], "schedule": [[True, 1]]})
        self.rejected("threshold_engagement", {**EXAMPLES["threshold_engagement"], "cost": ["2", "1"]})
        self.rejected("threshold_engagement", {**EXAMPLES["threshold_engagement"], "point": ["0", "16777216"]})
        self.rejected("brown_mackay_grid", {**EXAMPLES["brown_mackay_grid"], "replacement": [601, 0]})

    def test_economic_witness_and_zero_range(self):
        op = "mode_resistance"
        result = self.checked(op)
        for player in result["players"]:
            self.assertEqual(player["values"], ["4", "4", "0"])
            self.assertEqual(player["rows"][0]["margin"], "2")
            self.assertEqual(player["rows"][2]["range"], "0")
            self.assertEqual(player["rows"][2]["normalized"], "0")
        result["players"][1]["values"][1] = "5"
        self.assertFalse(verify(op, EXAMPLES[op], result))

    def test_one_shot_failure_and_nonstationary_law(self):
        op = "mode_resistance"
        data = deepcopy(EXAMPLES[op])
        data["states"][0]["outcomes"][0][1][1] = "5"
        self.rejected(op, data)
        self.rejected(op, {**EXAMPLES[op], "stationary": ["1", "0", "0"]})

    def test_affine_invariance_mode_restriction_and_drift(self):
        def state(rewards):
            return {"modes": [[0, 0, 1], [1]], "selected": [0, 0],
                    "outcomes": [[[str(r), "0", ["1/2", "1/2"]]] for r in rewards]}

        def scenario(k, c):
            return self.checked("mode_resistance",
                                states=[state([4*k+c, k+c, 2*k+c]), state([c, c, c])],
                                stationary=["1/2", "1/2"])["players"]

        first, second = scenario(1, 0)
        self.assertEqual(first["rows"][0]["mode_changes"], [2])
        self.assertEqual(first["rows"][0]["normalized"], "2/3")
        self.assertEqual(first["zero_extended_drift"], ["-1/3", "1/3"])
        self.assertEqual(first["stationary_level"], "1/3")
        self.assertEqual(first["stationary_drift"], "0")
        self.assertIsNone(second["rows"][0]["normalized"])
        self.assertEqual(first["zero_extended_drift"], scenario(3, -5)[0]["zero_extended_drift"])

    def test_spectral_bracket_and_withdrawal(self):
        op = "threshold_engagement"
        result = self.checked(op)
        self.assertTrue(result["closed"])
        self.assertEqual(result["positive_growth_margin"], 1)
        self.assertEqual(result["permanent_withdrawal_factor"], "1/2")
        self.assertEqual(result["point"]["cross_effect"], ["2", "1/2"])
        matrix = result["engagement_matrix"]
        lo, hi = map(Fraction, matrix["lambda_bounds"])
        self.assertLess((lo-Fraction(1, 2))**2, Fraction(1, 2))
        self.assertGreater((hi-Fraction(1, 2))**2, Fraction(1, 2))
        matrix["lambda_bounds"][0] = "1"
        self.assertFalse(verify(op, EXAMPLES[op], result))

    def test_equilibrium_with_leaking_region(self):
        for alpha, sign in ((["2", "1/4"], 1), (["1", "1/4"], 0), (["1/2", "1/4"], -1)):
            data = self.checked("threshold_engagement", coupling=alpha)
            self.assertTrue(data["profile_equilibrium"])
            self.assertFalse(data["closed"])
            self.assertEqual(data["engagement_matrix"]["growth_sign"], sign)
            self.assertIsNone(data["closed_region_growth_sign"])
            self.assertIsNone(data["positive_growth_margin"])

    def test_boundary_and_opposite_threshold(self):
        op = "threshold_engagement"
        result = self.checked(op, coupling=["1/2", "1/2"])
        self.assertEqual(result["closed_region_growth_sign"], 0)
        self.assertEqual(result["positive_growth_margin"], 0)
        self.assertEqual(result["engagement_matrix"]["rational_composition"], ["1/2", "1/2"])
        other = self.checked(op, half_saturation=["3", "2"], cost=["1", "1/2"], point=["1", "2"])
        self.assertEqual(other["threshold"], ["2/3", "3"])
        self.assertEqual(other["point"]["policy"], "WW")
        self.assertEqual(other["point"]["stage_advantage"], ["1", "1/2"])
        self.assertEqual(other["point"]["cross_effect"], ["0", "0"])

    def test_frozen_grid(self):
        op = "brown_mackay_grid"
        proof = self.checked(op)
        self.assertEqual(proof["triggers"], 361201)
        self.assertEqual(proof["optimal_indices"], [387, 430])
        self.assertEqual(proof["profits"], ["193113/160000", "3053/4000"])
        self.assertEqual(proof["compliance_gap"], "63/160000")
        self.assertEqual(proof["selection_gap"], "53/160000")
        self.assertEqual(proof["root_gap"], "19133/64000000")
        self.assertEqual(proof["replacement_settlement"], ["21/20", "229/200"])
        self.assertEqual(proof["high_roots"], 90601)
        self.assertEqual(proof["high_responses"], 54304)
        self.assertEqual(proof["survival_loss_interval"], ["21/20", "387/200"])
        proof["high_responses"] += 1
        self.assertFalse(verify(op, EXAMPLES[op], proof))

    def test_grid_interval_and_compliance_tie(self):
        op = "brown_mackay_grid"
        for tau, distance in (("21/20", "0"), ("387/200", "1"), ("3871/2000", "0")):
            self.assertEqual(self.checked(op, threshold=tau)["survival_distance"], distance)
        # 533*(800-3*533+2*514) = 122057, exactly B's best off-target profit.
        tie = self.checked(op, replacement=[514, 533])
        self.assertEqual(tie["replacement_settlement"], ["257/100", "533/200"])
        self.assertIsNone(tie["survival_loss_interval"])

    def test_shifted_record_and_common_baseline(self):
        op = "action_record"
        first = self.checked(op)
        self.assertEqual(first["world_tv"], "0")
        self.assertEqual(first["recorded_tv"], "1")
        self.assertEqual(first["treated"]["paths"][0]["record"], [None, [0, 0], [1, 0]])
        self.assertEqual(first["treated"]["event"], "1")
        self.assertEqual(first["comparison"]["event"]["margin"], "1")
        self.assertEqual(first["comparison"]["survival"]["margin"], "0")
        first = self.checked(op, region=[0])
        altered = deepcopy(EXAMPLES[op]["states"])
        for state in altered:
            state["outcomes"][1][0][2] = ["0", "1"]
        second = self.checked(op, states=altered, region=[0])
        self.assertEqual(first["baseline"], second["baseline"])
        self.assertEqual(first["treated"]["survival"], "1/4")
        self.assertEqual(second["treated"]["survival"], "0")
        self.assertEqual(second["world_tv"], "1/2")
        first["treated"]["paths"][0]["record"][1][0] = False
        self.assertFalse(verify(op, {**EXAMPLES[op], "region": [0]}, first))

    def test_record_sparsity_and_selection(self):
        op = "action_record"
        result = self.checked(op, schedule=[[None, 1]], event=[0, 1])
        self.assertEqual(result["recorded_tv"], "0")
        self.assertEqual(result["comparison"]["event"]["treated"], ["0", "1"])
        self.assertEqual(result["comparison"]["event"]["margin"], "0")
        self.rejected(op, {**EXAMPLES[op], "schedule": [[0, 1]]*4})
        states = deepcopy(EXAMPLES[op]["states"])
        states[0]["outcomes"][0][0][2] = ["1/3", "1/3"]
        self.rejected(op, {**EXAMPLES[op], "states": states})
