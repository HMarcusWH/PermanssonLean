"""Numerical, scope and forgery checks for the installed observation operations."""

from copy import deepcopy
import unittest

from permansson_app.errors import AppError
from permansson_app.research.observation import EXAMPLES, OPERATIONS, compute
from permansson_app.research.observation_check import verify


def example(name):
    return deepcopy(EXAMPLES[name])


class ObservationTest(unittest.TestCase):
    def checked(self, name, data):
        result = compute(name, data)
        self.assertTrue(verify(name, data, result))
        return result

    def rejected(self, name, data):
        with self.assertRaises((ValueError, AppError)):
            compute(name, data)
        try:
            self.assertFalse(verify(name, data, compute(name, example(name))))
        except (ValueError, AppError):
            pass

    def test_examples_and_mutations(self):
        self.assertEqual(set(OPERATIONS), set(EXAMPLES))
        for name in OPERATIONS:
            with self.subTest(operation=name):
                data = example(name)
                result = self.checked(name, data)
                self.assertEqual(data, EXAMPLES[name])
                del result[next(iter(result))]
                self.assertFalse(verify(name, data, result))
                self.rejected(name, dict(data, extra=0))
        self.assertFalse(verify("unknown", {}, {}))

    def test_whole_fibre_zero_mass_conflict_and_zero_reward(self):
        name = "legal_fibres"
        data = example(name)
        self.assertEqual(self.checked(name, data), {"menus": [[]], "rule": None, "rule_reward": None})
        data["legal"][1] = [True, True]
        data["legal"][0] = [True, True]
        result = self.checked(name, data)
        self.assertEqual(result["rule"], [0])
        self.assertEqual(result["rule_reward"], "0")
        self.assertFalse(verify(name, data, dict(result, rule=[False])))
        self.rejected(name, dict(data, keys=[0, 2]))
        data["legal"][1][0] = 1
        self.rejected(name, data)

    def test_key_closure_including_unreachable_rows(self):
        name = "autonomous_keys"
        data = example(name)
        self.assertEqual(self.checked(name, data)["reachable"], [0, 1])
        data["initial"] = ["0", "0", "1"]
        self.assertEqual(self.checked(name, data)["reachable"], [1])
        data["transitions"][1][1] = ["1", "0", "0"]
        self.assertEqual(self.checked(name, data)["conflict"], [1, 1])
        data["transitions"][1] = [None, None]
        self.rejected(name, data)

    def test_alpha_branching_replay_and_forgery(self):
        name = "belief_alpha"
        data = example(name)
        result = self.checked(name, data)
        self.assertEqual(list(map(len, result["layers"])), [1, 2, 8])
        self.assertEqual(result["maximizers"], [1])
        self.assertEqual(result["value"], "1")
        self.assertEqual(result["terminal_law"], ["0", "1"])
        trace = {tuple(x["observations"]): x for x in result["trace"]}
        self.assertEqual(trace[()]["branches"], ["1/2", "1/2"])
        self.assertEqual([trace[(o,)]["action"] for o in range(2)], [0, 1])
        self.assertIsNone(trace[0, 1]["posterior"])
        forged = deepcopy(result)
        forged["layers"][-1][7]["alpha"][0] = "1"
        self.assertFalse(verify(name, data, forged))
        trace[(1,)]["posterior"] = ["1", "0"]
        self.assertFalse(verify(name, data, result))
        # Removing the informative observation eliminates the advantage.
        data["steps"][0]["sensor"][0] = [["1", "0"], ["1", "0"]]
        self.assertEqual(self.checked(name, data)["value"], "1/2")

    def test_alpha_boundary_ties_thresholds_and_empty_plan(self):
        name = "belief_alpha"
        data = example(name)
        data["steps"] = data["steps"][1:]
        data["terminal"] = ["-1", "1"]
        out = self.checked(name, data)
        self.assertEqual((out["maximizers"], out["selected"], out["value"]), ([0, 1], 0, "0"))
        for prior, winner in [(["1/3", "2/3"], 1), (["2/3", "1/3"], 0)]:
            out = self.checked(name, dict(data, prior=prior))
            self.assertEqual(out["maximizers"], [winner])
        self.assertEqual(self.checked(name, dict(data, steps=[]))["terminal_law"], data["prior"])
        self.rejected(name, dict(data, steps=data["steps"] * 4))
        self.checked(name, dict(data, terminal=["1/" + str(2**95), "1"]))
        self.rejected(name, dict(data, terminal=["1/" + str(2**96), "1"]))
        self.rejected(name, dict(data, chronology="observe_then_act"))
        data["steps"][0]["sensor"][1][1] = ["1/2", "1/4"]
        self.rejected(name, data)

    def test_device_preserves_actions(self):
        name = "mediated_actions"
        data = example(name)
        correlated = self.checked(name, data)["rows"][0]
        self.assertFalse(correlated["product"])
        self.assertEqual(correlated["first"], ["1/2", "1/2"])
        data["joint"] = [[["1", "0"], ["0", "0"]]]
        a = self.checked(name, data)["rows"][0]
        data["joint"] = [[["0", "0"], ["0", "1"]]]
        b = self.checked(name, data)["rows"][0]
        self.assertTrue(a["product"])
        self.assertEqual(a["next"], b["next"])
        self.assertNotEqual(a["marked"], b["marked"])
        data["joint"][0][0][0] = "1"
        self.rejected(name, data)

    def test_transition_first_chronology(self):
        name = "word_filter"
        data = example(name)
        result = self.checked(name, data)
        row = result["prefixes"][-1]
        self.assertEqual(row["likelihood"], "1/2")
        self.assertEqual(row["posterior"], ["0", "1"])
        self.assertEqual(row["joint"], ["0", "1/3"])
        row["joint"] = row["endpoint"]
        self.assertFalse(verify(name, data, result))
        self.assertEqual(self.checked(name, dict(data, steps=[]))["prefixes"][0]["posterior"], data["prior"])
        self.rejected(name, dict(data, chronology="observation_action_transition"))
        self.rejected(name, dict(data, steps=data["steps"] * 13))
        data["steps"][0]["action"] = True
        self.rejected(name, data)

    def test_impossible_word_and_policy(self):
        name = "word_filter"
        data = example(name)
        step = data["steps"][0]
        step["policy"] = ["1", "0"]
        row = self.checked(name, data)["prefixes"][-1]
        self.assertEqual(row["joint"], ["0", "0"])
        self.assertIsNotNone(row["posterior"])
        step["transition"][0] = ["1", "0"]
        data["steps"].append(deepcopy(step))
        data["steps"][1]["observed"] = 0
        for row in self.checked(name, data)["prefixes"][1:]:
            self.assertEqual(row["likelihood"], "0")
            self.assertIsNone(row["posterior"])
        step["sensor"][0][0] = "1/2"
        self.rejected(name, data)

    def test_mediation_positive_and_used_support(self):
        name = "finite_mediation"
        data = example(name)
        result = self.checked(name, data)
        self.assertEqual(result["means"], ["7/3", "5/3", "10/3", "8/3"])
        self.assertEqual(result["effects_0_to_1"], {"direct": "1", "mediated": "-2/3", "total": "1/3"})
        result["positive_cells"][0][-1] = "100"
        self.assertFalse(verify(name, data, result))
        data["model"] = example("joint_response")["left"]
        self.rejected(name, data)
        data["pairs"] = [[0, 0], [1, 1]]
        self.assertEqual(self.checked(name, data)["means"], ["0", "1"])
        data["model"]["assignment"] = [["1", "0"]]
        self.rejected(name, data)
        data["pairs"] = [[0, 0]]
        self.assertEqual(self.checked(name, data)["means"], ["0"])
        self.rejected(name, dict(data, pairs=[[0, False]]))

    def test_zero_covariate_and_outcome_noise(self):
        name = "finite_mediation"
        data = example(name)
        model = data["model"]
        model["outcome_noise"] = [["1/2", "1/2"]]
        model["outcome"] = [[[["-1", "3"], ["1", "5"]], [["0", "4"], ["2", "6"]]]]
        for rows in model.values():
            rows.append(deepcopy(rows[0]))
        model["covariates"][1] = "0"
        model["assignment"][1] = ["1", "0"]
        self.assertEqual(self.checked(name, data)["means"], ["7/3", "5/3", "10/3", "8/3"])
        model["covariates"] = ["1/2", "1/2"]
        self.rejected(name, data)

    def test_response_is_structural(self):
        name = "joint_response"
        data = example(name)
        result = self.checked(name, data)
        self.assertTrue(result["same_observations"])
        self.assertFalse(result["same_response"])
        self.assertEqual(result["responses"], [[["0", "1"]], [["1", "1"]]])
        data["right"]["outcome"][0][0][0][0] = "1"
        self.assertFalse(self.checked(name, data)["same_observations"])
        self.rejected(name, dict(data, mediator=2))

    def test_completion_and_boundaries(self):
        name = "completion_bounds"
        data = example(name)
        result = self.checked(name, data)
        self.assertEqual((result["lower"], result["upper"], result["width"]), ("5/14", "4/7", "3/14"))
        for q, r, label, width in [("1", "3/5", "active", "0"),
                                   ("4/5", "1/2", "unknown", "1/5"),
                                   ("2/3", "0", "inactive", "1/3"),
                                   ("0", None, "unevaluable", "1")]:
            result = self.checked(name, dict(data, channels=[[[q, r]] * 7]))
            self.assertEqual(result["classification"], label)
            self.assertEqual(result["width"], width)
            self.assertEqual(result["channels"][0]["evaluable"], q in ("1", "4/5"))
        self.assertIsNone(result["observed"])
        self.rejected(name, dict(data, channels=[[["0", "0"]] * 7]))
        self.rejected(name, dict(data, days=28))

    def test_thinning(self):
        name = "poisson_thinning"
        data = example(name)
        result = self.checked(name, data)
        self.assertEqual(result["compatible"], [0, 1])
        self.assertEqual(result["poisson_means"], ["3", "3", "6"])
        self.rejected(name, dict(data, exposure="0"))
        self.rejected(name, dict(data, candidates=[["1", "0"]]))
        self.rejected(name, dict(data, candidates=[["1", "1/2"], ["-1", "1"]]))
        self.assertEqual(self.checked(name, dict(data, candidates=[["0", "1"]]))["poisson_means"], ["0"])

    def test_lag_and_projection(self):
        name = "reserve_lag"
        data = example(name)
        result = self.checked(name, data)
        self.assertEqual(result["first_projected_difference"], 2)
        self.assertEqual(result["zero"][1][:2], result["baseline"][1][:2])
        self.assertEqual(result["zero"][-1][-1], "1/16")
        data["world_coefficients"] = ["1/4", "1", "1", "0"]
        result = self.checked(name, dict(data, tau="10"))
        self.assertIsNone(result["first_projected_difference"])
        self.assertEqual(result["baseline"][1][-1], "1")
        self.rejected(name, dict(data, actions=["1"] * 13))
        self.rejected(name, dict(data, tau="1000001"))


if __name__ == "__main__":
    unittest.main()
