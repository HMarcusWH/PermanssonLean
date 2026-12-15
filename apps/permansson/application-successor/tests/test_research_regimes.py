"""Model-level examples and hostile certificate checks for the finite regime tests."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import unittest

from permansson_app.errors import AppError
from permansson_app.research import regimes, regimes_check


def model(rows):
    states = [f"s{i}" for i in range(len(rows))]

    def weights(row):
        if type(row) is int:
            return {s: str(int(i == row)) for i, s in enumerate(states)}
        return dict(zip(states, map(str, row), strict=True))

    return {
        "format": "Permansson.App.FiniteStrategicWorld.v1",
        "states": {"strategic": states, "world": ["x"], "actions": ["a"]},
        "feasible": [{"s": s, "x": "x", "actions": ["a"]} for s in states],
        "alpha": [{"s": s, "x": "x", "weights": {"a": "1"}} for s in states],
        "P": [{"s": s, "x": "x", "a": "a", "weights": {"x": "1"}} for s in states],
        "U": [{"s": s, "x": "x", "a": "a", "xp": "x", "weights": weights(row)}
              for s, row in zip(states, rows)],
    }


def case(before, after, bits, target, basin=None, region=None, starts=None):
    states = list(range(len(bits)))
    return {"baseline": model(before), "intervention": {"target": "U", "treated": model(after)},
            "region": region or states, "basin": basin or states, "comparison": starts or basin or states,
            "descriptor": list(map(bool, bits)), "target_true_mass": str(target),
            "observation": [f"obs{i}" for i in states]}


class Regimes(unittest.TestCase):
    def checked(self, subject, name="regime_boolean"):
        result = regimes.compute(name, subject)
        self.assertTrue(regimes_check.verify(name, subject, result))
        return result

    def test_examples(self):
        for name, subject in regimes.EXAMPLES.items():
            with self.subTest(operation=name):
                out = self.checked(subject, name)
                self.assertFalse(regimes_check.verify(name, subject, {**out, "extra": False}))
                if name == "regime_signature":
                    self.assertFalse(out["signature_match"])
                    self.assertEqual(out["baseline"]["different_rows"], [])
                    self.assertEqual(out["members"][1]["different_support"], [0, 1])
                    self.assertEqual(out["members"][1]["right_effects"], ["0", "0"])
                else:
                    self.assertEqual(out["grounded_witnesses"],
                                     ["reset"] if name == "regime_family" else ["singleton"])
                    self.assertEqual(out["gates"]["persistent_mass"], "1/2")
                    self.assertTrue(out["gates"]["uniform_forward_rich"])
                    if name == "regime_family":
                        keep, reset = out["protocols"]
                        self.assertEqual(keep["mixture_effect"], "3/4")
                        self.assertEqual(keep["zero_starts"], [0])
                        self.assertEqual(reset["minimum_effect"], "1")

    def test_alpha_and_zero_probability_branches(self):
        def policy(action):
            states = ["x", "y"]
            actions = ["alternate", "high"]
            return {
                "format": "Permansson.App.FiniteStrategicWorld.v1",
                "states": {"strategic": ["s"], "world": states, "actions": actions},
                "feasible": [{"s": "s", "x": i, "actions": actions} for i in states],
                "alpha": [{"s": "s", "x": i, "weights": {a: str(int(a == action)) for a in actions}}
                          for i in states],
                "P": [{"s": "s", "x": i, "a": a,
                       "weights": {j: str(int(j != i if a == "alternate" else j == "y")) for j in states}}
                      for a in actions for i in states],
                "U": [{"s": "s", "x": i, "a": a, "xp": j, "weights": {"s": "1"}}
                      for i in states for j in states for a in actions],
            }

        q = deepcopy(regimes.EXAMPLES["regime_boolean"])
        q.update(baseline=policy("alternate"),
                 intervention={"target": "alpha", "treated": policy("high")})
        self.assertEqual(self.checked(q)["grounded_witnesses"], ["singleton"])
        q["intervention"]["treated"]["P"][0]["weights"] = {"x": "1", "y": "0"}
        with self.assertRaises(AppError):
            regimes.compute("regime_boolean", q)

    def test_shared_class_targets_and_entry(self):
        q = case([1, 0, 3, 2], [1]*4, [0, 1, 0, 1], "1/2")
        out = self.checked(q)
        self.assertEqual(out["gates"]["sharp_true_masses"], ["1/2"])
        self.assertTrue(out["gates"]["exact_gr"])
        self.assertEqual(out["baseline"]["witness_starts"], [0, 2])
        q = case([["1/2", "1/2"], 1], [0, 0], [0, 1], 1)
        out = self.checked(q)
        self.assertEqual(out["gates"]["uniform_entry_lower_bound"], "3/4")
        self.assertEqual(out["gates"]["positive_time_spreads"], ["3/8", "0"])

    def test_mean_trap(self):
        q = case([[0, 0, "1/2", "1/2"]] * 2 + [2, 3], [3]*4, [0, 1, 0, 1], "1/2", [0, 1])
        out = self.checked(q)
        self.assertEqual(out["gates"]["wrong_target_classes"], [[2], [3]])
        self.assertTrue(out["gates"]["no_common_target"])
        self.assertEqual(out["baseline"]["witness_starts"], [0, 0])
        self.assertFalse(out["gates"]["exact_gr"])
        self.assertNotIn("opposing_classes", out["protocols"][0])
        self.assertEqual(out["protocols"][0]["minimum_effect"], "1/2")
        self.assertFalse(out["uniform_witnesses"])

    def test_separate_domains(self):
        q = case([1, 0, 3, 3], [1]*4, [0, 1, 0, 1], "1/2", [0, 1], [0, 1, 2])
        out = self.checked(q)
        self.assertEqual(out["gates"]["leaking_edges"], [[2, 3]])
        self.assertFalse(out["gates"]["exact_gr"])
        q.update(region=[0, 1, 2, 3], basin=[0, 1, 2])
        out = self.checked(q)
        self.assertEqual(out["gates"]["wrong_target_classes"], [[3]])
        self.assertFalse(out["gates"]["exact_gr"])
        q["basin"] = [0, 1]
        self.assertTrue(self.checked(q)["gates"]["exact_gr"])
        q["target_true_mass"] = "1/3"
        self.assertFalse(self.checked(q)["gates"]["exact_gr"])

    def test_original_and_confirmatory(self):
        q = case([1, 1, 2], [2]*3, [0, 0, 1], 0, [0, 1])
        out = self.checked(q)
        self.assertTrue(out["gates"]["exact_gr"])
        self.assertTrue(out["uniform_witnesses"])
        self.assertFalse(out["gates"]["confirmatory_gr"])
        self.assertFalse(out["grounded_witnesses"])
        q["descriptor"][2] = False
        self.assertFalse(self.checked(q)["gates"]["exact_gr"])
        later = case([1, 2, 2], [0]*3, [0, 0, 1], 1, [0, 1])
        out = self.checked(later)
        self.assertEqual(out["gates"]["descriptor_contrast"], [1, 1, "1"])
        self.assertTrue(out["gates"]["confirmatory_gr"])
        self.assertTrue(out["gates"]["forward_rich"])
        self.assertFalse(out["gates"]["uniform_forward_rich"])
        self.assertEqual(out["protocols"][0]["opposing_classes"], [0])
        self.assertEqual(out["protocols"][0]["minimum_effect"], "1")
        self.assertEqual(out["gates"]["entry_paths"][0], [0, 1, 2])
        instant = self.checked(case([1, 1], [0, 0], [0, 1], 1))
        self.assertTrue(instant["gates"]["confirmatory_gr"])
        self.assertFalse(instant["gates"]["forward_rich"])

    def test_fibres_include_outside_states(self):
        q = case([1, 0, 2], [1]*3, [0, 1, 0], "1/2", [0, 1], [0, 1])
        for labels, pair in [(["a", "b", "a"], [0, 2]), (["a", "a", "b"], [0, 1])]:
            q["observation"] = labels
            out = self.checked(q)
            self.assertTrue(out["uniform_witnesses"])
            self.assertFalse(out["grounded_witnesses"])
            self.assertEqual(out["grounding"], {"decoder": None, "conflicts": [pair]})

    def test_fractional_extremes(self):
        delta = Fraction(1, 2**100)
        t = [[0, 0, 1 - delta, delta], [0, 0, "1/4", "3/4"], 2, 3]
        q = case([1, 0, 2, 3], t, [0, 1, 0, 1], "1/2", [1, 0], [0, 1])
        record = self.checked(q)["protocols"][0]
        self.assertEqual(record["effects"], ["3/4", str(delta)])
        self.assertTrue(record["uniform_relative_pr"])
        self.assertEqual(record["minimizers"], [0])
        q["intervention"]["treated"] = model([2, *t[1:]])
        self.assertFalse(self.checked(q)["uniform_witnesses"])
        t[0] = [0, 0, 1 - Fraction(1, 2**128), Fraction(1, 2**128)]
        q["intervention"]["treated"] = model(t)
        with self.assertRaises(ValueError):
            regimes.compute("regime_boolean", q)

    def test_family_requires_one_witness(self):
        q = case([1, 0, 2, 3], [2]*4, [0, 1, 0, 1], "1/2", [0, 1])
        del q["intervention"]
        q["family"] = [{"label": label, "target": "U", "treated": model(rows)}
                       for label, rows in (("x", [2, 3, 2, 3]), ("y", [3, 2, 2, 3]))]
        q["mixture"] = ["1/2", "1/2"]
        out = self.checked(q, "regime_family")
        self.assertEqual(out["best_margin_labels"], ["x", "y"])
        self.assertEqual([x["zero_starts"] for x in out["protocols"]], [[0], [1]])
        self.assertFalse(out["uniform_witnesses"])

    def test_signatures_and_support(self):
        def side(p):
            rows = [[0, 0, 1 - p, p]] * 2 + [2, 3]
            return {"baseline": model([1, 0, 2, 3]),
                    "family": [{"label": "x", "target": "U", "treated": model(rows)}]}
        q = {"left": side(Fraction(1, 4)), "right": side(Fraction(1, 2)),
             "descriptor": [False, True, False, True]}
        name = "regime_signature"
        result = self.checked(q, name)
        row = result["members"][0]
        self.assertEqual(row["different_support"], [])
        self.assertEqual(row["different_rows"], [0, 1])
        self.assertEqual(row["left_effects"][0], "1/4")
        self.assertEqual(row["right_effects"][0], "1/2")
        row["left_tail"][0] = "1/2"
        self.assertFalse(regimes_check.verify(name, q, result))
        q["right"] = deepcopy(q["left"])
        self.assertTrue(self.checked(q, name)["intervention_compatible"])
        q["right"]["family"][0]["target"] = "alpha+U"
        self.assertFalse(self.checked(q, name)["intervention_compatible"])

    def test_invalid(self):
        name = "regime_boolean"
        q = deepcopy(regimes.EXAMPLES[name])
        for field, value in [("comparison", [0]), ("comparison", [0, True]), ("region", [0]),
                             ("basin", [0, 0]), ("descriptor", [0, 1]), ("target_true_mass", "4/3"),
                             ("observation", ["x", ""]), ("unknown", True)]:
            with self.assertRaises((ValueError, AppError)):
                regimes.compute(name, {**q, field: value})
        for family in ([], [{"label": "x", **q["intervention"]}]*2):
            with self.assertRaises(ValueError):
                regimes.compute("regime_family", {**regimes.EXAMPLES["regime_family"], "family": family})
        for mixture in (["1/2", "1"], ["1"], ["0", True]):
            with self.assertRaises((ValueError, AppError)):
                regimes.compute("regime_family", {**regimes.EXAMPLES["regime_family"], "mixture": mixture})
        q["intervention"]["target"] = "alpha"
        with self.assertRaises(AppError):
            regimes.compute(name, q)
        q = deepcopy(regimes.EXAMPLES["regime_signature"])
        q["right"]["family"][0]["label"] = "other"
        with self.assertRaises(ValueError):
            regimes.compute("regime_signature", q)

    def test_forgery(self):
        name = "regime_family"
        q = regimes.EXAMPLES[name]
        output = self.checked(q, name)
        for keys, bad in [
            (["gates", "exact_gr"], 1), (["gates", "entry_horizon"], True),
            (["gates", "descriptor_contrast"], None), (["gates", "positive_time_pairs", 0], [1, 2]),
            (["grounding", "decoder", 0, "truth"], True), (["uniform_witnesses"], ["keep"]),
            (["protocols", 0, "mixture_effect"], "1"), (["protocols", 1, "opposing_classes"], []),
            (["baseline", "occupation", "bottom_classes", 0, 0], False),
            (["baseline", "occupation", "stationary_laws", 0, 0], "1/3"),
            (["protocols", 0, "treated", "occupation", "absorption_weights", 0], ["0", "1"]),
        ]:
            edited = deepcopy(output)
            node = edited
            for key in keys[:-1]:
                node = node[key]
            node[keys[-1]] = bad
            with self.subTest(path=keys):
                self.assertFalse(regimes_check.verify(name, q, edited))

    def test_three_state_orbits(self):
        # Independent oracle using eventual cycles of deterministic paths.
        def cycle_mass(rows, i):
            path = []
            while i not in path:
                path.append(i)
                i = rows[i]
            loop = path[path.index(i):]
            return Fraction(sum(s != 0 for s in loop), len(loop))

        for rows in product(range(3), repeat=3):
            limits = [cycle_mass(rows, i) for i in range(3)]
            exact = len(set(limits)) == 1
            q = case(rows, [1]*3, [0, 1, 1], limits[0])
            out = self.checked(q)
            self.assertEqual(out["gates"]["exact_gr"], exact)
            self.assertEqual(bool(out["uniform_witnesses"]), exact and limits[0] != 1)
            self.assertEqual(out["baseline"]["tail_probability"], [str(int(p == 1)) for p in limits])


if __name__ == "__main__":
    unittest.main()
