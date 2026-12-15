"""Finite two-player tests covering omitted actions and mixed starts."""
from copy import deepcopy
from itertools import product
import unittest

from permansson_app.errors import AppError
from permansson_app.research import multiagent, multiagent_check


def sample(name="marked_history"):
    return deepcopy(multiagent.EXAMPLES[name])


def asymmetric(t):
    # Private dimensions 1 and 2, reversed action dimensions and a binary world.
    single = {"action": ["0"] * 4, "update": ["0"] * 16}
    high = {"action": ["1"] * 4, "update": ["0"] * 16}
    opponent = {"action": ["0"] * 4, "update": ["0", "1"] * 8}
    return {"sizes": [1, 1, 2, 2] if t == 0 else [1, 2, 1, 2],
            "actions": [2, 1] if t == 0 else [1, 2], "treated": t,
            "players": [single, opponent] if t == 0 else [opponent, single],
            "world": ["1/4", "2/3"] * 4, "common": ["0"] * 16,
            "replacement": high, "anchors": [deepcopy(opponent)],
            "goal": [3], "comparison": [0, 3] if t == 0 else [3, 0],
            "initial": ["1/2", "0", "0", "1/2"]}


class Multiagent(unittest.TestCase):
    def checked(self, q, op="marked_history"):
        result = multiagent.compute(op, q)
        self.assertTrue(multiagent_check.verify(op, q, result))
        return result

    def invalid(self, q, op="marked_history"):
        with self.assertRaises((AppError, ValueError)):
            multiagent.compute(op, q)
        self.assertFalse(multiagent_check.verify(op, q, {}))

    def test_swap(self):
        op = "player_swap"
        out = self.checked(sample(op), op)
        self.assertEqual(out["state_map"], [0, 2, 1, 3, 4, 6, 5, 7])
        self.assertEqual(out["action_map"], [0, 2, 1, 3])
        self.assertEqual(out["matched_starts"], [0, 2])
        self.assertEqual(out["mixed_scores"], ["0", "1", "0"])
        self.assertEqual(out["closed_margin"], "1")
        self.assertEqual(out["open_margin"], "0")
        self.assertEqual(out["margin_distance"], out["adaptation_bound"])

    def test_asymmetry_and_physical_order(self):
        q = {"original": asymmetric(0), "swapped": asymmetric(1), "horizon": 8}
        res = self.checked(q, "player_swap")
        self.assertEqual(res["mixed_scores"], ["1/4", "2/3", "2/3"])
        self.assertEqual(res["closed_margin"], "5/12")
        self.assertEqual(res["adaptation_bound"], "0")
        q["swapped"]["world"][0] = "1/3"
        self.invalid(q, "player_swap")

    def test_mixed_common_world_and_asymmetric_pullback(self):
        def side(t):
            low = {"action": ["0"] * 4, "update": ["0"] * 32}
            high = {"action": ["1"] * 4, "update": ["0"] * 32}
            physical = (["0", "0", "1", "1"] if t == 0 else ["0", "1", "0", "1"]) * 4
            return {"sizes": [2, 1, 1, 2], "actions": [2, 2], "treated": t,
                    "players": [low, high] if t == 0 else [high, low],
                    "world": physical, "common": [p for p in physical for _ in range(2)],
                    "replacement": high, "anchors": [high],
                    "goal": [3], "comparison": [0, 3], "initial": ["1/2", "0", "0", "1/2"]}

        q = {"original": side(0), "swapped": side(1), "horizon": 1}
        out = self.checked(q, "player_swap")
        self.assertEqual(out["mixed_scores"], ["0", "1", "1"])
        for field in ("world", "common"):
            wrong = deepcopy(q)
            wrong["swapped"][field] = wrong["original"][field]
            self.invalid(wrong, "player_swap")

    def test_failed_transport(self):
        op = "player_swap"
        for key, wrong in [("goal", [5]), ("comparison", [0, 1]), ("treated", 0)]:
            q = sample(op)
            q["swapped"][key] = wrong
            self.invalid(q, op)
        q = sample(op)
        q["swapped"]["common"] = q["original"]["common"]
        self.invalid(q, op)
        q = sample(op)
        q["swapped"]["players"][0]["update"][-1] = "0"
        self.invalid(q, op)
        q = sample(op)
        q["swapped"]["initial"] = q["original"]["initial"]
        self.invalid(q, op)

    def test_reactive_and_two_strict_anchors(self):
        out = self.checked(sample())
        baseline, closed, left, right = out["protocols"]
        self.assertEqual(baseline["marked_prefix"], ["1", "1/2", "1/4"])
        self.assertEqual(closed["marked_prefix"], ["1", "0", "0"])
        for row in (baseline, closed, left, right):
            self.assertEqual(row["key_prefix"], ["1", "1/2", "1/4"])
        self.assertEqual([x["first_diagonal"] for x in out["protocols"]], ["1", "0", "1", "0"])
        self.assertEqual(out["supported_updates"], [0, 1, 4, 5])
        self.assertEqual(out["control_conflicts"], [None]*3)
        self.assertEqual(out["anchor_checks"][1]["update_disagreement"], 0)
        self.assertFalse(out["strict_obstruction"])
        self.assertEqual(out["open_history_conflicts"], [0, 1])

    def test_all_short_words(self):
        q = sample()
        for n in range(3):
            for word in product(product(range(2), [0], range(2)), repeat=n):
                q["word"] = [list(m) for m in word]
                base, closed, *_ = self.checked(q)["protocols"]
                for i, record in enumerate((base, closed)):
                    ok = all(a ^ i == k for a, _, k in word)
                    target = ["1", "1/2", "1/4"][n]
                    self.assertEqual(record["key_prefix"][-1], target)
                    self.assertEqual(record["marked_prefix"][-1], target if ok else "0")

    def test_checked_both_anchors_only_on_support(self):
        q = sample()
        model = q["model"]
        model["players"][1] = {"action": ["0", "0"], "update": ["0"] * 8}
        model["anchors"] = [deepcopy(model["players"][1]) for _ in range(2)]
        model["anchors"][1]["action"][1] = "1"
        model["anchors"][1]["update"][1] = "1"
        model["anchors"][1]["update"][3] = "1"
        out = self.checked(q)
        self.assertTrue(out["strict_obstruction"])
        self.assertEqual(out["baseline_reachable"], [0])
        self.assertEqual(out["open_history_conflicts"], [])
        self.assertEqual(out["open_cylinder_conflicts"], [])
        self.assertEqual(out["open_leak_starts"], [[], []])
        model["initial"] = ["0", "1"]
        out = self.checked(q)
        self.assertFalse(out["strict_obstruction"])
        self.assertEqual(out["anchor_checks"][1]["action_disagreement"], 1)

    def test_strict_row_and_control_failures(self):
        q = sample()
        # Reactive private state reads the treated action even at a fixed opponent action.
        q["model"]["anchors"][0]["update"] = ["0", "0", "1", "1"] * 2
        out = self.checked(q)
        self.assertEqual(out["anchor_checks"][0]["update_conflict"], [0, 2])
        self.assertEqual(out["control_conflicts"][1], [0, 1])
        q = sample("player_swap")["swapped"]
        del q["comparison"], q["goal"]
        q["anchors"].append(deepcopy(q["anchors"][0]))
        result = self.checked({"model": q, "word": []})
        self.assertEqual(result["common_conflict"], [0, 1])
        self.assertFalse(result["strict_obstruction"])

    def test_invalid_inputs(self):
        for word in ([[False, 0, 1]], [[0, 1, 0]], [[0, 0, 0]] * 9, [[0, 1]]):
            self.invalid({**sample(), "word": word})
        for key, val in [("actions", [3, 2]), ("treated", True), ("initial", ["0", "0"]),
                         ("initial", ["1/4294967296", "4294967295/4294967296"]),
                         ("world", ["1"] * 8), ("other", 0)]:
            q = sample()
            q["model"][key] = val
            self.invalid(q)
        for h in (True, 0, 9):
            self.invalid({**sample("player_swap"), "horizon": h}, "player_swap")

    def test_forgery(self):
        for name, path, value in [
            ("player_swap", ["matched_scores", 1, 1], "0"),
            ("player_swap", ["swapped_treated"], True),
            ("player_swap", ["adaptation_bound"], "0"),
            ("marked_history", ["strict_obstruction"], 0),
            ("marked_history", ["baseline_reachable"], [0]),
            ("marked_history", ["protocols", 1, "marked_prefix", 2], "1/4"),
            ("marked_history", ["protocols", 0, "mark_rows", 0, 1], "1/2"),
            ("marked_history", ["anchor_checks", 1, "update_disagreement"], None),
        ]:
            q = sample(name)
            result = multiagent.compute(name, q)
            ptr = result
            for key in path[:-1]:
                ptr = ptr[key]
            ptr[path[-1]] = value
            self.assertFalse(multiagent_check.verify(name, q, result))


if __name__ == "__main__":
    unittest.main()
