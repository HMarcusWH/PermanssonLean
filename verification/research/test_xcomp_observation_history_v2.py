"""I09 discriminators for actual finite chronological and hidden-monitor laws."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
sys.path.insert(0, str(APP))
sys.path.insert(0, str(ROOT / "verification/research"))
from permansson_app.composition_v2.belief import normalized_request
from permansson_app.engines.belief_tree import parse_belief_tree
from permansson_app.errors import AppError
from permansson_app.federation.observation_history_v2 import (
    REQUEST, CHRONOLOGY, compute, verify, common_channel, independent_product)
from permansson_app.federation.typed_exchange_v2 import OBJECT
from test_composition_belief_feasibility_provider import fixture, request as fixture_request


def sample(raw=None):
    if raw is None:
        raw = json.loads((APP / "permansson_app/data/examples/belief_tree.v1.json").read_bytes())
    problem = parse_belief_tree(normalized_request(raw))
    monitor = ["not_seen", "seen"]
    target_world = problem.model.world[-1]
    return {"format": REQUEST, "belief": raw, "chronology": CHRONOLOGY,
            "monitor": {"role": "hidden_event_recording_only", "states": monitor, "accepting": ["seen"],
                        "initial": [{"s": s, "x": x, "monitor": "seen" if x == target_world else "not_seen"}
                                    for s, x in problem.states],
                        "updates": [{"monitor": m, "action": a, "s_next": s, "x_next": x,
                                     "next": "seen" if m == "seen" or x == target_world else "not_seen"}
                                    for m, a, (s, x) in product(monitor, problem.model.actions, problem.states)]}}


def counts(values, labels=("a", "b")):
    return {"format": OBJECT, "kind": "count_measure", "labels": list(labels),
            "atoms": [[a, str(n)] for a, n in zip(labels, values)], "unit": "mass", "time": "stage"}


class ObservationHistoryV2Tests(unittest.TestCase):
    def test_literal_path_normalization_hidden_monitor_and_terminal_law(self):
        request = sample()
        result = compute(request)
        self.assertTrue(verify(request, result))
        for invalid in (None, [], "", 0, False, {}):
            with self.subTest(receipt=invalid):
                self.assertFalse(verify(request, invalid))
        self.assertEqual(sum(Fraction(a["mass"]) for a in result["joint_atoms"]), 1)
        self.assertEqual(result["terminal_hidden_law"], ["55/64", "9/64"])
        self.assertEqual(result["attained_reward"], "55/64")
        self.assertEqual(sum(map(Fraction, result["terminal_monitor_law"])), 1)
        self.assertTrue(all(len(a["hidden"]) == result["horizon"] + 1 and
                            len(a["observations"]) == len(a["actions"]) == result["horizon"]
                            for a in result["joint_atoms"]))
        self.assertFalse(any(result["authority"].values()))

    def test_i09_d01_changed_observation_timing_fails(self):
        request = sample()
        evidence = compute(request)
        request["chronology"] = "action_then_transition_then_observe"
        with self.assertRaises(ValueError):
            compute(request)
        self.assertFalse(verify(request, evidence))

    def test_i09_d02_same_readout_does_not_erase_hidden_menu_or_monitor(self):
        request = sample()
        evidence = compute(request)
        positive = next(r for r in evidence["observation_cylinders"] if r["mass"] != "0")
        self.assertTrue(any(Fraction(x) > 0 for row in positive["posterior_hidden_monitor"] for x in row))
        changed = deepcopy(request)
        for row in changed["monitor"]["initial"]:
            row["monitor"] = "seen"
        other = compute(changed)
        self.assertEqual(other["terminal_hidden_law"], evidence["terminal_hidden_law"])
        self.assertNotEqual(other["terminal_monitor_law"], evidence["terminal_monitor_law"])
        self.assertFalse(verify(changed, evidence))
        absent = compute(sample(fixture_request(fixture(mixed=True, reward=0))))
        self.assertEqual(absent["policy_status"], "ABSENT")
        self.assertIsNone(absent["joint_atoms"])

    def test_i09_d03_hidden_or_future_read_cannot_enter_policy(self):
        request = sample()
        evidence = compute(request)
        request["belief"]["hidden_state_policy"] = {"future": "repair"}
        with self.assertRaises((ValueError, AppError)):
            compute(request)
        changed = deepcopy(evidence)
        changed["joint_atoms"][0]["actions"][0] = "future_selected_action"
        self.assertFalse(verify(sample(), changed))

    def test_i09_d04_null_default_is_not_a_posterior(self):
        request = sample()
        evidence = compute(request)
        null = next(r for r in evidence["observation_cylinders"] if r["mass"] == "0")
        self.assertIsNone(null["posterior_hidden"])
        self.assertIsNone(null["posterior_hidden_monitor"])
        self.assertEqual(null["null_status"], "UNDEFINED_NULL_ATOM")
        null["posterior_hidden"] = ["1", "0"]
        self.assertFalse(verify(request, evidence))

    def test_i09_d05_missing_labels_or_monitor_rows_are_not_zero_error(self):
        request = sample()
        request["belief"]["observations"].pop()
        with self.assertRaises((ValueError, AppError)):
            compute(request)
        request = sample()
        request["monitor"]["updates"].pop()
        with self.assertRaises(ValueError):
            compute(request)

    def test_i09_d06_absent_blind_value_is_none(self):
        request = sample(fixture_request(fixture(reveal=True, mixed=True)))
        evidence = compute(request)
        self.assertEqual(evidence["attained_reward"], "-1")
        self.assertIsNone(evidence["belief_evidence"]["result"]["blind"])
        self.assertIsNone(evidence["belief_evidence"]["result"]["gain"])
        evidence["belief_evidence"]["result"]["blind"] = "0"
        self.assertFalse(verify(request, evidence))

    def test_i09_d07_correct_optimum_does_not_validate_wrong_terminal_law(self):
        request = sample()
        evidence = compute(request)
        evidence["terminal_hidden_law"] = ["1", "0"]
        self.assertEqual(evidence["attained_reward"], "55/64")
        self.assertFalse(verify(request, evidence))

    def test_common_channel_requires_all_rows_and_product_bound_is_additive(self):
        channel = {"a": counts([1, 3]), "b": counts([2, 2])}
        result = common_channel(counts([1, 0]), counts([0, 9]), target=["a", "b"], rows=channel)
        self.assertEqual((result["input_tv"], result["output_tv"]), ("1", "1/4"))
        with self.assertRaises(ValueError):
            common_channel(counts([1, 0]), counts([0, 1]), target=["a", "b"], rows={"a": channel["a"]})
        result = independent_product(counts([1, 0]), counts([1, 0]), counts([0, 1]), counts([0, 1]))
        self.assertEqual(result["additive_bound"], "2")
        self.assertEqual(result["separate_unit_bound"], "1")
        self.assertEqual(result["dependent_history_application"], "NOT_ADMITTED")

    def test_crosswalk_is_exact_public_source_type_reference_only(self):
        catalog = json.loads((ROOT / "research/post_v201/compatibility/history_information_contract.v2.json").read_bytes())
        inventory = json.loads((ROOT / "research/post_v201/compatibility/source_inventory.v2.json").read_bytes())
        current = inventory["observed_current"]["HMarcusWH/FFBBP"]
        paths = {r["path"]: r["sha"] for r in current["inventory"]}
        self.assertEqual(len(catalog["entries"]), 13)
        for entry in catalog["entries"]:
            self.assertEqual(entry["source"]["commit"], current["commit"])
            self.assertEqual(entry["source"]["blob"], paths[entry["source"]["path"]])
            self.assertIsNone(entry["kernel_type"])
            self.assertIn("NOT_EXECUTED", entry["native_replay_status"])


if __name__ == "__main__":
    unittest.main()
