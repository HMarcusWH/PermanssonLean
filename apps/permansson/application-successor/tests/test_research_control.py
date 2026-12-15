"""Public control operations, numerical boundaries and forged certificates."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
import unittest

from permansson_app.errors import AppError
from permansson_app.finite_world import parse_finite_world, induced_kernel
from permansson_app.research.control import EXAMPLES, OPERATIONS, compute
from permansson_app.research.control_check import verify


def subject(name, **changes):
    return dict(deepcopy(EXAMPLES[name]), **changes)


def event(kind, target, dwell, danger=None):
    return {"kind": kind, "target": target, "dwell": dwell, "danger": danger or []}


def schedule(*rows):
    return {"kind": "schedule", "rows": list(rows)}


class ControlTest(unittest.TestCase):
    def checked(self, name, **changes):
        request = subject(name, **changes)
        before = deepcopy(request)
        result = compute(name, request)
        self.assertTrue(verify(name, request, result))
        self.assertEqual(request, before)
        self.assertFalse(verify(name, request, dict(result, unknown=None)))
        return result

    def rejected(self, name, **changes):
        request = subject(name, **changes)
        with self.assertRaises((ValueError, AppError)):
            compute(name, request)
        self.assertFalse(verify(name, request, {}))

    def test_examples(self):
        self.assertEqual(set(OPERATIONS), set(EXAMPLES))
        for name in EXAMPLES:
            with self.subTest(operation=name):
                self.checked(name)
                self.rejected(name, extra=0)
                self.assertFalse(verify(name, EXAMPLES[name], []))

    def test_matrix_lift(self):
        raw = self.checked("matrix_lift")
        self.assertEqual(induced_kernel(parse_finite_world(raw))[0], (Fraction(1,3), Fraction(2,3)))
        # Attack a world row even on an action with zero probability.
        raw["P"][-1]["weights"] = {"y0": "1", "y1": "0"}
        self.assertFalse(verify("matrix_lift", EXAMPLES["matrix_lift"], raw))
        self.rejected("matrix_lift", kernel=[["1/2"]])
        self.rejected("matrix_lift", kernel=[["2/2"]])
        self.rejected("matrix_lift", kernel=[["1"]] * 7)

    def test_infinite_safety(self):
        result = self.checked("infinite_safety")
        self.assertEqual(result["values"], ["2/3", "1", "0"])
        self.assertEqual(result["policy"][0], 1)
        result["policy"][0] = True
        self.assertFalse(verify("infinite_safety", EXAMPLES["infinite_safety"], result))
        self.assertEqual(self.checked("infinite_safety", safe=[])["value"], "0")
        self.assertEqual(self.checked("infinite_safety", safe=[0,1,2])["value"], "1")

    def test_smaller_fixed_point_rejected(self):
        s = subject("infinite_safety", rows=[[["1"]]], start=["1"], safe=[0])
        forged = {"values": ["1/2"], "value": "1/2", "policy": [0], "core": []}
        self.assertFalse(verify("infinite_safety", s, forged))

    def test_tiny_leak(self):
        r = self.checked("infinite_safety", rows=[[["999999/1000000","1/1000000"]], [["1","0"]]],
                         start=["1","0"], safe=[0])
        self.assertEqual(r["values"], ["0", "0"])
        self.rejected("infinite_safety", safe=[True])
        self.rejected("infinite_safety", rows=[[None]], start=["1"], safe=[0])

    def test_monitor_rolling_and_tamper(self):
        r = self.checked("monitor_control")
        self.assertEqual(r["values"], ["2","0"])
        self.assertEqual(r["policy"][0][0], [1,0])
        r["policy"][1][1][1] = 1  # unreachable, still requires a legal witness
        self.assertFalse(verify("monitor_control", EXAMPLES["monitor_control"], r))
        obj = deepcopy(EXAMPLES["monitor_control"]["objective"])
        obj["updates"][1][0][1][1][0] = False
        self.rejected("monitor_control", objective=obj)

    def test_terminal_tie_residence_differs(self):
        r = self.checked("history_control")
        self.assertEqual(r["selected"]["states"][-1], r["supplied"]["states"][-1])
        self.assertEqual((r["selected"]["value"], r["supplied"]["value"]), ("1", "1/3"))
        self.assertEqual(r["regret"], "2/3")
        r["supplied"]["continuations"][1]["value"] = "0"
        self.assertFalse(verify("history_control", EXAMPLES["history_control"], r))

    def test_one_interrupted_start(self):
        leave = [["0","1"], ["1","0"]]
        stay = [["1","0"], ["1","0"]]
        for kind, prob in [("retryable", "1"), ("first_entry", "0")]:
            r = self.checked("history_control", horizon=3, policy=schedule(leave, stay, stay),
                             objective=event(kind, [0], 1))
            self.assertEqual(r["supplied"]["value"], prob)

    def test_actions_remembered_after_identical_states(self):
        r = self.checked("history_control",
                         rows=[[["1","0"],["1","0"]],[["0","1"],None]],
                         objective=event("hit", [0], 0),
                         policy={"kind":"history", "choices":[
                             {"history":[0], "weights":["1/3","2/3"]},
                             {"history":[0,0,0], "weights":["0","1"]},
                             {"history":[0,1,0], "weights":["1","0"]}]})
        self.assertEqual(r["supplied"]["controls"][1][0], ["2/3", "1/3"])

    def test_danger_timing(self):
        leave = [["0","1"], ["1","0"]]
        for kind, goal, danger, value in [("hit",[0],[1],"1"), ("avoid",[0,1],[1],"1"),
                                           ("avoid",[1],[1],"0"), ("hit",[1],[0],"0")]:
            r = self.checked("history_control", horizon=1, policy=schedule(leave),
                             objective=event(kind, goal, 0, danger))["supplied"]
            self.assertEqual(r["value"], value)
            self.assertEqual(r["ever_danger"], "1")
        self.rejected("history_control", objective=event("hit",[1],0,[1]))

    def test_zero_horizon_and_signed_terminal(self):
        obj = {"kind": "custom", "initial":[0,0], "reward":[["-5"],["1"]], "updates":[]}
        r = self.checked("history_control", policy=schedule(), objective=obj, horizon=0)
        self.assertEqual(r["supplied"]["value"], "-5")
        self.assertEqual(r["policy"], [])
        self.assertEqual(self.checked("monitor_control", objective=event("hit",[0],0),
                                      horizon=0)["selected"]["value"], "1")
        self.rejected("monitor_control", horizon=True)

    def test_reject_incomplete_or_illegal_choices(self):
        choice = deepcopy(EXAMPLES["history_control"]["policy"])
        choice["choices"].pop()
        self.rejected("history_control", policy=choice)
        choice["choices"].append({"history":[0,1,1],"weights":["0","1"]})
        self.rejected("history_control", policy=choice)
        choice["choices"][-1] = {"history":[1],"weights":["1","0"]}
        self.rejected("history_control", policy=choice)
        bad = [["1","0"],["0","1"]]
        self.rejected("history_control", policy=schedule(bad,bad))

    def test_history_budget(self):
        row = [["1/2","1/2"]] * 2
        self.rejected("history_control", rows=[row,row], policy=schedule(*([row]*8)), horizon=8)

    def test_eligibility_all_starts_and_class_bounds(self):
        r = self.checked("eligible_menu")
        self.assertEqual(r["eligible"], [1])
        self.assertEqual(r["members"][0]["failed_starts"], [0])
        self.assertEqual(r["members"][1]["stopping_bounds"][-1], ["0","3/8"])
        self.assertEqual(r["members"][1]["mixture"], "0")
        r["members"][1]["class_weights"][0][1] = "0"
        self.assertFalse(verify("eligible_menu", EXAMPLES["eligible_menu"], r))

    def test_mixed_class_and_ineligibility_do_not_imply_zero_margin(self):
        r = self.checked("eligible_menu", baseline=[["0","1"],["1","0"]],
                         members=[[["1","0"],["1","0"]]], comparison=[0,1],
                         descriptor=[True,False], start=["1","0"])
        self.assertEqual(r["baseline"]["event"], ["0","0"])
        self.assertEqual(r["members"][0]["margin"], "1")
        self.assertEqual(r["eligible_maximizers"], [])
        self.assertEqual(r["maximizers"], [0])
        self.assertEqual(self.checked("eligible_menu", target_true="1/2")["eligible"], [])

    def test_phase_gap(self):
        r = self.checked("phase_blind")
        self.assertEqual(len(r["blind_indices"]), 4)
        self.assertEqual((r["full"]["value"],r["blind"]["value"],r["gap"]), ("1","5/6","1/6"))
        r["policies"][0]["classes"][0]["law"][0] = "1/2"
        self.assertFalse(verify("phase_blind", EXAMPLES["phase_blind"], r))

    def test_phase_absent_or_equal_and_classwise_expectation(self):
        s = dict(rows=[[["1","0"], None], [None, ["0","1"]]], descriptor=[True, False],
                 start=["1/2","1/2"])
        r = self.checked("phase_blind", keys=[0,0], **s)
        self.assertIsNone(r["blind"])
        self.assertIsNone(r["gap"])
        self.assertEqual(r["full"]["value"], "1/2")
        self.assertEqual(self.checked("phase_blind", keys=[0,1], **s)["gap"], "0")

    def test_unattained_supremum(self):
        r = self.checked("countable_control")
        self.assertFalse(r["attained"])
        self.assertEqual((r["listed_value"], r["upper"]), ("1/2", "1"))
        self.assertEqual(r["supremum_decision"], "above")
        self.assertEqual(r["above_witness"], {"policy":[[1,0]], "tail_index":"3", "value":"9/10"})
        r["attained"] = 0
        self.assertFalse(verify("countable_control", EXAMPLES["countable_control"], r))
        self.assertEqual(self.checked("countable_control", threshold="1")["supremum_decision"], "at_most")
        self.assertTrue(self.checked("countable_control", start=["0","1"])["attained"])
        self.assertTrue(self.checked("countable_control", horizon=0)["attained"])

    def test_strict_witness_multiple_steps(self):
        r = self.checked("countable_control", horizon=3, threshold="99/100")
        self.assertGreater(Fraction(r["above_witness"]["value"]), Fraction(99,100))
        r["above_witness"]["tail_index"] = "0"
        self.assertFalse(verify("countable_control", subject("countable_control", horizon=3,
                                                           threshold="99/100"), r))

    def test_tv_tail_bounds(self):
        tail = {"kind":"tv_cover", "radius":["1/4","0"]}
        r = self.checked("countable_control", tail=tail, threshold="1/2")
        self.assertEqual((r["upper"], r["supremum_decision"]), ("3/4", "unresolved"))
        self.assertIsNone(r["attained"])
        self.assertEqual(self.checked("countable_control", tail=tail)["supremum_decision"], "at_most")
        self.assertEqual(self.checked("countable_control", tail=tail, horizon=2)["upper"], "15/16")
        self.rejected("countable_control", tail={"kind":"tv_cover", "radius":["2","0"]})

    def test_patch_eligibility(self):
        r = self.checked("patch_regroup")
        self.assertEqual(r["missing_lower"], [[], [1,2]])
        self.assertEqual(r["contrasts"][0]["conditional"], ["1","0"])
        self.assertEqual(r["contrasts"][0]["interaction"], [["1","-1"],["0","1"]])
        r["coarse"]["minimal"] = []
        self.assertFalse(verify("patch_regroup", EXAMPLES["patch_regroup"], r))
        self.rejected("patch_regroup", fine=[[],[0],[1]])
        self.assertEqual(self.checked("patch_regroup", fine=[[],[0],[1]], coarse=[[]])["contrasts"], [])
        self.assertEqual(self.checked("patch_regroup", fine=[[],[0,1]])["contrasts"], [])

    def test_minimality_lost_and_third_order_effect(self):
        r = self.checked("patch_regroup", comparison=[0], horizon=1,
                         scores=[["0","1","1"]])
        self.assertEqual(r["fine"]["minimal"], [1])
        self.assertEqual(r["coarse"]["minimal"], [1])
        self.assertEqual(r["lifts"][1], 3)
        patches = [[{"state":i, "row":[str(int(j == i+1)) for j in range(4)]}] for i in range(3)]
        blocks = [list(c) for k in range(4) for c in combinations(range(3), k)]
        r = self.checked("patch_regroup", baseline=[[str(int(i == j)) for i in range(4)]
                         for j in range(4)], patches=patches, groups=[0,0,0], fine=blocks,
                         comparison=[0], scores=[["0","0","0","1"]], horizon=3)
        self.assertEqual(r["higher"], [{"block":7,"interaction":[["1"]]}])
