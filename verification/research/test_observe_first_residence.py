"""Physical residence under the provider's actual selected observation policy."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
for path in (ROOT, APP):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from permansson_app.engines.belief_tree import propose_belief_tree
from permansson_app.errors import AppError
from verification.research.composition.observe_first_residence import selected_residence_law

FIXTURE = APP / "permansson_app/data/examples/belief_tree.v1.json"


class ObserveFirstResidenceTests(unittest.TestCase):
    def setUp(self):
        self.request = json.loads(FIXTURE.read_text())
        self.receipt = propose_belief_tree(self.request)

    def law(self, d=1, m=1, targets=None):
        return selected_residence_law(self.request, self.receipt, deadline=d, duration=m,
                                      target_states=[["s", "healthy"]] if targets is None else targets)

    def test_actual_tree_time_zero_and_terminal(self):
        self.assertEqual(self.law(), {"retryable": "1/2", "first_entry": "1/2",
                                     "terminal_joint_law": ["55/64", "9/64"]})
        self.assertEqual(self.law(0, 2)["retryable"], "25/64")
        self.assertEqual(self.law(2, 0)["first_entry"], "31/32")
        self.assertEqual(self.law(targets=[])["retryable"], "0")
        self.assertEqual(self.law(targets=[["s", x] for x in ("healthy", "damaged")])
                         ["first_entry"], "1")

    def test_support_dependent_actions_and_strategic_update(self):
        source = ROOT / "apps/permansson/application-successor/tests/fixtures/belief_tree_dead_end.v1.json"
        self.request = json.loads(source.read_text())
        self.receipt = propose_belief_tree(self.request)
        self.assertEqual(self.law(targets=[["s0", "x0"]]),
                         {"retryable": "1", "first_entry": "1",
                          "terminal_joint_law": ["0", "1/2", "0", "1/2"]})

    def test_hidden_retry_after_failed_first_entry(self):
        self.request["horizon"] = 3
        for row in self.request["prior"]:
            row["mass"] = "1" if row["x"] == "healthy" else "0"
        for row in self.request["model"]["P"]:
            row["weights"] = {"healthy": "1/2", "damaged": "1/2"}
        for row in self.request["likelihoods"]:
            row["weights"] = {"green": "1", "red": "0", "unseen": "0"}
        self.receipt = propose_belief_tree(self.request)
        # First entry at zero must survive the next toss. Retry can also win
        # on a miss followed by two hits, under identical controller readouts.
        self.assertEqual(self.law(2, 1), {"retryable": "5/8", "first_entry": "1/2",
                                         "terminal_joint_law": ["1/2", "1/2"]})

    def test_subjects_and_selected_tree_are_checked(self):
        for d, m, targets in [(True, 1, []), (2, 1, []), (1, 1, [["s", "foreign"]]),
                              (1, 1, [["s", "healthy"]] * 2), (1, 1, ["s"])]:
            with self.subTest(d=d, m=m, targets=targets), self.assertRaises(AppError):
                self.law(d, m, targets)
        self.receipt = deepcopy(self.receipt)
        self.receipt["optimal_policy_tree"]["observations"][0]["selected_action"] = "foreign"
        with self.assertRaises(AppError):
            self.law()


if __name__ == "__main__":
    unittest.main()
