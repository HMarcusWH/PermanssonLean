"""Cross-check the path enumerator with an independent hidden-clock flow."""

from itertools import combinations, product
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor"
sys.path.insert(0, str(APP / "src"))

from permansson_app.engines.belief_tree import propose_belief_tree
from verification.research.composition.observe_first_residence import selected_residence_law
from verification.research.composition.residence_flow import checked_residence_flow

BELIEF = APP / "src/permansson_app/data/examples/belief_tree.v1.json"


class ResidenceFlowTests(unittest.TestCase):
    def test_all_target_sets_and_deadlines(self):
        for path in (BELIEF, APP / "tests/fixtures/belief_tree_dead_end.v1.json"):
            request = json.loads(path.read_bytes())
            receipt = propose_belief_tree(request)
            joint = [list(pair) for pair in product(request["model"]["states"]["strategic"],
                                                    request["model"]["states"]["world"])]
            for size in range(len(joint) + 1):
                for targets in combinations(joint, size):
                    for deadline in range(request["horizon"] + 1):
                        with self.subTest(fixture=path.name, target=targets, deadline=deadline):
                            event = dict(target_states=list(targets), deadline=deadline,
                                         duration=request["horizon"] - deadline)
                            actual = checked_residence_flow(request, receipt, **event)
                            self.assertEqual(actual, selected_residence_law(request, receipt, **event))

    def test_failed_initial_entry_allows_later_retry(self):
        request = json.loads(BELIEF.read_bytes())
        request["horizon"] = 3
        for row in request["prior"]:
            row["mass"] = "1" if row["x"] == "healthy" else "0"
        for row in request["model"]["P"]:
            row["weights"] = {"healthy": "1/2", "damaged": "1/2"}
        for row in request["likelihoods"]:
            row["weights"] = {"green": "1", "red": "0", "unseen": "0"}
        receipt = propose_belief_tree(request)
        event = dict(target_states=[["s", "healthy"]], deadline=2, duration=1)
        self.assertEqual(checked_residence_flow(request, receipt, **event),
                         {"first_entry": "1/2", "retryable": "5/8", "terminal_joint_law": ["1/2", "1/2"]})
