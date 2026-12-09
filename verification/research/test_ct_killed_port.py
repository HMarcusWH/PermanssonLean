"""Reproduce the retention event, the last-tick tail bound, and refused mismatches."""

import copy
from fractions import Fraction
import os
from pathlib import Path
import tempfile
import unittest

from verification.research.test_ct_interval_lean import run
from permansson_app.ct_contract import PROFILE
from permansson_app.engines.ct_interval import produce
from permansson_app.proof.ct_killed_emit import emit_killed


def example():
    return dict(profile=PROFILE, quantity="killed", clock_rate="2", time="1/2", order=2,
                threshold="1/2", kernel=[["1/2", "1/2"], ["1", "0"]], initial=["1", "0"],
                region=[True, False])


class KilledPathReceiving(unittest.TestCase):
    def test_tail_binding_and_point_start(self):
        request = example()
        receipt = produce(request)
        self.assertEqual(receipt["interval"], ["117/196", "121/180"])
        self.assertEqual(Fraction(receipt["details"]["score_tail_upper"]),
                         Fraction(receipt["details"]["poisson_tail_upper"]) / 4)
        self.assertIn("clockSkeletonLaw", emit_killed(request, receipt))
        forged = copy.deepcopy(receipt)
        forged["details"]["score_tail_upper"] = forged["details"]["poisson_tail_upper"]
        with self.assertRaisesRegex(ValueError, "replayed killed interval"):
            emit_killed(request, forged)
        with self.assertRaisesRegex(ValueError, "replayed killed interval"):
            emit_killed({**request, "region": [False, True]}, receipt)
        different_clock = {**request, "clock_rate": "1", "time": "1"}
        with self.assertRaisesRegex(ValueError, "replayed killed interval"):
            emit_killed(different_clock, receipt)
        mixture = {**request, "initial": ["1/2", "1/2"]}
        with self.assertRaisesRegex(ValueError, "point start"):
            emit_killed(mixture, produce(mixture))

    def test_actual_retention_enclosure_and_false_upper_bound(self):
        request = example()
        receipt = produce(request)
        source = emit_killed(request, receipt)
        zero = {**request, "time": "0", "order": 0, "region": [False, True]}
        zero_receipt = produce(zero)
        self.assertEqual(zero_receipt["interval"], ["0", "0"])
        zero_source = emit_killed(zero, zero_receipt)
        joined = source + "\n".join(line for line in zero_source.splitlines()
                                    if not line.startswith("import ")) + "\n"
        ns = "Killed_" + receipt["subject_sha256"]
        false_bound = (source + f"\nopen {ns}\n"
            "example : (clockSkeletonLaw (model w) (Measure.dirac start)).real "
            "{p | ∀ s ∈ Icc 0 (1/2 : ℝ), visibleAt r s p ∈ (↑Q : Set _)} ≤ 0 :=\n"
            f"  {ns}.killed_path_bound.2\n")
        endpoint = (source + f"\nopen {ns}\n"
            "example : (clockSkeletonLaw (model w) (Measure.dirac start)).real "
            "{p | visibleAt r (1/2 : ℝ) p ∈ (↑Q : Set _)} ≤ (121/180 : ℝ) :=\n"
            f"  {ns}.killed_path_bound.2\n")
        lean = os.environ.get("PERMANSSON_PAPER_LEAN") or os.environ.get("PERMANSSON_X1_LEAN")
        launch = [lean, "-j1"] if lean else ["lake", "env", "lean", "-j1"]
        with tempfile.TemporaryDirectory() as work:
            run(launch, Path(work), "KilledBoth", joined, True, ("killed_path_bound",))
            run(launch, Path(work), "WrongActualBound", false_bound, False)
            run(launch, Path(work), "WrongEndpointEvent", endpoint, False)
