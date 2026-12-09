"""Semantic controls at the boundary between tick, endpoint and killed projections."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/"apps/permansson/application-successor/src"))
from permansson_app.engines.ct_interval import produce
from permansson_app.receipts.ct_interval import verify, receive_marginal
from permansson_app.ct_contract import PROFILE


def subject(K, **updates):
    return {"profile":PROFILE, "quantity":"endpoint", "clock_rate":"1", "time":"1",
            "order":18, "threshold":"1/2", "kernel":K, "initial":["1","0"],
            "score":["1","0"], **updates}


def checked(request):
    receipt = produce(request)
    if not verify(request, receipt):
        raise AssertionError("independent enclosure rejected the fixture")
    return tuple(map(Q, receipt["interval"]))


class ClockBoundaries(unittest.TestCase):
    def test_self_loop_ticks_are_not_state_jumps(self):
        req = subject([["1","0"],["0","1"]])
        lower, upper = checked(req)
        self.assertLessEqual(lower, 1)
        self.assertEqual(upper, 1)
        # One or more Poisson ticks at time one has strictly positive mass,
        # even though the same state is seen with probability one.
        self.assertLess(Q(produce(req)["details"]["exp_negative"][1]), 1)

    def test_invalid_dependence_of_kernel_on_arrival_times(self):
        req = subject([["1","0"],["0","1"]])
        for extra in ({"after_arrival_kernel":req["kernel"]}, {"clock_policy":"read_next_wait"},
                      {"clock_rate":["1","2"]}, {"backend":"floating_point"}):
            with self.subTest(extra=extra), self.assertRaises((ValueError,TypeError)):
                produce({**req, **extra})

    def test_invalid_dominating_rate(self):
        # Q has exit intensity 2 in both states. At lambda=1, I+Q/lambda
        # has a negative diagonal. The receiving primitive must reject it.
        with self.assertRaises(ValueError):
            produce(subject([["-1","2"],["2","-1"]]))
        checked(subject([["0","1"],["1","0"]], clock_rate="2"))

    def test_tiny_positive_leakage(self):
        p = Q(1,100000)
        req = subject([[str(1-p),str(p)],["1","0"]], quantity="killed", region=[True,False])
        del req["score"]
        lo, hi = checked(req)
        self.assertGreater(lo, Q(999,1000))
        self.assertLess(hi, 1)
        # Every repeated virtual tick multiplies surviving mass by (1-p);
        # the killed row is subprobability even with arbitrarily small leakage.
        closed_region = {**req, "kernel":[["1","0"],["1","0"]]}
        self.assertFalse(verify(closed_region, produce(req)))

    def test_finite_survival_used_as_infinite_invariance(self):
        req = subject([["1/2","1/2"],["0","1"]], quantity="killed", region=[True,False])
        del req["score"]
        lo, hi = checked(req)
        self.assertGreater(lo, 0)
        self.assertLess(hi, 1)
        receipt = produce(req)
        with self.assertRaises(ValueError):
            receive_marginal({"port":"R7.infinite_persistence", "request":req}, receipt)

    def test_unsampled_exit_is_not_a_renormalized_killed_row(self):
        kernel = [["0","1"],["1","0"]]
        endpoint = subject(kernel)
        killed = {**endpoint, "quantity":"killed", "region":[True,False]}
        del killed["score"]
        self.assertGreater(checked(endpoint)[0], checked(killed)[1])
        alter = {**killed, "kernel":[["1","0"],["1","0"]]}
        self.assertFalse(verify(alter, produce(killed)))
