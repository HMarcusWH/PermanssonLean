"""Analytic neutral fixtures and receipt mutations for the candidate enclosure."""

from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction
import unittest

from permansson_app.ct_contract import PROFILE
from permansson_app.engines.ct_interval import produce
from permansson_app.receipts.ct_interval import receive_marginal, verify
from permansson_app.proof.ct_interval_emit import emit_endpoint


def request(kind="endpoint", **updates):
    data = dict(profile=PROFILE, quantity=kind, clock_rate="1", time="1", order=15, threshold="1/2")
    if kind in {"endpoint", "killed"}:
        data.update(kernel=[["0", "1"], ["1", "0"]], initial=["1", "0"])
        if kind == "killed":
            data["region"] = [True, False]
        else:
            data["score"] = ["1", "0"]
    else:
        data["baseline"] = {"initial_tv": "1/4", "tick_tv": "1/3"}
        if kind == "margin":
            data["intervention"] = {"initial_tv": "1/8", "tick_tv": "1/2"}
            data["reference_margin"] = "1"
    return {**data, **updates}


class TestUniformization(unittest.TestCase):
    def result(self, req):
        receipt = produce(req)
        self.assertTrue(verify(req, receipt))
        return tuple(map(Fraction, receipt["interval"]))

    def test_return_between_observations(self):
        with localcontext() as ctx:
            ctx.prec = 70
            values = ((1 + Decimal(-2).exp()) / 2, Decimal(-1).exp())
            for kind, expected in zip(("endpoint", "killed"), values):
                a, b = self.result(request(kind))
                self.assertLess(a, Fraction(expected))
                self.assertLess(Fraction(expected), b)
                self.assertLess(b - a, Fraction(1, 10**12))
            self.assertGreater(self.result(request())[0], self.result(request("killed"))[1])

    def test_time_zero_and_mask(self):
        for kind in ("endpoint", "killed"):
            self.assertEqual(self.result(request(kind, time="0")), (1, 1))
            self.assertEqual(self.result(request(kind, time="0", initial=["0", "1"])), (0, 0))

    def test_absent_surviving_mass(self):
        self.assertEqual(self.result(request("killed", initial=["0", "1"])), (0, 0))
        self.assertEqual(self.result(request("killed", region=[False, False])), (0, 0))
        self.assertEqual(self.result(request(score=["0", "0"])), (0, 0))

    def test_signed_score_and_tail(self):
        for scores in (["-2", "1"], ["2", "-1"]):
            req = {**request(), "quantity": "signed_endpoint", "score_bound": "2", "score": scores}
            a, b = self.result(req)
            with localcontext() as ctx:
                ctx.prec = 70
                p = (1 + Decimal(-2).exp()) / 2
                truth = Fraction(Decimal(scores[0]) * p + Decimal(scores[1]) * (1 - p))
                self.assertLess(a, truth)
                self.assertLess(truth, b)
            self.assertEqual(self.result({**req, "time": "0"}), (Fraction(scores[0]),) * 2)
        with self.assertRaises(ValueError):
            produce({**req, "score_bound": "1"})

    def test_literal_receiving_theorem(self):
        req = request(order=2)
        receipt = produce(req)
        source = emit_endpoint(req, receipt)
        self.assertIn(receipt["subject_sha256"], source)
        self.assertIn("expectation p (transition K", source)
        self.assertIn("finite_score_enclosure", source)
        self.assertNotIn("sorry", source)
        for other in (request(order=3), request("killed"), request(score=["0", "1"])):
            with self.assertRaises(ValueError):
                emit_endpoint(other, receipt)

    def test_receiving_subject(self):
        req = request()
        slot = {"request": req, "port": "R7.finite_marginal_interval.candidate.v1"}
        receipt = produce(req)
        self.assertEqual(receive_marginal(slot, receipt)["interval"], receipt["interval"])
        for other in ({"request": request(clock_rate="2")}, {"port": "R7.actual_path"},
                      {"request": request("killed")}, {"request": request("margin")}):
            with self.assertRaises(ValueError):
                receive_marginal({**slot, **other}, receipt)

    def test_scope_and_strict_threshold(self):
        req = request(order=0)
        self.assertEqual(produce(req)["strict_threshold_decision"], "UNRESOLVED")
        self.assertEqual(produce(request(time="0", threshold="1"))["strict_threshold_decision"], "PROVED_AT_MOST")
        self.assertEqual(produce(request())["strict_threshold_decision"], "PROVED_GREATER")

    def test_absorbing_and_asymmetric(self):
        for kind in ("endpoint", "killed"):
            a, b = self.result(request(kind, kernel=[["1", "0"], ["1/4", "3/4"]]))
            self.assertLessEqual(a, 1)
            self.assertEqual(b, 1)
            self.result(request(kind, kernel=[["3/4", "1/4"], ["2/3", "1/3"]], initial=["2/3", "1/3"]))

    def test_error_and_role_specific_margin(self):
        with localcontext() as ctx:
            ctx.prec = 70
            e0 = 1 - Decimal("0.75") * (-Decimal(1) / 3).exp()
            e1 = 1 - Decimal("0.875") * (-Decimal(1) / 2).exp()
            for kind, expected in (("error", e0), ("margin", 1 - e0 - e1)):
                a, b = self.result(request(kind))
                self.assertLessEqual(a, Fraction(expected))
                self.assertLessEqual(Fraction(expected), b)
        self.assertEqual(self.result(request("error", time="0")), (Fraction(1, 4),) * 2)
        self.assertEqual(self.result(request("error", baseline={"initial_tv": "0", "tick_tv": "0"})), (0, 0))

    def test_boundary_and_malformed_requests(self):
        for change in (
            dict(clock_rate="0"), dict(clock_rate="-1"), dict(time="-1"), dict(time="2", order=0),
            dict(time="100"), dict(score=["-1", "0"]), dict(order=True), dict(kernel=[["1", "1"]]),
            dict(kernel=[["1", "0"], ["1", "1/2"]]), dict(backend="external"), dict(time="2/2"),
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                produce(request(**change))

    def test_forgery_and_subject_rebinding(self):
        req = request()
        original = produce(req)
        for key in ("poisson_tail_upper", "score_tail_upper", "exp_negative", "unnormalized_score_partial"):
            edited = deepcopy(original)
            edited["details"][key] = "-1"
            self.assertFalse(verify(req, edited))
        for key, val in (("scope", "actual_common_clock_path"), ("interval", ["0", "0"]),
                         ("mode", "EXACT"), ("strict_threshold_decision", "UNRESOLVED")):
            self.assertFalse(verify(req, {**original, key: val}))
        for different in (request(clock_rate="2"), request("killed"), request(score=["0", "1"])):
            self.assertFalse(verify(different, original))


if __name__ == "__main__":
    unittest.main()
