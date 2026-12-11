"""Independent scalar-exp receiving checks, with no claimed native execution."""
import copy
from fractions import Fraction
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))

from permansson_app.federation.exp_enclosure_v2 import (
    REQUEST, I128_MAX, I128_MIN, ExpCapacityError, ExpDomainError,
    check_receipt, expected_provider, reference_enclosure, verify_enclosure,
)


def request(lower="1", upper=None, terms=2, threshold=None):
    return {"format": REQUEST, "interval": [lower, lower if upper is None else upper],
            "terms": terms, "threshold": threshold}


class ExternalExpEnclosureTests(unittest.TestCase):
    def test_zero_is_exact_for_selected_term_extremes(self):
        for terms in (0, 64):
            r = request("0", terms=terms)
            self.assertEqual(reference_enclosure(r), (Fraction(1), Fraction(1)))
            receipt = verify_enclosure(r, ["1", "1"])
            self.assertTrue(check_receipt(r, receipt))

    def test_positive_taylor_has_exact_first_omitted_tail(self):
        # 1+1+1/2 = 5/2; (1/6)/(1-1/4) = 2/9.
        self.assertEqual(reference_enclosure(request()), (Fraction(5, 2), Fraction(49, 18)))
        self.assertTrue(check_receipt(request(), verify_enclosure(request(), ["5/2", "49/18"])))

    def test_negative_reciprocal_reverses_endpoints(self):
        r = request("-1")
        self.assertEqual(reference_enclosure(r), (Fraction(18, 49), Fraction(2, 5)))
        verify_enclosure(r, ["18/49", "2/5"])
        with self.assertRaises(ExpDomainError):
            verify_enclosure(r, ["2/5", "18/49"])
        with self.assertRaises(ExpDomainError):
            verify_enclosure(r, ["18/49", "5/2"])

    def test_monotone_interval_uses_both_input_endpoints(self):
        r = request("-1", "1")
        self.assertEqual(reference_enclosure(r), (Fraction(18, 49), Fraction(49, 18)))
        verify_enclosure(r, ["18/49", "49/18"])
        with self.assertRaises(ExpDomainError):
            verify_enclosure(r, ["5/2", "49/18"])

    def test_coarse_negative_branch_keeps_zero_lower(self):
        r = request("-127", terms=0, threshold="0")
        out = ["0", "1/" + str(1 << 126)]
        receipt = verify_enclosure(r, out)
        self.assertEqual(reference_enclosure(r), (Fraction(0), Fraction(1, 1 << 126)))
        self.assertFalse(receipt["strict_positive_lower"])
        self.assertEqual(receipt["threshold_relation"], "UNRESOLVED")

    def test_minimum_i128_uses_coarse_branch_before_negation(self):
        r = request(str(I128_MIN), terms=0)
        self.assertEqual(reference_enclosure(r), (Fraction(0), Fraction(1, 1 << 126)))

    def test_coarse_threshold_not_applied_at_minus_126(self):
        with self.assertRaises(ExpDomainError):
            reference_enclosure(request("-126", terms=0))
        verify_enclosure(request("-127", terms=0), ["0", "1/" + str(1 << 126)])

    def test_tail_ratio_must_be_strict(self):
        for value in ("2", "-2", "3"):
            with self.assertRaises(ExpDomainError):
                reference_enclosure(request(value, terms=0))
        self.assertEqual(reference_enclosure(request("3/2", terms=0)),
                         (Fraction(1), Fraction(7)))

    def test_wrong_truncation_or_tail_result_rejected(self):
        # The n=1 source bracket is [2, 11/4], not the n=2 bracket.
        verify_enclosure(request(terms=1), ["2", "11/4"])
        with self.assertRaises(ExpDomainError):
            verify_enclosure(request(terms=2), ["2", "11/4"])
        with self.assertRaises(ExpDomainError):
            verify_enclosure(request(), ["5/2", "8/3"])

    def test_threshold_straddling_remains_unresolved(self):
        r = request(threshold="27/10")
        self.assertEqual(verify_enclosure(r, ["5/2", "49/18"])["threshold_relation"],
                         "UNRESOLVED")

    def test_threshold_equality_is_not_strict(self):
        for threshold in ("5/2", "49/18"):
            r = request(threshold=threshold)
            self.assertEqual(verify_enclosure(r, ["5/2", "49/18"])["threshold_relation"],
                             "UNRESOLVED")
        self.assertEqual(verify_enclosure(request("0", threshold="1"), ["1", "1"])
                         ["threshold_relation"], "UNRESOLVED")

    def test_strict_thresholds_use_directed_endpoints(self):
        self.assertEqual(verify_enclosure(request(threshold="2"), ["5/2", "49/18"])
                         ["threshold_relation"], "STRICTLY_ABOVE")
        self.assertEqual(verify_enclosure(request(threshold="3"), ["5/2", "49/18"])
                         ["threshold_relation"], "STRICTLY_BELOW")

    def test_unrepresentable_final_bracket_is_capacity_failure(self):
        with self.assertRaises(ExpCapacityError):
            reference_enclosure(request("1", terms=64))
        with self.assertRaises(ExpCapacityError):
            verify_enclosure(request(), ["5/2", str(I128_MAX + 1)])

    def test_native_error_is_not_an_enclosure(self):
        for supplied in (None, {"status": "overflow"}, {"status": "timeout"}, ["0", "0"]):
            with self.assertRaises(ExpDomainError):
                verify_enclosure(request(), supplied)

    def test_reduced_rational_wire_and_i128_bounds(self):
        for text in ("01", "+1", "-0", "2/2", "1/0", "1.0", " 1", "1/01"):
            with self.assertRaises(ExpDomainError):
                reference_enclosure(request(text))
        for text in (str(I128_MAX + 1), str(I128_MIN - 1), "1/" + str(I128_MAX + 1)):
            with self.assertRaises(ExpCapacityError):
                reference_enclosure(request(text))

    def test_bool_and_noninteger_terms_are_rejected(self):
        for terms in (True, False, 2.0, "2", -1, 65):
            with self.assertRaises(ExpDomainError):
                reference_enclosure(request(terms=terms))

    def test_reversed_input_and_unexpected_schema_keys(self):
        with self.assertRaises(ExpDomainError):
            reference_enclosure(request("1", "-1"))
        r = request()
        r["native_execution"] = "PASSED"
        with self.assertRaises(ExpDomainError):
            reference_enclosure(r)
        r = request()
        del r["threshold"]
        with self.assertRaises(ExpDomainError):
            reference_enclosure(r)

    def test_numeric_wire_values_are_not_rational_strings(self):
        for value in (1, True, 1.0, None):
            r = request()
            r["interval"][0] = value
            with self.assertRaises(ExpDomainError):
                reference_enclosure(r)

    def test_receipt_rejects_source_or_authority_promotion(self):
        r = request()
        good = verify_enclosure(r, ["5/2", "49/18"])
        for section, field, value in (
            ("expected_provider", "package", "riemann-encabulator-2"),
            ("expected_provider", "commit", "0" * 40),
            ("authority", "native_execution", "PASSED"),
            ("authority", "lean_status", "COMPILED"),
            ("authority", "production_qualified", True),
        ):
            forged = copy.deepcopy(good)
            forged[section][field] = value
            self.assertFalse(check_receipt(r, forged))
        forged = copy.deepcopy(good)
        forged["strict_positive_lower"] = 1
        self.assertFalse(check_receipt(r, forged))

    def test_receipt_rejects_request_substitution(self):
        good = verify_enclosure(request(), ["5/2", "49/18"])
        self.assertFalse(check_receipt(request("2"), good))
        self.assertFalse(check_receipt(request(threshold="0"), good))

    def test_profile_is_validated_real_and_fresh(self):
        pin = expected_provider()
        self.assertEqual(pin["package"], "riemann-encabulator-2-validated-real")
        self.assertEqual(pin["rust_library"], "riemann_encabulator_validated_real")
        self.assertIn("profiles/validated-real/src/elementary.rs", pin["source_blobs"])
        pin["source_blobs"].clear()
        self.assertTrue(expected_provider()["source_blobs"])

    def test_numeric_acceptance_does_not_claim_provider_or_process_proof(self):
        receipt = verify_enclosure(request(), ["5/2", "49/18"])
        self.assertEqual(receipt["authority"], {
            "numeric_status": "VERIFIED_EXACT_RATIONAL_ENCLOSURE",
            "native_execution": "NOT_OBSERVED",
            "source_authentication": "NOT_ESTABLISHED",
            "lean_status": "NOT_EXECUTED",
            "production_qualified": False,
        })
        self.assertEqual(receipt["scope"], "SCALAR_EXP_ONLY_NO_PROCESS_OR_POISSON_LAW_CLAIM")
        self.assertFalse(check_receipt(request(), {"format": receipt["format"]}))


if __name__ == "__main__":
    unittest.main()
