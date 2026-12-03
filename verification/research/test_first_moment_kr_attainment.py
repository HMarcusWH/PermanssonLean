"""Independent exact series and transport arithmetic; not compiler evidence."""
from fractions import Fraction as F
import json
from pathlib import Path
import unittest

FIXTURE = Path(__file__).with_name("first_moment_kr_fixture.json")


def mass(n):
    return F(1, 2)**(n+1)


def prefix_mass(n):
    return sum((mass(k) for k in range(n)), F(0))


def prefix_moment(n):
    return sum((k*mass(k) for k in range(n)), F(0))


def clipped_value(n):
    return prefix_moment(n) + n*(1-prefix_mass(n))


class FirstMomentKRArithmetic(unittest.TestCase):
    def setUp(self):
        self.subject = json.loads(FIXTURE.read_text(encoding="utf-8"))

    def test_literal_subject(self):
        self.assertEqual(self.subject, {
            "format": "Permansson.M08.GeometricKRFixture.v1", "carrier": "Nat",
            "source": 0, "parameter": "1/2", "target_mass": "p*(1-p)^n",
            "potential": "-n", "coupling": "n -> (0,n)", "expected_w1": "1",
            "heavy_point": "2^n", "max_prefix": 64,
        })

    def test_probability_and_first_moment_tails(self):
        for n in range(65):
            self.assertEqual(prefix_mass(n), 1-F(1,2)**n)
            self.assertEqual(prefix_moment(n), 1-(n+1)*F(1,2)**n)
            self.assertGreater(mass(n), 0)

    def test_actual_graph_orientation_and_slack(self):
        for n in range(65):
            cost = n
            signed_difference = 0-(-n)
            self.assertEqual(cost-signed_difference, 0)
            self.assertEqual(cost-(0-n), 2*n)
            self.assertEqual(cost*mass(n), signed_difference*mass(n))
        self.assertEqual(F(self.subject["expected_w1"]), 1)

    def test_clips_strict_and_exact_tail(self):
        for n in range(65):
            self.assertEqual(clipped_value(n), 1-F(1,2)**n)
            self.assertLess(clipped_value(n), 1)
            self.assertEqual(clipped_value(n+1)-clipped_value(n), mass(n))

    def test_bounded_attainment_obstruction(self):
        for bound in (F(0), F(1,7), F(1), F(3,2), F(1000)):
            n = int(2*bound)+1
            self.assertGreater(n, 2*bound)
            self.assertGreater(mass(n), 0)
            # Saturation at (0,n) would require f(0)-f(n)=n,
            # impossible for any potential uniformly bounded by bound.
            self.assertLess(2*bound, n)

    def test_quantization_error_uniform_for_exact_linear_tests(self):
        for n in range(33):
            error = F(1,2)**n
            for j in range(-16,17):
                slope = F(j,16)
                actual = -slope
                quantized = -slope*clipped_value(n)
                self.assertLessEqual(abs(actual-quantized), error)
                self.assertEqual(abs(actual-quantized), abs(slope)*error)

    def test_exponential_pushforward_has_divergent_moment(self):
        for n in range(65):
            self.assertEqual(2**n*mass(n), F(1,2))
            self.assertEqual(sum((2**k*mass(k) for k in range(n)), F(0)), F(n,2))

    def test_equal_law_and_nonunique_normalization(self):
        for n in range(65):
            self.assertEqual((-n)-(-n), 0)
            self.assertEqual(n-n, 0)
        self.assertNotEqual(-1, 1)


if __name__ == "__main__":
    unittest.main()
