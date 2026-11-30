"""Independent exact arithmetic controls for the E-05 algebraic boundary.

These are new source-consistent fixtures, not recovered historical execution.
No Lean proof or application-profile widening is inferred from this file.
"""
from fractions import Fraction
import unittest


def dot(x, y):
    if len(x) != len(y) or not x:
        raise ValueError("equal nonempty vector dimensions required")
    return sum((a * b for a, b in zip(x, y)), Fraction(0))


def fixture(x, y, c):
    x, y = tuple(map(Fraction, x)), tuple(map(Fraction, y))
    c = Fraction(c)
    xx, yy, xy = dot(x, x), dot(y, y), dot(x, y)
    gap = xx * yy - xy * xy
    w = tuple(xx * b - xy * a for a, b in zip(x, y))
    # Independently multiply the explicit signed matrix, rather than evaluating
    # the theorem's right-hand side -c*gap**2 as the calculation.
    signed = tuple(tuple(c * (a * b - u * v)
                         for b, v in zip(x, y)) for a, u in zip(x, y))
    energy = quadratic(signed, w)
    return gap, w, dot(w, w), energy


def quadratic(matrix, w):
    return dot(w, tuple(dot(row, w) for row in matrix))


def background(y, w, coefficient):
    y = tuple(map(Fraction, y))
    coefficient = Fraction(coefficient)
    matrix = tuple(tuple(coefficient * a * b for b in y) for a in y)
    return quadratic(matrix, w)


class E05ExactBoundary(unittest.TestCase):
    def test_parallel_nonzero_zero_gap(self):
        self.assertEqual(fixture((1, 2), (2, 4), 2), (0, (0, 0), 0, 0))
        self.assertEqual(fixture((1, 2), (-2, -4), 2), (0, (0, 0), 0, 0))

    def test_zero_input_and_totalized_normalization_boundary(self):
        self.assertEqual(fixture((0, 0), (3, -1), 2), (0, (0, 0), 0, 0))
        self.assertEqual(fixture((1, 2), (0, 0), 2), (0, (0, 0), 0, 0))
        # Lean's totalized inverse and scalar multiplication, not a division by zero.
        _, w, norm_squared, _ = fixture((1, 2), (2, 4), 2)
        self.assertEqual(norm_squared, 0)
        totalized_inverse = Fraction(0)
        self.assertEqual(tuple(totalized_inverse * v for v in w), (0, 0))

    def test_positive_gap_and_explicit_matrix(self):
        gap, w, norm_squared, energy = fixture((1, 2), (3, -1), 2)
        self.assertEqual((gap, w, norm_squared, energy), (49, (14, -7), 245, -4802))
        self.assertEqual(dot((1, 2), w), 0)
        self.assertEqual(dot((3, -1), w), 49)
        self.assertEqual(energy / norm_squared, Fraction(-98, 5))

    def test_same_witness_three_background_thresholds(self):
        _, w, _, energy = fixture((1, 2), (3, -1), 2)
        self.assertEqual([background((3, -1), w, b) for b in (1, 2, 4)],
                         [2401, 4802, 9604])
        self.assertEqual([energy + background((3, -1), w, b) for b in (1, 2, 4)],
                         [-2401, 0, 4802])

    def test_fractional_fixture_and_dimension_rejection(self):
        self.assertEqual(fixture(("1/2", 0), (0, "1/3"), 2),
                         (Fraction(1, 36), (0, Fraction(1, 12)),
                          Fraction(1, 144), Fraction(-1, 648)))
        for x, y in (((), ()), ((1, 2), (1,))):
            with self.assertRaises(ValueError):
                fixture(x, y, 2)


if __name__ == "__main__":
    unittest.main()
