"""Actual finite sampling laws distinguish conditional coverage from declarations."""
from fractions import Fraction
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.identification.coverage import count_mass


class CoverageCorrespondenceV2Tests(unittest.TestCase):
    def test_exclusion_probability_under_actual_binomial_marginal(self):
        for n in (1, 2, 5, 10):
            for p in (Fraction(), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
                alpha = Fraction(1, 10)
                threshold = alpha / (2 * (n + 1))
                atoms = [count_mass(n, k, p) for k in range(n + 1)]
                self.assertEqual(sum(atoms), 1)
                excluded = sum(a for a in atoms if a <= threshold)
                self.assertLessEqual(excluded, alpha / 2)

    def test_dependent_draws_violate_the_needed_atom_law(self):
        # Twenty identical copies of one fair bit have K=0 or K=20, each
        # with probability1/2. Their binomial count masses are2^-20.
        n, alpha = 20, Fraction(1, 10)
        threshold = alpha / (2 * (n + 1))
        claimed = {k: count_mass(n, k, Fraction(1, 2)) for k in (0, n)}
        actual = {0: Fraction(1, 2), n: Fraction(1, 2)}
        self.assertNotEqual(claimed, actual)
        exclusion = sum(mass for k, mass in actual.items() if claimed[k] <= threshold)
        self.assertEqual(exclusion, 1)
        self.assertGreater(exclusion, alpha)

    def test_count_law_theorem_keeps_all_premises(self):
        source = (ROOT / "PermanssonResearch/Identification/FiniteCoverage.lean").read_text()
        self.assertIn("(atomLaw : ∀ i", source)
        self.assertIn("(inBank : truth ∈ bank)", source)
        self.assertIn("(correct : structural truth)", source)
        self.assertIn("(covered : accept ω truth)", source)


if __name__ == "__main__":
    unittest.main()
