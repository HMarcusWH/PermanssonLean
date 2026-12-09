import unittest

from history_lean_probe import verify, reject


class RichnessProofs(unittest.TestCase):
    def test_point_start_limit_and_transport(self):
        ns = "PermanssonResearch.Nontriviality."
        verify(self, [ns+"PersistentRichness",ns+"RichnessTransport", ns+"Countermodels"],
               [ns+n for n in ("forward_nondegenerate","uniform_forward","forward_transport",
                               "persistent_mass_feasible","persistent_nondegenerate",
                               "approximate_scores_separate","persistent_transport",
                               "Countermodels.absorbingMean_rich","Countermodels.absorbing_path_not_rich")])


    def test_scoped_uniqueness_crosswalk_providers(self):
        verify(self, [
            "PermanssonLean.StrategicWorld.WellPosedness",
            "PermanssonLean.Examples.ConstitutiveNoninvariance",
            "PermanssonResearch.MultipleLimit.FiniteKernelInvariantUniqueness",
            "PermanssonResearch.MultipleLimit.FiniteObservedLimitUniqueness",
            "PermanssonResearch.Games.RegretRegimeCounterexample",
            "PermanssonResearch.HistorySemantics.FiniteRefinement",
        ], [
            "PermanssonLean.StrategicWorldModel.pathLaw_existsUnique",
            "PermanssonLean.Section7ConstitutiveNoninvariance.constitutive_noninvariance_under_baseline_equivalence",
            "PermanssonResearch.MultipleLimit.FiniteKernelInvariantUniqueness.exists_unique_invariant_probability_irreducible",
            "PermanssonResearch.MultipleLimit.FiniteObservedLimitUniqueness.exactGR_observedOccupationLimit_ae",
            "PermanssonResearch.ApproxEquilibrium.Examples.dominant_exact_unique",
            "PermanssonResearch.ApproxEquilibrium.Examples.no_vanishing_regret_modulus",
            "PermanssonResearch.HistorySemantics.stablePartition_coarsest",
        ])

    def test_mean_richness_cannot_certify_absorbing_path(self):
        reject(self, """import PermanssonResearch.Nontriviality.Countermodels
open MeasureTheory PermanssonResearch.Nontriviality PermanssonResearch.Nontriviality.Countermodels
open scoped ENNReal
example : PersistentDescriptorRichness (diracProba (0:ℝ)) ({0}:Set ℝ) {1} 1 (2:ℝ≥0∞)⁻¹ := by
  exact absorbingMean_rich
""")
