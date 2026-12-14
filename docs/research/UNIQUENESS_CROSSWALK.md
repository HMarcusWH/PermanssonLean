# Which object is unique?

[Research chronology](README.md) · [Proof guide](../PROOF_GUIDE.md) · [Current integration](../UNIFIED_INTEGRATION.md) · [Verification lanes](../../verification/research/README.md)

| Object | Required inputs | Source declaration and consequence |
|---|---|---|
| Canonical discrete path law | Initial probability measure and typed model's induced transition kernel | [PermanssonLean/StrategicWorld/WellPosedness.lean](../../PermanssonLean/StrategicWorld/WellPosedness.lean), `pathLaw_existsUnique`. Matching initial and transition-pair laws determines the whole measure. |
| Observed occupation limit | The same empirical process and point of convergence under the same canonical path law, with almost-sure weak convergence and Hausdorff law topology | [MultipleLimit/FiniteObservedLimitUniqueness.lean](../../PermanssonResearch/MultipleLimit/FiniteObservedLimitUniqueness.lean), `exactGR_observedOccupationLimit_ae`. The finite random limit equals the specified deterministic exact-regime target almost surely under the stated assumptions. |
| Invariant distribution | An irreducible finite Markov kernel | [MultipleLimit/FiniteKernelInvariantUniqueness.lean](../../PermanssonResearch/MultipleLimit/FiniteKernelInvariantUniqueness.lean), `exists_unique_invariant_probability_irreducible`. Classes in a reducible model can have different stationary laws. [Perturbation/ContractiveOccupation.lean](../../PermanssonResearch/Perturbation/ContractiveOccupation.lean), `invariantLaw_wasserstein_le`, separately bounds the distance between two supplied invariant laws under a contractive perturbation. |
| Deterministic predictive quotient | Same readout and every marked transition label on a finite state representation | [HistorySemantics/FiniteRefinement.lean](../../PermanssonResearch/HistorySemantics/FiniteRefinement.lean), `stablePartition_coarsest`, `quotientFactor_surjective`, `quotientEquiv`. Every stable representation refines the coarsest relation, and equal kernels of representation maps yield isomorphic class types. |
| Strategic decomposition and intervention response | A baseline process and candidate typed factorizations | [PermanssonLean/Examples/ConstitutiveNoninvariance.lean](../../PermanssonLean/Examples/ConstitutiveNoninvariance.lean), `baseline_inducedKernel_eq` and `constitutive_noninvariance_under_baseline_equivalence`. Two baseline-equivalent models have different intervention responses. |
| Game equilibrium | A fixed strictly dominant binary game and exact equilibrium checks | [Games/RegretRegimeCounterexample.lean](../../PermanssonResearch/Games/RegretRegimeCounterexample.lean), `dominant_exact_unique` and `no_vanishing_regret_modulus`. A unique exact solution is compatible with an unbounded-horizon survival discontinuity under approximation. |

Paths beginning with a research module name in the table are relative to
`PermanssonResearch/`. Optional richness concerns the frozen descriptor under
admissible Dirac starts. Its positive-time and pathwise versions impose different
conditions. The *pathwise* limit of a fair reset chain may put mass on both
symbols with identical one-time marginals at every positive time. A stationary
mixture of absorbing classes may put mass on both symbols even though every
realized occupation limit is a point mass. Time zero accounts for a distinction
between different initial descriptors even when every forward state is the same.

The existing grounded uniform classifier and its positive margin are in
[PermanssonLean/Regime/GroundedUniformPermansson.lean](../../PermanssonLean/Regime/GroundedUniformPermansson.lean). Descriptor richness
alone supplies no intervention margin or grounded relevance.
