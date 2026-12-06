# Immediate proof routes — R4c, R5, R6

All paths below refer to the current pinned source or the separately qualified #147 candidate. This is a technical reading and proposed composition plan, not an implemented theorem or an empirical claim.

## R4c — the actual approximate quotient interface

Source inspection:

* `PermanssonResearch/Quotient/ApproxPrefix.lean`, blob 7247a08f724e3079e7c4472263e193cd4b598e17, lines 66, 189, 219: HasQuotientDefect quantifies the event-total-variation defect of the pushed-forward actual fine row against the coarse row at every fine state. The actual canonical projected-prefix law has the linear bound min(1,Tη). ApproxKernelIntertwines adds type-respecting compression.
* `PermanssonResearch/Quotient/GeometricQuotient.lean`, blob 890b67c869b584f932e55ff52a910fe4e84c9605, lines 63, 85: projectedCommonKernel_mass establishes the common-mass lower bound and approxQuotient_prefix_tv_le_geometric transports the whole finite prefix. It uses a fine-space subkernel with projected domination; it does not assume the projected fine process is Markov.
* `PermanssonResearch/Quotient/GeometricMargin.lean`, blob 68ba3bb1650f9a4ef1e63bd531740a6a41cbf585, lines 23, 39, 59, 85: geometricQuotient_value_dist_le, geometricQuotient_effect_abs_le and geometricQuotient_margin_abs_le require the actual typed map, TVLipschitzPrefixProperty, matched admissible interventions, distinct role bounds and exact image of the comparison domain. geometricQuotient_uniformPR_pair separately requires independently established exact-GR certificates and the margin gap.
* `PermanssonResearch/Quotient/ApproxAdversaries.lean`, blob 41397e43bd530d0ea0e2e6bf0ad2e352a71acd08, line 101: small_defect_does_not_preserve_invariance. Small positive defect is insufficient to infer exact invariance.
* `PermanssonResearch/Composition/CoarseCQ1Binding.lean`, candidate blob 2565dace2d224ee3338f7dfa8ad7799b65fe2841, lines 94, 112, 199: RealizedPairCQ1, RealizedPairCorrespondence, coarse_cq1_after_pipeline. These give actual finite realized-model certificates with the checked exact quotient and separately admissible explicit coarse sources. R4b is not a generic primitive intertwining theorem.

For normalized finite prefix indicators, the geometric budget is E(T,d)=1−(1−d)^T. With separate baseline and intervention projected-row defects d₀,dⱼ, the applicable margin bound on the same full comparison image is E(T,d₀)+E(T,dⱼ) (or the declared TV-Lipschitz constant times that sum). This is a bound, not an assertion of the actual attained difference or of sharpness. Initial-law mismatch must be accounted for where present. At T=0 with matched starts there is no transition contribution.

### Integration boundary

**Do not demand R4a's FourLumpable condition from a positive-defect input.** Use R1–R3 actual fine-provider bindings and the same typed geometry/property/comparison semantics. Independently validate the supplied coarse model and its labeled interventions. Compute all relevant projected-row errors; do not infer coarse held-fixed primitives from an identical induced matrix. Use the existing approximate path/margin theorem at its actual hypotheses, or a separately proved finite specialization. Preserve any inherited R3 fine-to-approximate errors as different links in the composition chain. Do not count the same error twice. Check the exact zero-defect case against R4a and R4b, and retain the independently validated finite-certificate/nontriviality gate if actual coarse CQ-1 is asserted. Do not promote finite survival or a positive finite margin into exact GR/PR.

### Proposed verification scope

Neutral finite models only: genuinely nonzero defect; zero-defect specialization; a zero-time check; invalid property descent and dropped comparison image; independently invalid coarse source/intervention; separate role budgets and failure to preserve exact invariance. Actual coarse margin evaluation remains distinct from the transported lower bound. Review the existing six-to-three and four-to-two comparison-domain fixtures without claiming that a singleton image supports a coarse constitutive certificate.

## R5 — finite belief, history and monitor semantics

Existing providers: ApplicationBridge/BeliefTreeReceipt.lean, ReverseSolver/BeliefKernel.lean, BeliefFilter.lean, BeliefChronology.lean, BeliefMonitor.lean, FirstEntryMonitor.lean and MonitorHistoryBridge.lean.

BeliefTreeReceipt uses the observation of the current hidden state, then an action, then world and update transition, with terminal state reward. BeliefKernel uses action/transition/observation order. The app embedding uses a dummy initial control and identity transition and one extra research step; the exact index shift is a premise, not cosmetic. The actual observable-word/hidden-endpoint relation is addressed by BeliefChronology.actual_history_conditional. Legal support is all positive hidden-state support, not a representative state. FirstEntryMonitor distinguishes permanent failure from retryable residence; first_entry_retry_counterexample explicitly separates those semantics.

The open composition task is the same literal chronology, event, initial belief, monitor, support and admissible policy class across providers. Use existing finite proofs; general measurable partial observation remains PO work.

## R6 — reference policy and primitive perturbation

Existing providers: Games/BimatrixRegret.lean, ApproximateDiscounted.lean, KiteMixing.lean, EquilibriumRegimeTransport.lean; ApplicationBridge/EquilibriumReceipt.lean; Perturbation/PrimitiveProductTV.lean, PrimitiveMargin.lean, ProductActionError.lean.

EquilibriumRegimeTransport contains PrimitiveErrorBounds.productBudget, product_induced_tv, PrimitiveProtocolErrors.toProductOutputErrors, primitive_product_constitutiveMargin_abs_le and primitive_product_constitutiveMargin_lower. Compose actual reference and candidate policy evidence with measured primitive errors, not an epsilon-Nash label. The fixed-opponent best/nonbest gap is a restricted way to bound policy distance; all-tied cases require their own treatment. Neither bounded regret nor a local kite proof supplies a global equilibrium solver, arbitrary policy distance or empirical causal conclusion. Keep baseline and intervention transport separate and the full comparison set unchanged.

## Research order versus theorem dependency

The forward ledger describes scheduling and reading order. Its edges are not extracted kernel constant-dependency edges. PD, NT, CT, PO and EI must each start from their actual mathematical providers and open hypotheses. Do not add a blanket dependency on an unrelated completed receipt merely to make the application chain sequential.
