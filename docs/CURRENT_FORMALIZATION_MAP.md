# Current formalization and application scope

[Documentation](README.md) · [Paper v2.1.0](../paper2/v2.1.0/README.md) · [Proof guide](PROOF_GUIDE.md) · [Verification](VERIFYING_A_CHECKOUT.md)

Permansson has a completed discrete core, a larger research library and an
application that calculates and checks specified finite instances. This page
locates those scopes without changing the historical ledgers. The release work
starts from the [merged #164 source](https://github.com/HMarcusWH/PermanssonLean/commit/80a093c892fbaca2f6f4e3fbd479c52ea95af561);
each later compiler or artifact result must identify the revision it actually
tested.

Use the [statement guide](archive/CLAIMS.md) to start with a paper number,
the [uniqueness guide](research/UNIQUENESS_CROSSWALK.md) to compare hypotheses
or the [empirical guide](research/EMPIRICAL_GUIDE.md) to check a data claim.
The [version history](paper2/VERSION_LINEAGE.md) distinguishes the mathematical
source from the published software commit.

## The four scopes

| Scope | Source and primary reference | What is established |
|---|---|---|
| Frozen discrete theory v0.1.8 | [PermanssonLean root](../PermanssonLean.lean), [formalization ledger](FORMALIZATION_MAP.md#completion-boundary) | The discrete definitions and theorem obligations through Proposition 8.1 have Lean counterparts and the recorded closure. Specialized Appendix E, empirical identification and later extensions are outside that completion statement. |
| Later mathematical research | [PermanssonResearch root](../PermanssonResearch.lean), [v2.1.0 paper](../paper2/v2.1.0/README.md), [reference](reference/v2.1.0/README.md) | The declarations encode their literal hypotheses and conclusions. Building the root checks those declarations; it does not certify every prose statement or settle historical acceptance decisions. |
| Native application 0.4.1 | [Application package](../apps/permansson/application-successor/README.md), [44 research operations](../apps/permansson/application-successor/docs/RESEARCH_040.md), [unified profiles](UNIFIED_INTEGRATION.md#select-a-candidate-profile) | Exact calculations, interval bounds, representation checks, evidence lookup and generated receiving subjects within each selected profile. Separate installed and compiler receipts establish the additional claims they actually test. |
| Scientific and external acceptance | [Residual ledger](paper2/RESIDUAL_STATUS.md), [case dossier](../research/post_v201/unified_integration/case_evidence_crosswalk.v2.json), [novelty boundaries](../research/novelty/novelty_boundaries.md) | Independent case acceptance, empirical identification, novelty priority and external provider admission require their own evidence. An application release does not decide them. |

At the #164 baseline, the two mathematical directories contain 64 core modules
and 862 research modules; including the two roots gives 928 Lean files. These
are file counts, not counts of theorems or independently reviewed claims. The
[build guide](RESEARCH_BUILD.md) gives the compiler commands and preserves earlier
inventories at their original revisions.

## Follow an implemented subject

| Subject | Current source route | Conditions to retain |
|---|---|---|
| Persistence, occupation and constitution | [Frozen-core ledger](FORMALIZATION_MAP.md), [later source chronology](research/README.md) | Exact GR includes invariance and occupation requirements; a finite effect calculation alone does not establish Exact GR or PR. |
| Generalized dynamics | [N00–N17 crosswalk](research/GENERALIZED_DYNAMICS_CROSSWALK.md) | State, information, clock and intervention interfaces have separate assumptions. |
| Finite laws and observation histories | [Finite-law correspondence](../PermanssonResearch/Compatibility/FiniteLawCorrespondenceV2.lean), [history quotient](../PermanssonResearch/ApplicationBridge/HistoryQuotientReceiptV2.lean) | Positive totals, normalized atoms and matched intervention labels; marginal agreement alone does not imply joint-law agreement. |
| Equilibrium approximation and marked paths | [Finite marked-path port](../PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean), [R6 explanation](PROOF_GUIDE.md#r6-finite-state-histories) | State-derived marks, matched feasible replacements, finite horizon and the formal score range. The cited receiving interface uses scores in `[0,1]`. |
| Physical-time bounds | [Endpoint interval port](../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean), [killed interval port](../PermanssonResearch/ContinuousTime/KilledIntervalPort.lean) | Presence at a time and uninterrupted survival are different properties. Mix signed effects before taking an absolute value. |
| Complete finite belief policies | [Belief-law receiver](../PermanssonResearch/ApplicationBridge/BeliefLawReceiptV2.lean) | The finite menu, admitted policy tree, chronology, optimum and terminal law are part of the subject. |
| Identified models and real outer bounds | [Identified-set receiver](../PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean), [affine certified bounds](../PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean) | Accepted model and start sets, affine offsets and any actual sampling-law assumption remain explicit. |
| Optional clocks and countable control | [Extended-clock scope](../PermanssonResearch/ContinuousTime/ExtendedClock/Scope.lean), [countable Bellman source](../PermanssonResearch/PartialObservation/AdvancedControl/CountableBellman.lean) | These selected research interfaces do not provide a general semi-Markov, PDMP or unrestricted infinite-action solver. |

## Interpret implementation status

The [31-package implementation ledger](../research/post_v201/unified_integration/effective_status.v2.json)
records 28 packages as source implemented with qualification separate. I05 is
the whole-run/runtime supervisor candidate awaiting kernel qualification; I28
and I29 are optional scoped research awaiting their detached qualification.
That ledger describes the full integration plan. The native application release
has a narrower, explicit [release scope](../release/unified-v2.1.0/README.md).

The preserved 56-case scientific dossier has 15 `PENDING`, 30 `PARTIAL_SCOPE`
and 11 `SOURCE_PRESENT_REVIEW_PENDING` records. Source implementation and
compiler success do not rewrite those decisions. The publication's statement
index includes definitions, examples and counterexamples as well as propositions;
its item count must not be reported as a theorem count.

## Check the claim you use

For a calculation, keep the request, receipt and independent recomputation.
For a generated receiving subject, also inspect its actual compiled type and
axioms. For a paper assertion, compare its full hypotheses and quantifiers with
the cited source. For installation, use the artifact's own manifest and the
native release qualification results.

The [verification guide](VERIFYING_A_CHECKOUT.md#choose-the-check) separates these
tasks from the optional full-portfolio campaign. Successful ordinary CI and a
qualified native package establish the stated release scope while the broader
research and review records retain their existing meaning.
