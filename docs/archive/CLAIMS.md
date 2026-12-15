# Find a numbered claim in v2.1.0

[Archive](README.md) · [Statement index for readers](CLAIMS.csv) · [Preprint PDF](../../paper2/v2.1.0/Permansson_Regimes_v2.1.0.pdf) · [Proof guide](../PROOF_GUIDE.md)

Search the [165 rows](CLAIMS.csv) by printed number, topic or TeX label.
For example, **Proposition 35.3** starts on PDF page **147**. Its label
`prop:C35-complete` finds the [literal text](../../paper2/v2.1.0/indices/statement_index.json).
Read [the setup and proof](../../paper2/v2.1.0/sections/C35.tex#L31-L42)
as well as the statement on lines 36–38. The initial observation explains
the extra index in the Lean theorem.

The CSV follows the printed order. Paths start in [paper2/v2.1.0](../../paper2/v2.1.0/).
Pages identify the start of each item. The short descriptions highlight key
hypotheses and conclusions. Keep the surrounding conventions, quantifiers
and cross-references when quoting a result.

[Selected Lean declarations](#selected-lean-declarations) · [Counts and histories](#counts-and-histories) · [Scores](#state-scores-and-error-bounds) · [Clocks](#endpoint-or-survival) · [Policies](#which-observation-comes-first) · [Identification](#identification-and-evidence)

## How to read the source status

| CSV value | What to check |
| --- | --- |
| `setup` | Read the definition or construction before using its terms. |
| `example` | Inspect the example or counterexample in the manuscript. |
| `calculation` | Follow the displayed computation for the specified input. A separate run needs its own record. |
| `paper` | The manuscript is the source here. Correspondence with a full Lean statement remains unassessed in this index. |
| `clause` | The linked declaration addresses a particular clause or construction. Check the other clauses separately. |
| `specialization` | The source covers a specified choice of model, representation or premises. |
| `argument` | A further step connects the listed source result to the paper claim. |
| `direct` | The named Lean theorem gives the stated result at the indicated scope. |

These are reading aids. Compiler execution, matching a particular input and
independent review each require separate evidence. The [source crosswalk](../../paper2/v2.1.0/indices/source_crosswalk.json)
records 551 citations to 356 files. Its nearest preceding label is a location
hint. For example, the second citation following Proposition 32.2 concerns
**killed mass**, a different question from equality of normalized rows.

## Follow the quantifiers

- **Which law is unique?** [Theorems 3.2 and 7.1](../PROOF_GUIDE.md#which-law-is-unique)
  concern a trajectory from a specified initial distribution and stationary
  probabilities within recurrent classes, respectively.
- **Does oscillation prevent a regime?** [Example 27.1](../PROOF_GUIDE.md#follow-a-core-proof)
  uses the diagonal two-cycle of [v0.1.8 Proposition 8.1](../../PermanssonLean/Examples/PeriodicExactGR.lean#L576-L587).
  The empirical frequencies converge even though the one-time laws from
  a point alternate. [Example 27.2](EDITION_CHANGES.md#one-fair-bit-three-protocols)
  changes the question to the effect of replacing an action rule.

## Selected Lean declarations

These are **v2.1.0 numbers**. Read the file's surrounding variables and
definitions with each linked declaration. For instance, Proposition 24.3
compares **all** legal controls with **all** histories. A check of just the
observed histories would miss the universal quantifier.

### Paths and occupation

| Item | Where the hypotheses matter |
| --- | --- |
| 3.1 | [Kernel composition](../../PermanssonLean/StrategicWorld/InducedKernel.lean#L94-L137) gives the Markov property of the row and its integral on measurable events. The update receives the realized action. |
| 4.3 | From a point inside the region, compare the [surviving endpoint](../../PermanssonLean/Regime/SurvivalBridge.lean#L204-L210) with the [exit-time sum](../../PermanssonLean/Regime/ExitTimeExpectation.lean#L123-L129). A supported initial mixture needs integration. |
| 4.7 | [`proposition_4_4b`](../../PermanssonLean/Regime/QuasiStationary.lean#L175-L205) gives geometric survival and conditional stationarity from the quasi-stationary law. Sum the survival probabilities for the mean. |
| 7.2 | [Random occupation laws](../../PermanssonResearch/MultipleLimit/FiniteOccupationRandomLaw.lean#L36-L122) on a nonempty finite discrete space use the selected recurrent class. Check the physical law and its descriptor image separately. |
| 8.1 | [The common target criterion](../../PermanssonResearch/MultipleLimit/FiniteExactGRCharacterization.lean#L29-L60) assumes a finite discrete joint space, Hausdorff descriptor-law topology, Assumption 4.1, exact invariance and almost-sure weak convergence mode. |
| 8.3 | [Identical positive edges](../../PermanssonResearch/MultipleLimit/ObservedSupportInvariance.lean#L27-L82) preserve recurrent classes and [Boolean reachability](../../PermanssonResearch/MultipleLimit/ObservedSupportInvariance.lean#L156-L175). Selection probabilities can differ. |
| 10.2 | For a quasi-stationary start, [the exit fraction](../../PermanssonResearch/RegimeExit/QSDDestination.lean#L66-L75) requires θ < 1. [At θ = 1](../../PermanssonResearch/RegimeExit/QSDExitBoundary.lean#L56-L65) the one-step exit mass vanishes. |
| 15.1 | [First-moment occupation](../../PermanssonResearch/Perturbation/FirstMomentOccupationProperty.lean#L66-L83) takes a fixed fallback, bounded continuous score and almost-sure empirical convergence in the first-moment space. |

### Control and observation

| Item | Where the hypotheses matter |
| --- | --- |
| 17.2 | [Monitor optimality](../../PermanssonResearch/ReverseSolver/MonitorOptimality.lean#L110-L129) bounds every legal behavioral policy and exhibits an attaining rule from a point start. Integrate over starts for the mixture claim. |
| 18.1 | Compare [35.1](#which-observation-comes-first). [Forward mass](../../PermanssonResearch/ReverseSolver/BeliefFilter.lean#L71-L88) factors even at null words. [Actual conditioning](../../PermanssonResearch/ReverseSolver/BeliefChronology.lean#L111-L165) requires nonzero action weight times likelihood. |
| 19.2 | [Both solver outcomes](../../PermanssonResearch/ReverseSolver/FlowPolicyOptimality.lean#L44-L78) use a normalized rational initial row. Infeasibility and optimality quantify over real behavioral policies. |
| 20.1 | [`referenceDirichlet_check_true`](../../PermanssonResearch/ReverseSolver/RationalCramerCertification.lean#L68-L73) gives checker acceptance for a nonempty rational stochastic matrix. Matching the path-law probabilities is a further step. |
| 21.1 | [The exact evaluator](../../PermanssonResearch/ReverseSolver/StationaryOccupationObjective.lean#L33-L42) must agree on every bottom class. [Integrability and equality](../../PermanssonResearch/ReverseSolver/StationaryOccupationObjective.lean#L98-L114) concern the actual occupation score from a point start. |
| 21.2 | [The computed policy](../../PermanssonResearch/ReverseSolver/StationaryMenuOptimization.lean#L67-L98) attains the best actual objective among legal deterministic stationary rules, using ordered finite controls. |
| 22.3 | [Private control](../../PermanssonResearch/ReverseSolver/PrivateControlStageOptimizer.lean#L75-L133) compares the rational solution with every real mixture. Nature chooses without seeing the private draw. The proof exhibits a pure minimizing row. |
| 24.3 | [`row_iff_all_histories`](../../PermanssonResearch/MultiAgent/BehavioralAutonomy.lean#L15-L47) fixes a measurable key and one key kernel. Controls are finite with measurable singletons. The row at each history must assign full mass to its legal menu, even at null histories. |
| 24.5 | [Feasible key kernels](../../PermanssonResearch/MultiAgent/FeasibleAnchors.lean#L59-L83) require a shared legal action in every fibre of the finite surjection. Lean uses `Classical.choose`. The paper's least-action rule adds an order. |
| 25.1 | [Mediation on used support](../../PermanssonResearch/MultiAgent/FiniteMediation.lean#L151-L169) imposes treatment support on positive covariate cells and outcome support wherever the counterfactual mediator has positive mass. |
| 25.2 | [The Boolean pair](../../PermanssonResearch/MultiAgent/FiniteMediation.lean#L201-L235) agrees on all observed atoms. Setting treatment true and mediator false gives responses 0 and 1. That cell has zero observed mass. Compare the [sensor example](../research/EMPIRICAL_GUIDE.md). |

### Appendix results

| Item | Where the hypotheses matter |
| --- | --- |
| C.1 | [`compProd_map_left_eq_map_compProd_comap`](../../PermanssonResearch/Probability/CompProdPushforward.lean#L23-L29) moves a measurable map across a finite measure–Markov kernel product on arbitrary measurable spaces. |
| C.2 | [Deterministic orbits](../../PermanssonResearch/StrategicWorld/DeterministicOrbit.lean#L58-L67) give the whole trajectory law for a Dirac start. Integrate over starts for a general initial law. |
| E.4 | [Regenerative averages](../../PermanssonResearch/MultipleLimit/RegenerativeAverages.lean#L39-L68) use a nonempty standard Borel space, bounded measurable test and [reset mixture](../../PermanssonResearch/Probability/RegenerativePoisson.lean#L13-L14) with 0 ≤ r < 1. |
| E.5 | [Event transfer](../../PermanssonResearch/MultipleLimit/RegenerativeInitialTransfer.lean#L15-L32) uses the mixture, measurable singletons, an invariant probability and a measurable shift-invariant event of probability one under that law. |
| H.3 | [The cell estimate](../../PermanssonResearch/Probability/FiniteQuantizationBound.lean#L13-L69) uses the specified nearest-center quantizer on a separable metric space. The paper permits a general measurable finite assignment. |
| H.4 | [`measure_eq_of_w1DualLE_zero`](../../PermanssonResearch/Probability/KRDualSeparation.lean#L12-L46) separates Borel probabilities on a metric space using [bounded one-Lipschitz tests](../../PermanssonResearch/Probability/KantorovichDual.lean#L33-L42) without a first-moment premise. |
| K.1 | [The three Boolean share tests](../../PermanssonResearch/ReverseSolver/C11ObservedStationary.lean#L144-L179) take a rational matrix and a class candidate that passes `checkClassStationary`. |

## Chapters 32–37

### Counts and histories

[32.2](../../paper2/v2.1.0/sections/C32.tex#L15-L24) allows rational masses.
Clear denominators in each list. Positive scaling cancels in each ratio
and splitting a label leaves its total unchanged. The [count theorem](../../PermanssonResearch/Compatibility/FiniteLawCorrespondenceV2.lean#L17-L23)
takes natural counts, positive totals and equality of the cross-products at
every atom. Equal probabilities can come from different sample sizes.

[32.4](../../paper2/v2.1.0/sections/C32.tex#L55-L63) compares joint mark and
next-block mass for **every** label. In the [checked construction](../../PermanssonResearch/ApplicationBridge/HistoryQuotientReceiptV2.lean#L106-L147),
`checked_refinement` checks one round with valid rows and an idempotent
old code. To identify the computed stable partition, `stable_eq_of_round`
needs the actual round, readout refinement and a fixed point. Then
`same_class_value` gives equal expected scores for equal codes and any
fixed label schedule. Use record indicators to recover individual probabilities.

### State scores and error bounds

[33.1](../../paper2/v2.1.0/sections/C33.tex#L5-L25) scores the start and
all T successors. [`atom_weight`](../../PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean#L155-L159)
gives the mass of one prefix. [`actual_value` and `actual_effect`](../../PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean#L209-L231)
require **0 ≤ f(h) ≤ 1 for every history**. The latter also requires
matching feasibility. For a signed rational score, sum its values times
singleton indicators and use finite linearity. In Counterexample 33.2,
distinct actions produce identical state records. The action event requires
a richer record.

[33.3](../../paper2/v2.1.0/sections/C33.tex#L35-L52) applies the
[two-error inequality](../../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean#L158-L167)
at every start before taking the infimum on the same nonempty domain.
Each three-step error is **at most 271/1000**. A constant score has zero
error. For a unit reference margin, subtract both bounds to get **229/500**.

### Endpoint or survival

[Example 34.1](../../paper2/v2.1.0/sections/C34.tex#L11-L15) counts even
jumps for return to zero, with probability `(1 + exp(−2at))/2`. Staying
there throughout requires zero jumps, with probability `exp(−at)`.
That parity calculation is separate from the conditional enclosures for
[endpoint scores](../../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean#L46-L56)
and [survival through time t](../../PermanssonResearch/ContinuousTime/KilledIntervalPort.lean#L61-L70).

[34.2](../../paper2/v2.1.0/sections/C34.tex#L39-L58) converts each signed
interval to magnitude bounds. For [`minimum_bounds`](../../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean#L126-L156)
use the smallest lower bound at every start and choose a start minimizing
the upper bound as witness. A finite nonempty domain supplies that witness.
For a strict margin above θ, **L > θ passes, U ≤ θ fails, and L ≤ θ < U
leaves the decision open**. A tie at the upper endpoint therefore fails.

[34.3](../../paper2/v2.1.0/sections/C34.tex#L64-L77) changes the clock.
[Deterministic dwell](../../PermanssonResearch/ContinuousTime/ExtendedClock/Scope.lean#L21-L85)
has a positive uniform lower bound and finite upper bound. With measurable
dwell, [the path law](../../PermanssonResearch/ContinuousTime/ExtendedClock/HoldingLaw.lean#L30-L61)
comes from the given sequence law. A jump exactly at the horizon counts.

### Which observation comes first?

- **35.1** uses transition then observation. [Forward mass](../../PermanssonResearch/ReverseSolver/BeliefFilter.lean#L71-L88)
  equals likelihood times posterior even at a null word. [The chronological identity](../../PermanssonResearch/ReverseSolver/BeliefChronology.lean#L109-L119)
  includes observed-history action weights, with finite carriers, a nonempty
  action space and measurable hidden-state singletons.
- **35.3** observes first. The [initial sensor](../../PermanssonResearch/PartialObservation/FiniteBeliefCorrespondence.lean#L105-L119)
  uses a dummy action and leaves the hidden state unchanged. A horizon of
  h moves gives h + 1 indices. [`checked_complete_law`](../../PermanssonResearch/ApplicationBridge/BeliefLawReceiptV2.lean#L23-L52)
  needs a finite rational model, `[NeZero na]`, `AdmittedExactly` **and**
  `CompleteTreeChecks` for the same prior, reward, roots, horizon, value
  and terminal row. Its conclusion, `CompleteLawGuarantee`, gives legality,
  attainment, a bound for every `RootLegal` behavioral policy and each
  terminal probability. In [Example 35.2](../../paper2/v2.1.0/sections/C35.tex#L21-L27),
  `some 0` means an attained zero. `none` means no complete policy.
- **35.4** uses [countable menus](../../PermanssonResearch/PartialObservation/AdvancedControl/Scope.lean#L22-L116).
  With a nonempty menu at each state and a measurable feasible set for
  each action, combine `measurable_choose` and `choose_spec` for positive
  error and measurable scores. Uniform boundedness gives the upper inequality via
  `action_le_supremum`. Exact attainment remains a separate question.

### Identification and evidence

[Example 36.1](../../paper2/v2.1.0/sections/C36.tex#L12-L18) has two
observationally indistinguishable models with effects −1 and +1. The minimum
magnitude is one. Direction remains unidentified. To trace the source note,
[the emitter](../../apps/permansson/application-successor/src/permansson_app/proof/identified_set_v2.py#L77-L105)
supplies `selected_models`, relating compatibility to the admission flag.
[`checked_actual_bounds`](../../PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean#L96-L119)
uses an accepted flag and checked bounds. That declaration alone leaves the
compatibility step to the caller.

[36.2](../../paper2/v2.1.0/sections/C36.tex#L23-L29) assumes true model
membership and bounds on every registered exclusion event. The
[count specialization](../../PermanssonResearch/Identification/FiniteCoverage.lean#L13-L20)
requires `atomLaw`, equality of each supplied count mass with the actual
sampling measure. For [36.3](../../PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean#L65-L117),
check feasibility and both dual gaps for the affine bounds. Transferring
them requires inclusion and a witness in the compatible set.

Continue to [G07](../reference/v2.1.0/unified_volume.md#g07-identified-sets-count-coverage-and-real-outer-domains),
[model sets](../../apps/permansson/application-successor/docs/identified-model-set.md),
[input provenance](../../apps/permansson/application-successor/docs/DOMAIN_IMPORTS.md)
and the [historical fixture erratum](../paper2/HISTORICAL_DOCUMENTATION_ERRATA.md#unresolved-identification-fixture).
[Definition 37.1](../../paper2/v2.1.0/sections/C37.tex#L9-L13) explains
why emitting source, executing it and authenticating the result require
separate records.

## What was checked

At [399623db](https://github.com/HMarcusWH/PermanssonLean/tree/399623db9407083eb9edebc9df31f9c349efe479),
all 165 labels, types, source ranges, literal texts and hashes matched the
TeX. The PDF headings matched by kind and title in order. The index includes
51 theorems, 51 propositions, 16 lemmas, 6 corollaries, 17 definitions,
21 examples, 2 counterexamples and 1 construction. The November archive
matches the 47 retained files containing 147 items. Chapters 32–37 add 18.
Only 35.3 changed literal statement text from the December preview.
See the [editorial changes](../../paper2/v2.1.0/EDITORIAL_CHANGES.md).

The index distinguishes 4 direct matches, 22 clause checks, 8 specializations
and 6 routes requiring further argument. For 84 items marked `paper`,
full source correspondence remains unassessed here. The other 41 rows
cover 18 definitions or constructions, 14 illustrative cases and 9 calculations.

The citation locations, file hashes and literal names matched. This source
review records no new Lean run or independent acceptance. [Appendix P](../../paper2/v2.1.0/appendices/P_open.tex)
lists stronger obligations. The [56 case records](../../research/post_v201/unified_integration/case_evidence_crosswalk.v2.json)
retain 15 pending, 30 partial-scope and 11 source-present review-pending
dispositions. The [comparison ledger](../../research/novelty/theorem_crosswalk.v2.json)
has nine targeted comparisons and 422 open rows across the [literature sources](../../research/novelty/literature_register.v2.json). [Historical comparisons](EDITION_CHANGES.md#remaining-review)
have their own review criteria.
