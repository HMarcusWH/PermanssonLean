# How to check a Permansson proof

[Documentation](README.md) · [Lean setup](RESEARCH_BUILD.md) · [Verification](VERIFYING_A_CHECKOUT.md)

Start with a claim and its quantifiers. A statement about **every admissible initial law**,
a lower bound over a **finite list of starts**, and a calculation for **one request**
require different evidence. Record the edition, Git commit, model, intervention,
property and comparison set before comparing results.

## Choose the source

| What you are checking | Where to start |
| --- | --- |
| Discrete v0.1.8 core through Proposition 8.1 | [Formalization map](FORMALIZATION_MAP.md#completion-boundary) and [default Lean root](../PermanssonLean.lean). The scope excludes the specialized Appendix E material. |
| Integrated author preprint v2.1.0 | [Current paper](../paper2/v2.1.0/README.md), [reference](reference/v2.1.0/README.md), [statement index](../paper2/v2.1.0/indices/statement_index.json) and [current formalization scope](CURRENT_FORMALIZATION_MAP.md). Compare literal statements with their actual source hypotheses. |
| Second-edition draft v2.0.1 | [Manuscript](../paper2/README.md), [section crosswalk](paper2/MATHEMATICAL_CROSSWALK.md) and [remaining obligations](paper2/RESIDUAL_STATUS.md). Use the edition's source pin for historical reproduction. |
| Research after v2.0.1 | [Research root](../PermanssonResearch.lean), [generalized dynamics](research/GENERALIZED_DYNAMICS_CROSSWALK.md) and [uniqueness by object](research/UNIQUENESS_CROSSWALK.md). The research library is a separate Lake target. |
| Unified implementation through [PR #164](https://github.com/HMarcusWH/PermanssonLean/pull/164) | [Chapters 32–37](UNIFIED_INTEGRATION.md#read-the-new-chapters), [reference volume G](reference/v2.1.0/unified_volume.md), [preserved full-plan source status](../research/post_v201/unified_integration/effective_status.v2.json) and [separate verification lanes](../verification/research/README.md). Publication and native release do not supply independent scientific acceptance. |

## Follow a core proof

**Can a system that oscillates forever form an Exact Generated Regime (GR)?**
In [Proposition 8.1](../PermanssonLean/Examples/PeriodicExactGR.lean), the two
states `p0` and `p1` alternate. From a point start, the state at a given time
depends on parity. The fraction of visits to each state nevertheless tends to
one half.

1. Read [`IsExactGeneratedRegime`](../PermanssonLean/Regime/GeneratedRegime.lean).
   It requires a well-posed process, [Assumption 4.1](../PermanssonLean/Regime/Assumption41.lean),
   exact invariance and the declared occupation limit for every admissible initial law.
2. In the example, `pathLaw_eq_orbitLaw` identifies the canonical process with
   the deterministic orbits. `orbitLaw_ae_periodic` shows that an admissible
   start produces one of those two paths almost surely. `limitingOccupation` then
   uses the convergence proof for each starting phase.
3. `periodic_isExactGeneratedRegime` combines the four requirements.
   `proposition_8_1` exposes the conclusion with the paper's ambient assumptions.

**What would make this a Permansson Regime (PR)?** The
[family definition](../PermanssonLean/Regime/Permansson.lean) also requires one
admissible strategic intervention that changes the declared property at
[every comparison state](../PermanssonLean/Regime/Constitution.lean), with the
world mechanism held fixed. The [uniform margin](../PermanssonLean/Regime/ConstitutiveMargin.lean)
takes the infimum of the effect sizes. [Theorem 7.3](../PermanssonLean/Examples/ConstitutiveNoninvariance.lean)
shows why a baseline trajectory alone cannot answer the intervention question.
Two models have the same induced kernel and both satisfy Exact GR. The same
action replacement fails the constitutive test in one and gives margin one in
the other.

## Trace a calculation to the theorem

### R6 finite state histories

[Chapter 33](../paper2/v2.1.0/sections/C33.tex) scores a history
of **T + 1 states**, including the start. In the [Lean source](../PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean),
`atom_weight` identifies a prefix probability, `actual_value` turns a rational
score in [0, 1] into its expectation, and `actual_effect` compares the baseline
with an action replacement under matching feasibility. A mark must be a
function of the joint state. Two actions can lead to identical states, so the
state history alone may hide the realized action. C33's extension to finite
signed rational scores uses singleton-indicator decomposition and linearity;
the directly cited `actual_value`/`actual_effect` interface and the receiving
subject retain their `[0,1]` hypotheses. The
[semantic-review route](../research/novelty/README.md) records that
source correspondence separately from literal concordance.

The [application walkthrough](APPLICATION_WALKTHROUGH.md) uses **two transitions** and
three state marks. In the [three-step regression](../verification/research/test_equilibrium_path_v2.py),
each approximation has an error bound of
`1 − (9/10)³ = 271/1000`. The reference margin is one. Subtracting both errors
gives **229/500** as a lower bound. The computed effect at each of the two
starts is **91/125**. The bound leaves room for a larger effect.

The [source generator](../apps/permansson/application-successor/src/permansson_app/proof/equilibrium_path_v2.py)
puts the rows, starts, horizon and score into a Lean `Subject`. Follow
`premises_checked` into `checked_port` and inspect `Guarantee` for the precise
inequality. The bound concerns this finite property. Exact GR still requires
the occupation and invariance arguments above.

### R7 common-clock observations

[Chapter 34](../paper2/v2.1.0/sections/C34.tex) asks about
physical time. A path can leave a region and return before the observation.
Compare [endpoint expectation](../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean)
with [survival throughout the interval](../PermanssonResearch/ContinuousTime/KilledIntervalPort.lean).

The [signed-score regression](../verification/research/test_clock_margin_v2.py)
has two point starts with positive lower bounds on their absolute effects.
Their equal mixture permits cancellation. Its absolute lower bound is zero,
so the uniform lower bound over all three starts is zero. Mix the signed
values before taking absolute values. If the interval straddles a strict
threshold, the decision stays `UNRESOLVED`. The [combined graph](../apps/permansson/application-successor/src/permansson_app/composition_v2/graph.py)
joins the two guarantees and retains the R7 interval uncertainty. Inspect
[the R7 source generator](../apps/permansson/application-successor/src/permansson_app/proof/clock_margin_v2.py)
for the per-start bounds that feed `actual_complete_domain_margin`.

### Other implemented subjects

| Question | Inspect the assumptions |
| --- | --- |
| Do two count lists describe the same law? | [Finite laws](../PermanssonResearch/Compatibility/FiniteLawCorrespondenceV2.lean) require positive totals and matching normalized atoms. Sample sizes can differ. [History refinement](../PermanssonResearch/ApplicationBridge/HistoryQuotientReceiptV2.lean) checks joint mark and successor-block mass under each label. |
| Is a finite observation policy optimal? | [Complete law guarantee](../PermanssonResearch/ApplicationBridge/BeliefLawReceiptV2.lean) binds the menu, legal tree, value and terminal law. An absent feasible policy differs from an attained zero payoff. |
| Which models support the effect? | [Identified sets](../PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean) bound the effect over accepted models and starts. Sampling coverage requires an explicit count-law hypothesis. |
| What changes with alternative clocks or menus? | [Deterministic holding](../PermanssonResearch/ContinuousTime/ExtendedClock/Scope.lean) uses a positive uniform dwell lower bound for nonexplosion. [Countable control](../PermanssonResearch/PartialObservation/AdvancedControl/CountableBellman.lean) gives a finite-horizon error bound of `n × ε` with positive ε. Exact attainment needs additional justification. |

## Reproduce the checks

From the repository root with Git and Python 3.12 or 3.13, run the two
numerical suites and their negative controls. These work without Lean.

```bash
git rev-parse HEAD
python3 -B -m unittest -v verification.research.test_equilibrium_path_v2 verification.research.test_clock_margin_v2
```

With elan and the repository's [toolchain](../lean-toolchain) and
[dependency lock](../lake-manifest.json), build both targets from the same root.

```bash
lake env lean --version
lake exe cache get
lake build
lake build PermanssonResearch
```

To inspect individual statements after the builds, open a temporary Lean file
in the project with the Lean editor extension. Check the printed types and
transitive axiom dependencies.

```lean
import PermanssonLean
import PermanssonResearch.Composition.FiniteMarkedPathPortV2

#check PermanssonLean.PeriodicExactGR.proposition_8_1
#print axioms PermanssonLean.PeriodicExactGR.proposition_8_1
#check PermanssonResearch.Composition.FiniteMarkedPathPortV2.checked_port
#print axioms PermanssonResearch.Composition.FiniteMarkedPathPortV2.checked_port
```

For the full audit, inspect [Lean](../.github/workflows/lean.yml) and
[Research Lean](../.github/workflows/research-lean.yml) on the exact commit.
The latter also checks direct import coverage and runs the research regressions.
A [V2 receipt](../apps/permansson/application-successor/src/permansson_app/candidate_reports_v2.py)
with `status.lean_execution = NOT_EXECUTED` still needs separate
[compiler evidence](operations/UNIFIED_INTEGRATION_HANDOFF.md). Keep the
[statement inventory](../research/novelty/statement_catalog.v2.json),
[case evidence](../research/post_v201/unified_integration/case_evidence_crosswalk.v2.json)
and [scholarly review](../research/novelty/novelty_boundaries.md) separate
when reporting results. A declaration count cannot establish originality,
independent acceptance or empirical validity.
