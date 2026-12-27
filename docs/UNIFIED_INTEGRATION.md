# The unified native application and publication

[Documentation](README.md) · [Run an example](APPLICATION_WALKTHROUGH.md) · [Trace a proof](PROOF_GUIDE.md) · [Verify a checkout](VERIFYING_A_CHECKOUT.md)

The [15 December paper](../paper2/v2.1.0/README.md) and [reference guide](reference/v2.1.0/README.md)
are version **2.1.0**. The [0.4.1 application](../apps/permansson/application-successor/README.md)
tightens receipt validation while preserving the 44 research operations
introduced in [0.4.0](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.4.0).

[Application 0.3.0](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0)
was published by [run 49548983196](https://github.com/HMarcusWH/PermanssonLean/actions/runs/49548983196)
from [the #165 merge](https://github.com/HMarcusWH/PermanssonLean/commit/399623db9407083eb9edebc9df31f9c349efe479).
Use the [edition history](archive/README.md) for what changed between the
[9 December preview](../paper2/next-edition-candidate/README.md), the
[#164 mathematical baseline](https://github.com/HMarcusWH/PermanssonLean/commit/80a093c892fbaca2f6f4e3fbd479c52ea95af561)
and this edition.

The [native release guide](../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md) defines the
deliverables and their qualification. The earlier
[full-portfolio policy candidate](../research/post_v201/unified_integration/release_policy_candidate.v2.json)
remains inactive and retains its stronger, separate gates. The 9 December
candidate files keep their edition date and historical status. Counts below
describe source scope; actual runs and published artifacts have their own
commit, tree and retained results.

| Question | Current route |
|---|---|
| Run a bounded example | [List, select or reproduce all 47 cases](APPLICATION_WALKTHROUGH.md#run-the-example-collection) |
| Qualify native release artifacts | [Native installed qualification](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release) and [release guide](../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md) |
| Run a separately selected portfolio qualification | [Advanced handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md) and [verification lanes](../verification/research/README.md) |
| Evaluate what data identify | [Work through Chapter 36 and G07](research/EMPIRICAL_GUIDE.md) |
| Review mathematical correspondence | [165 numbered items](archive/CLAIMS.md), [proof guide](PROOF_GUIDE.md), [candidate semantic review](../research/novelty/README.md) and the chapter routes below |
| Interpret an earlier status | [Research chronology](research/README.md) and [dated observations](../research/post_v201/unified_integration/observations/README.md) |
| Review historical cases or a provider | [Case intake](operations/HISTORICAL_CASE_REVIEW_V2.md) and [compatibility policy](../research/post_v201/compatibility/COMPATIBILITY_POLICY_V2.md) |

## Read the new chapters

The [v2.1.0 author preprint](../paper2/v2.1.0/README.md) carries the integrated
37-chapter exposition. Readers familiar with the preserved
[v2.0.1 edition](../paper2/v2.0.1/README.md) can start at chapter 32.
The [v2.1.0 reference](reference/v2.1.0/README.md) has the corresponding
54-chapter route. The source links below identify the integrated chapters and their mathematical
providers. The edition's index and manifest identify its wording and artifact
bytes.

| Question | Paper source | Guide | Implementation or check |
|---|---|---|---|
| When do counts represent the same law? What can observation histories distinguish? | [32](../paper2/v2.1.0/sections/C32.tex) | [G02](reference/v2.1.0/unified_volume.md#g02-counts-probabilities-and-killed-mass), [G03](reference/v2.1.0/unified_volume.md#g03-observations-and-complete-history-quotients) | [Finite laws](../PermanssonResearch/Compatibility/FiniteLawCorrespondenceV2.lean) and [history refinement](../PermanssonResearch/ApplicationBridge/HistoryQuotientReceiptV2.lean) |
| How much of an intervention effect survives approximation? | [33](../paper2/v2.1.0/sections/C33.tex) | [G04](reference/v2.1.0/unified_volume.md#g04-equilibrium-approximations-and-actual-finite-path-properties) | [R6 state histories](PROOF_GUIDE.md#r6-finite-state-histories) |
| Can an endpoint score differ from continuous survival? | [34](../paper2/v2.1.0/sections/C34.tex) | [G05](reference/v2.1.0/unified_volume.md#g05-common-clock-intervals-and-uniform-absolute-margins) | [R7 clock margins](PROOF_GUIDE.md#r7-common-clock-observations) |
| Can a policy remain legal on every reachable branch? | [35](../paper2/v2.1.0/sections/C35.tex) | [G06](reference/v2.1.0/unified_volume.md#g06-complete-belief-policy-laws) | [Policy and terminal law](../PermanssonResearch/ApplicationBridge/BeliefLawReceiptV2.lean) |
| Which effects hold over a family of compatible models? | [36](../paper2/v2.1.0/sections/C36.tex) | [G07](reference/v2.1.0/unified_volume.md#g07-identified-sets-count-coverage-and-real-outer-domains) | [Finite families](../PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean) and [real affine bounds](../PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean) |
| What does a receipt establish, and what still needs review? | [37](../paper2/v2.1.0/sections/C37.tex) and [compatibility appendix](../paper2/v2.1.0/appendices/compatibility.tex) | [G01](reference/v2.1.0/unified_volume.md#g01-selecting-a-source-mode-and-authority), [G08](reference/v2.1.0/unified_volume.md#g08-reproduction-review-and-remaining-gates) | [Result fields](../apps/permansson/application-successor/src/permansson_app/candidate_reports_v2.py) and [qualification steps](operations/UNIFIED_INTEGRATION_HANDOFF.md) |

**Trace a single statement.** Search the [statement index](../paper2/v2.1.0/indices/statement_index.json)
for `prop:C33-atom-reflection`. Read its literal statement in chapter 33.
Find `FiniteMarkedPathPortV2.lean` and `actual_value` in the [source crosswalk](../paper2/v2.1.0/indices/source_crosswalk.json).
Compare the [Lean hypotheses](../PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean)
with the prose, especially the allowed marks and comparison starts. The source
digest lets a reviewer check which bytes were indexed. The reviewer still needs
to check that the theorem proves the intended statement.

<a id="select-a-candidate-profile"></a>

## Select a unified profile

For the retained `permansson-app` commands, use the [26-profile reference](../apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md).
The unified interface has a separate [registry](../apps/permansson/application-successor/src/permansson_app/data/successor_candidate_registry.v2.json)
and runs via `python -m permansson_app.successor_candidate_v2`. These are two
interfaces with overlapping mathematical subjects. Their counts cannot be added
to measure release coverage. Module and resource names containing `candidate_v2`
are retained interface identifiers; the release manifest determines the qualified
artifact and platform scope.

Use the [example runner](APPLICATION_WALKTHROUGH.md#run-the-example-collection)
to list, select or reproduce the [47-example collection](../apps/permansson/application-successor/src/permansson_app/data/successor_candidate_examples.v2.json).
The [worked walkthrough](APPLICATION_WALKTHROUGH.md#1-select-one-request) also
shows how to save a request and inspect its exact bytes. There are 20 profiles,
30 registered profile/mode pairs and six modes. The table gives one key per
profile; a change of mode may require a different subject.

| Profile | Supported modes | Example key | What to inspect |
|---|---|---|---|
| `finite_law` | `data_correspondence` | `finite_law_count_scaling` | Normalization and original count totals |
| `typed_exchange` | `data_correspondence` | `typed_rational` | Exact values and labels across encodings |
| `observation_history` | `exact_numeric` | `observation_history` | Joint observed history and hidden monitor |
| `history_quotient` | `exact_numeric`, `receiving_source` | `history_exact_numeric` | Refinement under every declared intervention |
| `native_r1_r5` | `exact_numeric` | `native_r1_r5` | [Fixed finite graph](../research/post_v201/composition/NATIVE_FINITE_GRAPH.md), including the selected policy |
| `equilibrium_transport` | `exact_numeric`, `receiving_source` | `r6_exact_numeric` | Finite survival under approximation |
| `r6_marked_path` | `exact_numeric`, `receiving_source` | `r6_marked_exact_numeric` | Scores on complete state-derived mark histories |
| `scalar_exp` | `interval_numeric` | `scalar_exp` | Enclosure of a scalar exponential |
| `ct_uniformization` | `interval_numeric`, `receiving_source` | `ct_killed_interval_numeric` | One selected clock quantity, here survival through time |
| `r7_clock_margin` | `interval_numeric`, `receiving_source` | `r7_full_signed_endpoint_interval_numeric` | Absolute effects after signed mixing across starts |
| `composition_graph` | `interval_numeric`, `receiving_source` | `composed_interval_numeric` | Discrete and clock guarantees for the same models |
| `finite_belief` | `exact_numeric`, `receiving_source` | `belief_exact_numeric` | Observe-first policy feasibility, optimum and terminal law |
| `identification_assurance` | `exact_numeric` | `identification_assurance` | Structural restrictions and explicit sampling assumptions |
| `identified_model_set` | `exact_numeric`, `conditional_numeric`, `receiving_source` | `identified_conditional` | Effect range over compatible models and starts |
| `affine_outer_set` | `exact_numeric`, `receiving_source` | `outer_exact_numeric` | Two objective bounds, including the affine offset |
| `benchmark` | `exact_numeric` | `benchmark_x1` | Fixed X1 or approximate-equilibrium examples |
| `nonfinite_dirac` | `receiving_source` | `nonfinite_dirac_attainment` | Constructed real Dirac example |
| `nonfinite_evidence` | `evidence_only` | `nonfinite_evidence` | Pinned nonfinite statements and premises |
| `source_lineage` | `evidence_only` | `source_lineage` | Declared source and transformation records |
| `theorem_evidence` | `evidence_only` | `theorem_reference` | Theorem source lookup |

The [dispatcher](../apps/permansson/application-successor/src/permansson_app/successor_candidate_v2.py)
checks the requested pair. `exact_numeric` checks the specified arithmetic,
`interval_numeric` gives bounds, and `conditional_numeric` retains the stated
premises. `receiving_source` emits Lean text for a subsequent compiler run.
`data_correspondence` checks a representation, while `evidence_only` identifies
supporting material. None of these modes authenticates a real-world model.

## Follow the implementation

The [31 work packages](../research/post_v201/unified_integration/workorders.v2.json)
describe the plan. Use [effective status](../research/post_v201/unified_integration/effective_status.v2.json)
for implemented paths, [obligation mappings](../research/post_v201/unified_integration/obligation_crosswalk.v2.json)
for renamed or split work and [control mappings](../research/post_v201/unified_integration/control_crosswalk.v2.json)
for the tests associated with a particular requirement.

That full-plan ledger records 28 packages as source implemented with
qualification separate, one whole-run/runtime candidate awaiting host-kernel
qualification (I05), and two optional scoped research packages awaiting detached
qualification (I28–I29). These statuses are preserved when publishing the
narrower native application.

| Work packages | Review route |
|---|---|
| I00–I07 | [Baseline](../research/post_v201/unified_integration/baseline.v2.json), [provider policies](../research/post_v201/compatibility/COMPATIBILITY_POLICY_V2.md), wire formats, proof binding, execution limits and interval arithmetic |
| I08–I18 | [Finite composition](../research/post_v201/composition/NATIVE_FINITE_GRAPH.md), [mathematical receivers](../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md), observations, identification, benchmarks and nonfinite examples |
| I19–I23 | Source lineage, [candidate distributions](../research/post_v201/unified_integration/artifact_scope.v2.json), [cross-repository checks](../research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md) and [inactive release proposal](operations/unified_release_policy_candidate_v2.md) |
| I24–I27 | [Historical cases](../research/post_v201/unified_integration/case_evidence_crosswalk.v2.json), [literature comparisons](../research/novelty/prior_art_comparison.md), [publication evidence](../research/post_v201/unified_integration/publication_candidate.v2.json) and [source qualification](operations/UNIFIED_INTEGRATION_HANDOFF.md#refresh-and-freeze-the-source) |
| I28–I30 | Optional research on [bounded deterministic holding times](../paper2/addenda/extended-clock-candidate/README.md), [countable action menus](../paper2/addenda/countable-control-candidate/README.md) and [bounded real affine polytopes](../PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean) |

## What remains to verify

The release gate is the explicit native artifact scope and the publication's
actual build and review record. The following broader obligations remain visible
under their existing contracts; they are not an automatic requirement to complete
every research programme before publishing a bounded application or author preprint.

- **Native code and artifacts.** Ordinary CI checks the final source; native
  release qualification checks both Python minors and both wheel/source routes,
  the complete registered examples, legacy behavior and generated receiving-source
  byte bindings. Lean execution remains a separately evidenced claim, with
  `NOT_EXECUTED` in the native software manifest. Use the actual
  [release manifest](../release/unified-v2.1.0/README.md),
  not a source-test count, to identify published artifacts.
- **Aggregate and external-provider scope.** The [full-plan manifest](../research/post_v201/unified_integration/candidate_manifest.v2.json)
  lists 186 controls. Five (I05.D01–I05.D05) require a separate host-level
  execution test. The public external provider gate remains closed; the
  [reviewed candidate-backend route](../research/post_v201/compatibility/COMPATIBILITY_POLICY_V2.md)
  has its own evidence and scope. Source
  replay alone cannot qualify a wheel, a distribution built from source or a provider.
- **Mathematics.** The [certification target](../research/post_v201/unified_integration/certification_target.v2.json)
  covers 259 distinct declarations in 137 modules. The 56 cases retain
  15 `PENDING`, 30 `PARTIAL_SCOPE` and 11 `SOURCE_PRESENT_REVIEW_PENDING`. The dossier
  records zero independent acceptances. Each decision requires its own evidence.
- **Publication and novelty.** The [v2.1.0 manifest](../paper2/v2.1.0/publication_manifest.json)
  records the new edition; the [candidate manifest](../research/post_v201/unified_integration/publication_candidate.v2.json)
  remains an earlier review record. The [novelty inventory](../research/novelty/statement_catalog.v2.json)
  separates literal statements from claims of priority. Publication as an author
  preprint leaves independent scholarly acceptance open. Cite the edition and
  exact source used for a statement or example.

For commands and expected results, see [Verify a checkout](VERIFYING_A_CHECKOUT.md).
