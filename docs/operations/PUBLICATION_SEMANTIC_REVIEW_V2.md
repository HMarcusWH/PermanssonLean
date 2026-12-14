# Semantic review of the next-edition additions

**Editorial findings only.** C33 now explicitly distinguishes its arbitrary rational-score proposition from the cited Lean integral theorems, `actual_value` and `actual_effect`, which require scores in `[0,1]`. Its source note and guide chapter G04 retain the finite signed-score extension as a paper argument using `atom_weight`, singleton indicators and linearity. The numbered proposition is unchanged. This clarification resolves the source-note discrepancy; it does not claim that Lean checked the signed extension. Three other interpretation boundaries concern one refinement step, the switching example and the distinction between a guarantee type and its constructor.

[Operations index](README.md) · [Candidate corrections](../paper2/CANDIDATE_CORRECTIONS.md) ·
[Novelty and open comparisons](../../research/novelty/README.md) · [Research index](../research/README.md)

## Documentation alignment checked on 13 December 2026

The C33 source note and [guide G04](../reference/next-edition-candidate/unified_volume.md#g04-equilibrium-approximations-and-actual-finite-path-properties)
were read against the `atom_weight`, `actual_value` and `actual_effect`
declarations. This is a source/prose correspondence check, not a new compiler
run or independent scholarly decision. The guide-source file reviewed here has
SHA-256 `5924996e8a629e65e090012df61d6f32b4423caefb84e0a413425e9749331016`. The reviewed-input snapshot at the end uses the fixed
input set in the linked supplement test; the publication manifest separately
binds the complete guide and rendered documents.

## What the concordance establishes

The [statement index](../../paper2/next-edition-candidate/indices/statement_index.json) contains 165 literal items, including definitions and examples. The [concordance checker](../../verification/research/next_edition_concordance.py) compares the 147 inherited statements and all 47 inherited chapter and appendix bodies to the v2.0.1 archive. It checks inclusion of the v1.1.1 guide body and eight added guide chapters. This supplement examines the other 18 manuscript items. No independent scholarly sign-off, kernel replay, novelty verdict or publication approval follows from this review.

The [crosswalk](../../paper2/next-edition-candidate/indices/source_crosswalk.json) records the nearest preceding TeX label for each printed source reference. Counting that label only when it is itself a numbered statement gives the following breakdown.

| Material | Items | Printed references | References following a statement label | Distinct such labels | Items without this association |
| --- | ---: | ---: | ---: | ---: | ---: |
| Inherited | 147 | 538 | 199 | 69 | 78 |
| Added | 18 | 12 | 12 | 10 | 8 |

Thus 339 references follow other labels. Even the 211 associated references require reading the surrounding argument. For instance, C32's killed-row reference concerns the next paragraph. Conversely C35's filter has relevant declarations with no adjacent printed route. This count cannot measure proof coverage. For the inherited items a full review still needs the actual declaration type, the map from paper objects to its arguments and any undischarged premises for each claimed correspondence.

## Added statements

Each item gives the literal label and a SHA-256 prefix from the index. Linked Lean files identify source declarations inspected here. The checks below concern what their signatures support.

### [C32 · Finite laws and histories](../../paper2/next-edition-candidate/sections/C32.tex)

- `def:C32-law` `580296b7460074a8` — Sum nonnegative rational masses by label on the entire finite carrier, including zero atoms. For total M > 0 the weight at e is C(e)/M and its measure is the weighted sum of point masses. Doubling every positive count changes the raw evidence while preserving this law.
- `prop:C32-law-agreement` `db45b730010fa160` — A common positive rational multiplier cancels. Splitting a mass among entries at the same label preserves its sum. Equal weights give equal sums on every event. [FiniteLawCorrespondenceV2](../../PermanssonResearch/Compatibility/FiniteLawCorrespondenceV2.lean) has `represented_measure_agreement` for natural counts with positive totals and cross-products equal at every atom. Clear denominators separately for each rational row and retain the scale. `killed_total_is_event_mass` concerns deletion outside an event and supplies no rescaling argument.
- `ex:C32-joint` `56c54bbab87d2a8e` — Fair mass on the two diagonal pairs and fair mass on the two off-diagonal pairs yield identical one-bit marginals. Equality has probabilities 1 and 0, so joint total variation is 1. This is a direct four-atom calculation.
- `prop:C32-descent` `72d3cbbfdc879cbd` — Require common readout within blocks and equal **joint** mark and successor-block masses for every label. Induct over a finite fixed schedule with the readout as base case. Conditioning on the first mark and block gives identical expectations for all record scores, hence identical laws by indicator tests. [HistoryQuotientReceiptV2](../../PermanssonResearch/ApplicationBridge/HistoryQuotientReceiptV2.lean) proves one round in `checked_refinement`. To handle an arbitrary stable partition, express block equality as equality on block-constant tests, apply [stablePartition_coarsest](../../PermanssonResearch/HistorySemantics/FiniteRefinement.lean), then [markedValue_transport](../../PermanssonResearch/HistorySemantics/RegimeTransport.lean) to the common quotient class. This argument assumes the same scheduled labels from both starts.

### [C33 · Prefix laws and errors](../../paper2/next-edition-candidate/sections/C33.tex)

- `prop:C33-atom-reflection` `b61f05c8d408fe3a` — For a finite world and fixed start y, a prefix has mass zero unless it begins at y. Otherwise its mass is the product of its T successive transition probabilities, including the empty product at T = 0. In [FiniteMarkedPathPortV2](../../PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean), `atom_weight` supplies this atom formula. `actual_value` and `actual_effect` additionally require 0 ≤ f ≤ 1. For an arbitrary rational f on the finite carrier, decompose it as the finite sum of singleton indicators weighted by their signed scores. Each indicator is integrable under the probability law. Linearity and the atom formula give the signed identity on the same prefix law. This extension is a paper argument here.
- `ex:C33-state-mark` `24ebe67b6027f289` — Two constant but distinct actions on the same singleton state have identical state prefixes. At any positive horizon the first-action event separates their marked records with total variation 1. No state score reconstructs that action across both models.
- `prop:C33-two-leg` `8128ec2b3d3499c9` — Hold the property, feasible interpretation and nonempty domain fixed. Uniform absolute errors εᵦ and εⱼ cost at most their sum in the absolute treatment contrast and in its infimum. The triangle inequality gives the pointwise bound in [two_actual_legs](../../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean). Taking the common lower bound over all starts works even without an attained minimum.

### [C34 · Physical time](../../paper2/next-edition-candidate/sections/C34.tex)

- `ex:C34-switcher` `6ac855ab35c33f03` — Start at zero with symmetric rate a > 0. At t ≥ 0 the jump count is Poisson with mean at. Summing even counts gives (1 + exp(−2at))/2. Remaining at zero throughout requires no jumps, of probability exp(−at). The gap is (1 − exp(−at))²/2. [actual_endpoint_enclosure](../../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean) bounds an endpoint expectation under truncation hypotheses. The closed form and the no-exit event require the separate parity argument.
- `prop:C34-absolute` `b87ba1fcfd13ea3a` — For l ≤ v ≤ u, bound the magnitude below by the distance from zero to [l,u] and above by the larger endpoint magnitude. [absolute_enclosure](../../PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean) handles one interval. For a finite nonempty set, take the minimum lower bound over every start and use a minimizer of the upper bounds as the witness for `minimum_bounds`. Minimizing over a sampled subset can raise the lower bound incorrectly.
- `prop:C34-holding` `b62b03fb2096b4a6` — For measurable deterministic dwell δ ≤ d ≤ M with δ > 0, arrival n is at least (n+1)δ. At an arrival include the successor. Staying in measurable Q through t ≥ 0 is equivalent to all states through the arrival count lying in Q. [ExtendedClock/Scope](../../PermanssonResearch/ContinuousTime/ExtendedClock/Scope.lean) splits this across `arrival_lower`, `nonexplosion`, `through_iff` and `measurable_through`. [HoldingLaw](../../PermanssonResearch/ContinuousTime/ExtendedClock/HoldingLaw.lean) adds `measurable_path` and `physicalLaw_probability` for a probability source. The retention event is checked on the source space. Coordinate measurability alone would not justify an arbitrary uncountable intersection on path space.

### [C35 · Information and control](../../paper2/next-edition-candidate/sections/C35.tex)

- `prop:C35-filter` `0d80feb9b991128f` — In the finite transition-first convention the sensor reads the successor. For each action-observation word the forward endpoint vector equals likelihood times posterior, including zero mass on a null branch. [forward_belief](../../PermanssonResearch/ReverseSolver/BeliefFilter.lean) gives this factorization. [chronological_filtered_endpoint](../../PermanssonResearch/ReverseSolver/BeliefChronology.lean) multiplies by the behavioral action weights to obtain the joint word and terminal atom. Factoring these weights out requires a controller using only the observed prefix.
- `ex:C35-none-zero` `651da243f9cdb4c2` — A legal action at each decision with zero terminal reward gives an attainable zero. With a decision remaining and two observationally indistinguishable supported states with disjoint menus, their intersection is empty. A probability distribution cannot give that intersection mass one. Keep the infeasible result distinct from zero.
- `prop:C35-complete` `eef1523b40b0f36a` — Switch explicitly to the observe-first rational model. For a nonempty action carrier, exact menus and `CompleteTreeChecks` on the same prior, reward, depth h, roots, value D and terminal row p, [checked_complete_law](../../PermanssonResearch/ApplicationBridge/BeliefLawReceiptV2.lean) constructs `CompleteLawGuarantee`. The selected policy is legal and attains D, every root-legal behavioral policy of length h+1 has value at most D and each entry of p equals the corresponding chronological terminal probability. The extra step implements the initial sensor. The structure names the conclusions. Its constructor needs `AdmittedExactly` as a separate premise.
- `prop:C35-countable` `29a5b6d90325d42f` — For nonempty countable menus with measurable feasibility sections and uniformly bounded measurable scores, replace infeasible scores by the first feasible score. The countable supremum v is measurable. Choose the least feasible index with score strictly above v − ε for ε > 0. [AdvancedControl/Scope](../../PermanssonResearch/PartialObservation/AdvancedControl/Scope.lean) separates `measurable_choose`, `choose_spec` and the bounded-score upper inequality `action_le_supremum`. Scores n/(n+1) show why exact attainment requires more.

### [C36 · Identification](../../paper2/next-edition-candidate/sections/C36.tex)

- `ex:C36-sign` `826324a46a96dc09` — In the specified two-model family with equal observation law and effects −1 and +1, the exact minimum magnitude is one. The interval hull contains zero. [checked_actual_bounds](../../PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean) bounds an accepted model at a given start under `BoundsCheck`. To use it here one would still have to supply both models, establish observational equivalence and check their membership. Direction and model probabilities remain unresolved.
- `prop:C36-coverage` `07a2301d89a13c66` — Given true structural membership and k registered false-exclusion events with individual probabilities ≤ αᵢ, finite subadditivity bounds the probability of any exclusion by Σαᵢ, without independence. [count_exclusion_bound](../../PermanssonResearch/Identification/FiniteCoverage.lean) specializes to count atoms with specified laws and budgets (nᵢ+1) times their thresholds. The proposition assumes the individual bounds. It cannot establish a sampling design or justify additional adaptive tests.
- `prop:C36-outer` `221a20edac3250d9` — For rational affine data in a bounded box, shift to z = x − l ≥ 0 and require Az ≤ b. [certified_outer_bounds](../../PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean) uses feasible rational witnesses and matching dual values for −c and c. Weak duality bounds every real competitor after restoring the offset and shift. `transfer_to_compatible_set` separately needs inclusion and one compatible witness. Neither outer optimizer needs to be compatible.

### [C37 · Evidence](../../paper2/next-edition-candidate/sections/C37.tex)

- `def:C37-subject` `0f70ed9d951274d8` — Bind the versioned request and interpretation, receipt, applicable generated proof, source and dependency closure, executable, execution attempt and authority mode. Each transformation requires an owner and independent correspondence check. Keep hypotheses conditional until discharged. This definition supplies no evidence that any particular run met those conditions.

## Primary comparisons and limits

These pointers use the [literature register](../../research/novelty/literature_register.v2.json) and its version-specific scope. They do not adjudicate priority.

| Scope | Primary comparison | Question to keep separate |
| --- | --- | --- |
| C32–33 | L08, Littman, Sutton and Singh, [Predictive Representations of State](https://pages.ucsd.edu/~rbelew/courses/readings/littmanSuttonSingh-nips01.pdf), equations 1–4 and Theorem 1 | A linear representation of action-conditional tests has a dimension bound. C32 assumes a stable partition and transports scheduled record scores. It supplies no minimal linear dimension or reconstruction of unobserved actions. |
| C34 | L05, Fox and Glynn, [Computing Poisson Probabilities](https://web.stanford.edu/~glynn/papers/1988/FG88.html), Proposition 1 and §§1–5 | Bounding Poisson truncation error is relevant to endpoint sums. A pathwise retention claim still needs the correct event. Finite-precision guarantees require their own hypotheses. |
| C35 | L11, [Partially Observable Total-Cost MDPs](https://arxiv.org/abs/1401.2168v2), §3, and L12, [Semi-Uniform Feller Transition Probabilities](https://arxiv.org/abs/2108.09232v6), §§4–6 | The finite word identity and measurable near-selection argument leave belief-kernel continuity, cost assumptions and existence of an optimal policy for general spaces separate. |
| C36 | L17, [Estimating Dynamic Models of Imperfect Competition](https://web.stanford.edu/~jdlevin/Papers/Dynamic.pdf), introduction and §2 | Policy and law estimation, then equilibrium restrictions, require inputs beyond a supplied compatible family. The register has only metadata for L16, so no coverage theorem is imported from it. |
| C37 | L13, [Contracts for System Design](https://doi.org/10.1561/1000000053), §2.1, equation 2.1 | Conditional guarantees explain why assumptions travel with a result. A specific execution and its authority still require direct evidence. |

## Historical comparison

**One concrete comparison across four earlier PDFs.** Theorem 7.3 uses a forced action of 1 and the limsup of time-averaged expected world coordinates. The [C27 witness](../../paper2/next-edition-candidate/sections/C27.tex) forces 0 and measures the probability of a world bit of 1 after one transition. In A the world ignores actions. In B it copies the action, so relative to a fair baseline the earlier signed change is +1/2 and the candidate's is −1/2. Both give the same absolute separation. Cite C27 as a variant and preserve both choices when reproducing the original. This extends the [existing comparison](../../research/novelty/prior_art_comparison.md) to the following supplied copies. Page numbers count PDF pages from one. The PDFs are external to this check's required inputs.

| Edition | Theorem and proof | SHA-256 of supplied PDF |
| --- | --- | --- |
| v0.1.3 | 12–13 | `b1eb0775457db6a09cec837dc3ec8f46e765e1f3ea45a5503022342da7a48da0` |
| v0.1.6 | 13 | `c9173e7dca3f889bd55aeb5de99e1ecf9684795e377e933a9041028a35c4a18e` |
| v0.1.7 | 16 | `f0d3872c780f1db1f62b6560edc35d592e3f10854710e118fdbbd9e336f66b81` |
| v0.1.8 | 16 | `24f7dd43c8996b6fc8bedf708704969ba2124e159783bbd2ded45db61525df54` |

**Eight open reconciliations.** The [catalogue](../../research/novelty/statement_catalog.v2.json) specifies the destinations. Each still needs a complete earlier source, a clause ledger including losses and corrections, and independent attribution of the comparison.

| Open record | Comparison still required |
| --- | --- |
| `PRIOR-012/requirement_1` | Compare v0.1.0 definitions with `def:C04-GR`, `def:C05-PR` and the premises and recovery direction in `thm:C06-embedding`. The later embedding alone cannot reconstruct the starting definition. |
| `PRIOR-012/requirement_2` | Map v0.1.0 representation, constitutive witnesses and exclusions to `thm:C05-representation`, `subsec:C05-witness` and C27. The four later PDFs do not establish the earliest protocol. |
| `PRIOR-013/requirement_2` | Carry the v0.1.3 witness difference above into `ex:bernoulli-factorization`. Check all remaining hypotheses, examples including `ex:periodic-original` and exclusions separately. |
| `PRIOR-014/requirement_2` | Compare v0.1.6 feedback and identification qualifications with `sub:C28:01` and `sub:C31:04`. Equal absolute separation does not imply equivalent feedback interpretations. |
| `PRIOR-015/requirement_2` | Compare v0.1.7 prose against v0.1.8 and record corrections separately from the proofread tests at `sub:C29:05` and C30. Agreement on Theorem 7.3 leaves the remaining corrections unresolved. |
| `PRIOR-050/requirement_1` | Inventory unique explanations, hypotheses, examples, corrections and links across guide drafts A–F and v0.9, v0.9.1, v0.9.2, v1.0, v1.1 and v1.1.1 against `sub:B:03`. |
| `PRIOR-050/requirement_2` | Map each earlier section through v1.1.1 to the current guide and source, recording merged, moved and dropped passages at `sub:O:02` and `sub:P:07`. Literal retention starts at v1.1.1. |
| `PRIOR-050/requirement_3` | Classify each earlier positive and negative result as completed or pending against `sub:C31:06` and `sub:P:01`. A module inventory cannot determine proof or execution status. |

The separate `PRIOR-040/requirement_4` clarification preserves the completion interval at `prop:completion-bounds`. It supplies no general distance theorem.

## Recheck

Run `python -B -m verification.research.next_edition_concordance` in a checkout containing the historical anchor. Run `python -B -m unittest verification.research.test_publication_semantic_review_v2` for this supplement. The latter checks the literal associations, source snapshot and open records. It cannot validate a mathematical argument or independently review the earlier PDFs.

Reviewed inputs SHA-256 `d90ea7773168e9d327ea7f6ab585b72370a939cfe1c7786d36eab4e79e0bbcf2`
