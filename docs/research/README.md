# Research chronology and later source

[Documentation](../README.md) · [Current integration](../UNIFIED_INTEGRATION.md) · [Proof guide](../PROOF_GUIDE.md) · [Verification lanes](../../verification/research/README.md)

For the order of the papers read the [research archive](../archive/README.md).
For the mathematical implementation start here. The paper uses the
[#164 mathematical baseline](https://github.com/HMarcusWH/PermanssonLean/commit/80a093c892fbaca2f6f4e3fbd479c52ea95af561).
The [#165 merge](https://github.com/HMarcusWH/PermanssonLean/commit/399623db9407083eb9edebc9df31f9c349efe479)
contains the v2.1.0 edition and the source of [application 0.3.0](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0).
The [earlier integration record](../../research/post_v201/unified_integration/README.md)
follows the preview and its 0.2.0 candidate environment.

An OPEN, DRAFT or pending-build statement inside an older record describes that
record's source and scope. The links below identify later providers without
changing the original theorem hypotheses, receipts or acceptance decisions.

For the original lane records, start with the [guide to the ledgers](../LANE_READING_GUIDE.md). It traces [release evidence](../LANE_READING_GUIDE.md#recurrent-classes-and-execution) and [later bounded results](../LANE_READING_GUIDE.md#later-bounded-results) back to their sources.

## Current reading and execution routes

| Purpose | Route |
|---|---|
| Trace a numbered result and its assumptions | [Statement guide](../archive/CLAIMS.md) and [proof guide](../PROOF_GUIDE.md) |
| Check what observations tell you | [Identification and source timing](EMPIRICAL_GUIDE.md) |
| Current integrated source and application modes | [Unified map](../UNIFIED_INTEGRATION.md) and [47-case runner](../APPLICATION_WALKTHROUGH.md#run-the-example-collection) |
| Current paper and formalization scope | [Author preprint v2.1.0](../../paper2/v2.1.0/README.md), [reference](../reference/v2.1.0/README.md) and [current scope map](../CURRENT_FORMALIZATION_MAP.md) |
| Ordinary source and native release checks | [Checks by purpose](../VERIFYING_A_CHECKOUT.md#choose-the-check) and [native installed qualification](../VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release) |
| Full-portfolio, foundation and historical-case execution | [Advanced order](../operations/UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order) and [environment preparation](../operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment) |
| Generalized dynamics before the unified candidate | [N00–N17 crosswalk](GENERALIZED_DYNAMICS_CROSSWALK.md) and [composition chronology](../../research/post_v201/composition/README.md) |
| Which object a uniqueness theorem concerns | [Uniqueness crosswalk](UNIQUENESS_CROSSWALK.md) |
| Reviewed November statements | [Mathematical crosswalk](../paper2/MATHEMATICAL_CROSSWALK.md), [guide-to-paper map](../paper2/GUIDE_TO_PAPER.md), [edition's residual ledger](../paper2/RESIDUAL_STATUS.md) |
| Mathematical correspondence and corrections | [v2.1.0 source index](../../paper2/v2.1.0/indices/source_crosswalk.json), preserved [candidate corrections](../paper2/CANDIDATE_CORRECTIONS.md), [novelty/review index](../../research/novelty/README.md) and [Volume G](../reference/v2.1.0/unified_volume.md) |
| Earlier attempts and their exact source | [Dated observations](../../research/post_v201/unified_integration/observations/README.md) |

## Later bounded providers

These are source routes, not new independent acceptance or compiler receipts.
Read the exact declaration type and quantify over its stated model, state,
policy, information, clock and comparison domains. Manuscript topic numbers in
this table refer to reviewed v2.0.1; guide chapter numbers use another namespace.

| Earlier lane and manuscript topic | Later provider | Scope to retain |
|---|---|---|
| [E1](../LANE_E1_APPROX_QUOTIENT.md), C16 | [GeometricQuotient](../../PermanssonResearch/Quotient/GeometricQuotient.lean), `approxQuotient_prefix_tv_le_geometric`; [GeometricMargin](../../PermanssonResearch/Quotient/GeometricMargin.lean) | Actual common-part construction and `CountableOrCountablyGenerated` assumptions. Positive margin still requires the separate original GR and grounding gates. |
| [A3](../LANE_A3_CONTRACTIVE.md), C14–C15 | [FirstMomentKantorovichDuality](../../PermanssonResearch/Probability/FirstMomentKantorovichDuality.lean), [FirstMomentInvariant](../../PermanssonResearch/Perturbation/FirstMomentInvariant.lean) | First-moment KR on separable Borel pseudometric spaces; invariant existence/uniqueness and convergence on complete separable Borel metric spaces for first-moment-preserving globally contracting kernels. The older arbitrary-pseudometric dual-only theorem retains its original scope. |
| [F1](../LANE_F1_MULTIAGENT_PROTOCOLS.md), C24 | [FiniteProductProtocols](../../PermanssonResearch/MultiAgent/FiniteProductProtocols.lean), [multi-agent providers](../../PermanssonResearch/MultiAgent), [FeasibleAnchors](../../PermanssonResearch/MultiAgent/FeasibleAnchors.lean) | Finite indexed products and selected-player replacement, with explicit coordinate/product assumptions. Measurable products, private/endogenous clocks, strictness and feasibility have separate interfaces. |
| [D2](../D2_RESIDENCE_OBJECTIVE.md), C17/C19 | [CompactResidenceMonitor](../../PermanssonResearch/ReverseSolver/CompactResidenceMonitor.lean), [solver providers](../../PermanssonResearch/ReverseSolver) | Capped monitor and contiguous-block/event equivalence. Randomized, risk and rectangular-game results have their own objective and information/nature timing; compactness does not establish a general minimal-state reduction. |
| [X1](../LANE_X1_COMMONS.md), C23 | [ExactMargins](../../PermanssonResearch/X1/ExactMargins.lean), [FullStrategyCertificate](../../PermanssonResearch/X1/FullStrategyCertificate.lean) | Six exact margins and full behavioral-history verification for the declared nonanticipating information class and scalar discounted finite-trace payoff. Exploratory comparison design, leakage and original negative GR gates remain explicit. |

The [historical implementation index](../V020_IMPLEMENTATION_INDEX.md) retains
the original persistent anchors and 17 October accepted-source table. Its OPEN
rows must be read alongside these later bounded developments rather than
interpreted as a December census of missing source.

## Historical lane records

| Family | Preserved or dated record | How to read its status |
|---|---|---|
| Original discrete core | [Formalization map](../FORMALIZATION_MAP.md), [original paper manifest](../PAPER_VERIFICATION_MANIFEST.md) | Frozen v0.1.8 coverage through Proposition 8.1; later research is separate. |
| CQ1 finite persistence and transport | [Finite path bridge](../CQ1_FINITE_PATH_BRIDGE.md), [constitutive certificate](../CQ1_FINITE_CONSTITUTIVE_CERTIFICATE.md), [certificate transport](../CQ1_CERTIFICATE_TRANSPORT.md) | Original staged interfaces, with separate baseline and intervention error terms. The transport page's unmerged/planned wording belongs to its original checkpoint. |
| D0 frozen menu | [D0 record](../D0_FROZEN_MENU.md) | Protected bytes; one menu member is frozen for the horizon. |
| D1 feedback/nonstationary | [Controlled kernel](../D1_CONTROLLED_KERNEL.md), [Bellman](../D1_BELLMAN.md), [rational](../D1_NONSTATIONARY_RATIONAL.md), [typed](../D1_TYPED_NONSTATIONARY.md) | Protected PR #45–48 snapshots; future-work and compilation wording retain that date. |
| D1 history dependent | [Rational/history](../D1_HISTORY_DEPENDENT.md), [typed/history](../D1_TYPED_HISTORY_DEPENDENT.md) | Protected PR #49–50 snapshots; history policies form a different class from D0. |
| A/B perturbation and grammar | [A2](../LANE_A2_PRIMITIVE_TV.md), [A3](../LANE_A3_CONTRACTIVE.md), [partition grammar](../LANE_B_PARTITION_GRAMMAR_CONSTITUTION.md), [B2 sequential effects](../LANE_B2_SEQUENTIAL_EFFECTS.md) | PR #51/#64/#65/#73 development records, with declared hypotheses and later sources above. |
| C1–C3 occupation/GR | [Absorbing families](../LANE_C_ABSORBING_REGIME_FAMILIES.md), [recurrent classes](../LANE_C_RECURRENT_CLASSES.md), [exact GR characterization](../LANE_C_EXACT_GR_CHARACTERIZATION.md) | Retain conditional and subsequently discharged stages; an old DRAFT banner is not the current merge state. |
| C4–C9 finite execution | [Six-state precision](../LANE_C4_SIX_STATE_PRECISION.md), [sharp family](../LANE_C5_SHARP_FAMILY.md), [typed observed response](../LANE_C6_TYPED_OBSERVED_RESPONSE.md), [finite-event response](../LANE_C7_FINITE_EVENT_RESPONSE.md), [support graph](../LANE_C8_SUPPORT_GRAPH_CONSTITUTION.md), [menu synthesis](../LANE_C9_CERTIFIED_MENU_SYNTHESIS.md) | Historical PR #57–59 draft and checkpoint observations remain dated; C9 explicitly separates merged and superseded stages. |
| C10 | [Execution ledger](../LANE_C10_EXACT_CONSTITUTIVE_EXECUTION.md), [release evidence](../C10_RELEASE_EVIDENCE.md), [immutable audited specification](../PR61_C10_Exact_Constitutive_Execution_Spec_v1.1_AUDITED.md) | Original source hashes, specification blob and artifact identities stay intact. The recorded ephemeral artifact expired on 13 November 2026; its old download availability is not asserted. |
| C11 | [Stationary-class ledger](../LANE_C11_CLASS_STATIONARY_CERTIFICATION.md), [native application](../../apps/permansson/closure-successor-c11/README.md) | The research tool's 12-state scope and native CLI's six-state budget are distinct. |
| C-Exit | [Routing](../LANE_C_EXIT_ROUTING.md), [switching](../LANE_C_EXIT_SWITCHING.md), [restart](../LANE_C_EXIT_RESTART.md), [random entry](../LANE_C_EXIT_RANDOM_ENTRY.md) | Stacked-branch and author-gate instructions belong to their original PR stage. Preserve the quoted #68 plan and later C69/C70 evidence. |
| E1/F1/D2/X1 | [E1](../LANE_E1_APPROX_QUOTIENT.md), [F1](../LANE_F1_MULTIAGENT_PROTOCOLS.md), [D2](../D2_RESIDENCE_OBJECTIVE.md), [X1](../LANE_X1_COMMONS.md) | Original linear/two-player/finite-objective/exploratory checkpoints, with later providers and their qualifications above. |

## Plans, closure packages and acceptance

The [October mathematical integration spec](../PERMANSSON_V020_MATHEMATICAL_INTEGRATION_SPEC.md),
[research architecture](../PERMANSSON_RESEARCH_ARCHITECTURE.md),
[future-theory roadmap](../FUTURE_THEORY_ROADMAP.md),
[v0.2.0 proof ledger](../V020_RESEARCH_PROOF_LEDGER.md) and
[hardening programme](../V020_HARDENING.md) retain their dated scope. The
[closure overview](../../research/paper_closures/READING_GUIDE.md) links the exact
historical specification package and later reconciliations.

The 42-contract atlas, original 45-case local-evidence ledger and later 56-case
review dossier count different objects. `LOCAL_EVIDENCE_COMPLETE` does not
constitute an independent case acceptance. The current dossier retains 15
pending, 30 partial-scope and 11 source-present/review-pending decisions. Use the
[historical-case intake](../operations/HISTORICAL_CASE_REVIEW_V2.md) and actual
selected-source exports for a new review. A documentation refresh changes none
of those historical decisions.

### Archived companion documentation

The [earlier v0.2.0 publication candidate](../../archival/v0.2.0/publication-candidate/README.md)
retains its original review role. The [embedded archival-tooling guide](../../archival/v0.2.0/supplement-1/tooling/archival/v0.2.0/README.md)
is part of the frozen supplement's reproduction context. Their instructions
apply to those packages; current source work follows the handoff above.
