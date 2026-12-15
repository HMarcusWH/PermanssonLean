# Documentation index

[Repository home](../README.md) · [Paper v2.1.0](../paper2/v2.1.0/README.md) · [Reference v2.1.0](reference/v2.1.0/README.md) · [Version lineage](paper2/VERSION_LINEAGE.md) · [Release guide](../release/unified-v2.1.0/README.md)

Start with the current guides below. The repository also preserves earlier
papers, implementation plans, audit reports and verification logs. The
[documentation inventory](DOCUMENTATION_INVENTORY.json) classifies every text
document at the merged #164 baseline; the [release documentation review](DOCUMENTATION_REVIEW_2026-12-15.md)
states which current routes were updated and which records retain their original
scope.

## Choose a reading path

| I want to… | Start here | Then check |
|---|---|---|
| Understand what distinguishes GR from PR | [An oscillating system and an intervention](PROOF_GUIDE.md#follow-a-core-proof) | [Reviewed definitions](paper2/GLOSSARY.md) and [formalization ledger](FORMALIZATION_MAP.md) |
| Read the current integrated paper | [Author preprint v2.1.0](../paper2/v2.1.0/README.md) | [Reference v2.1.0](reference/v2.1.0/README.md), [chapter map](UNIFIED_INTEGRATION.md#read-the-new-chapters) and [current formalization scope](CURRENT_FORMALIZATION_MAP.md) |
| Reproduce the packaged V2 examples | [47-case runner](APPLICATION_WALKTHROUGH.md#run-the-example-collection) | [Receipt semantics](../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md) and [native installed qualification](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release) |
| Calculate a result and test a changed input | [Application walkthrough](APPLICATION_WALKTHROUGH.md) | [20 profiles and examples](UNIFIED_INTEGRATION.md#select-a-candidate-profile) and [proof guide](PROOF_GUIDE.md#trace-a-calculation-to-the-theorem) |
| Install an application release | [Installation and quick start](../apps/permansson/application-successor/README.md#quick-start) | [Native release guide](../release/unified-v2.1.0/README.md), [26 retained numeric profiles](../apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md) and [reviewer guide](../apps/permansson/application-successor/docs/REVIEWER_GUIDE.md) |
| Replay a native finite proof | [C10 intervention](../apps/permansson/closure-successor/README.md) or [C11 stationary families](../apps/permansson/closure-successor-c11/README.md) | [Supported inputs and evidence](paper2/APPLICATION_COMPATIBILITY.md#native-c10-and-c11) |
| Validate an application report | [Setup and first example](CURRENT_QUICKSTART.md#getting-started) | [Seven fixtures](../application/examples/README.md), [standard](../application/APPLICATION_STANDARD.md) and [validator](../application/validator/README.md) |
| Build or review mathematics | [Current formalization map](CURRENT_FORMALIZATION_MAP.md), [proof guide](PROOF_GUIDE.md) and [Lean builds](RESEARCH_BUILD.md) | [Generalized dynamics](research/GENERALIZED_DYNAMICS_CROSSWALK.md), [uniqueness](research/UNIQUENESS_CROSSWALK.md) and [remaining obligations](UNIFIED_INTEGRATION.md#what-remains-to-verify) |
| Reproduce, operate or contribute | [Checks by purpose](VERIFYING_A_CHECKOUT.md#choose-the-check) | [Release operations](operations/README.md), [advanced qualification handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md) and [contribution guidance](CURRENT_QUICKSTART.md#contributing) |
| Understand a historical OPEN or DRAFT statement | [Research chronology and later providers](research/README.md) | [Guide to dated ledgers](LANE_READING_GUIDE.md) and [current verification lanes](../verification/research/README.md) |
| Evaluate outside the source checkout | [Offline delivery guide](../tools/offline_evaluation/README.md) | Exact qualified source/artifact pins and the kit's receipt summary |

<a id="current-manuscript-and-source-documentation--v201"></a>

## Current manuscript and reference — v2.1.0

The [v2.1.0 paper](../paper2/v2.1.0/README.md) and
[v2.1.0 reference guide](reference/v2.1.0/README.md) are the current integrated
reading route. Their [publication manifest](../paper2/v2.1.0/publication_manifest.json)
records the document bytes and source inputs. The paper is an author preprint;
its publication does not supply independent scholarly or historical-case
acceptance. See the [release guide](../release/unified-v2.1.0/README.md) for
application and publication versions and the [formalization map](CURRENT_FORMALIZATION_MAP.md)
for the mathematical scope.

### Preserved reviewed manuscript — v2.0.1

The [reviewed November manuscript](../paper2/README.md) has its own
[publication manifest](../paper2/v2.0.1/PUBLICATION_MANIFEST.json).
Use its [reading routes](paper2/GETTING_STARTED.md), [section map](paper2/MATHEMATICAL_CROSSWALK.md),
[earlier-paper concordance](paper2/EARLIER_PAPER_CONCORDANCE.md),
[corrections](paper2/COMPATIBILITY_AND_CORRECTIONS.md), [application map](paper2/APPLICATION_COMPATIBILITY.md)
and [residual ledger](paper2/RESIDUAL_STATUS.md) for that edition.

Subsequent work includes [approximate equilibrium](../paper2/addenda/approximate-equilibrium-v0.1.0/README.md),
[generalized dynamics](../paper2/addenda/generalized-dynamics-candidate/README.md)
and the [December integration candidate](UNIFIED_INTEGRATION.md).
For the frozen original, see the [v0.1.8 paper](../paper/README.md) and
[historical glossary](GLOSSARY.md).

## Earlier mathematical reference (proofread v1.1.1)

Use the [46-chapter guide](reference/README.md), its [PDF](reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf)
or [preserved Markdown](reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md)
with the [chapter-to-source map](reference/CHAPTER_SOURCE_CROSSWALK.md),
[guide-to-paper map](paper2/GUIDE_TO_PAPER.md), [56 case routes](reference/CASE_SOURCE_CROSSWALK.md)
and [pinned inventory](reference/MODULE_MANIFEST_v1.1.1.json). For the extended
54-chapter candidate, use the [new guide](reference/next-edition-candidate/README.md)
and [its source catalog](reference/next-edition-candidate/source_catalog.json).

## Reference map

| Reference | What it answers |
|---|---|
| [Application Standard](../application/APPLICATION_STANDARD.md) | What must an application declare? |
| [Schema guide](../application/schemas/README.md) | How do the seven JSON schemas fit together? |
| [Validator reference](../application/validator/README.md) | What do options, output, hashes, and exit codes mean? |
| [Application boundary](CURRENT_QUICKSTART.md#application-boundary) | What does each verification layer establish? |
| [Current formalization map](CURRENT_FORMALIZATION_MAP.md) | Which parts are the frozen core, later Lean research, executable application claims and separately open scientific obligations? |
| [Original v0.1.8 formalization map](FORMALIZATION_MAP.md) | Which original definitions and theorems belong to the frozen core? Its completion boundary and historical milestone record retain their original scope. |
| [Paper verification manifest](PAPER_VERIFICATION_MANIFEST.md) | Which snapshot, artifacts, and runs belong to v0.1.8? |
| [Release metadata](releases/v0.1.8.json) | What are the machine-readable release identifiers? |
| [Future theory roadmap](FUTURE_THEORY_ROADMAP.md) | Which directions are research, not v0.1.8 results? |
| [v0.2.0 mathematical integration contract](PERMANSSON_V020_MATHEMATICAL_INTEGRATION_SPEC.md) | Full new equations, hypotheses, proofs-to-build, Lean targets, counterexamples and release conditions |
| [Next-generation research architecture](PERMANSSON_RESEARCH_ARCHITECTURE.md) | How are lanes A/B/C/D specified, wired, proved and independently tested? |
| [Research library build guide](RESEARCH_BUILD.md) | December source coverage, manuscript pin and earlier compiler checkpoints |
| [Research chronology and source crosswalk](research/README.md) | Historical lane records, later bounded providers, protected snapshots and current replay routes |
| [Research verification index](../verification/research/README.md) | Ordinary regression, native release qualification and separately selected portfolio, historical-case and host-dependent execution |
| [Current operations index](operations/README.md) | Current 26-workflow owner-engineering profile, historical 25-workflow handoffs, inactive 30-workflow proposal, observed CI and separate enforcement/review boundaries |
| [C10 v0.1.0 proof-replay application](../apps/permansson/closure-successor/README.md) | Frozen six-state model only; exact arithmetic and real Lean replay, with unreconciled draft status metadata |
| [C11 v0.2.0 proof-replay application](../apps/permansson/closure-successor-c11/README.md) | Reified 1–6-state rational stationary families; not a strategic or empirical certificate |
| [Post-PR79 source/CI evidence index](../research/paper_closures/post_merge_79/source_ci_index.json) | Merged proof source, CI and reviewer-receipt provenance for the October 18 closure build |
| [Post-PR79 acceptance decisions](../research/paper_closures/post_merge_79/acceptance_decisions.json) | Historical 45-case acceptance status; later PRs need separately reconciled proof and acceptance evidence |
| [Accepted v0.2.0 research companion](../release/v0.2.0/README.md) | Accepted release `d8a4ffb5…`; exporter/research source argument `5822cdff…`; its own TeX/PDF, crosswalk and source-bound receipts |
| [v0.2.0 master implementation index](V020_IMPLEMENTATION_INDEX.md) | Dated October 16–17 anchor map and theorem scopes; not a live acceptance index for PRs #79–102 |
| [X1 same-world commons](LANE_X1_COMMONS.md) | Both-player exact incentive certificates, typed equilibrium/learner models with identical P, leaking replete region, proved distinct descriptor occupation laws, killed persistence and explicit comparison-design limits |
| [F1 multi-agent protocols](LANE_F1_MULTIAGENT_PROTOCOLS.md) | Crosswalk for F1: two-player conditional-product subclass, strict opponent-locking, V20.29 metric bounds, MA1 and MA3 witnesses, and the open strict MA2 boundary |
| [E1 approximate quotients](LANE_E1_APPROX_QUOTIENT.md) | Crosswalk for E1: general event-TV calculus, linear finite-prefix bound for approximate type-respecting quotients, margin comparison, leakage counterexample |
| [A3 conditional dual-form robustness](LANE_A3_CONTRACTIVE.md) | Crosswalk for A3: conditional dual-form distance calculus, assumed invariant laws and four-law margin factorization, bundled survival counterexample, TV conversion firewall |
| [C-Exit E random-entry occupation](LANE_C_EXIT_RANDOM_ENTRY.md) | Crosswalk for C70: finite-prefix deletion estimate, a.s. and in-probability occupation after random entry, scoped Proposition 4.2f |
| [D2 finite residence objectives](D2_RESIDENCE_OBJECTIVE.md) | Literal reach-and-stay events, genuine typed finite-path evaluation, finite-history optimization, robust-order and hard-risk boundaries |
| [v0.2.0 research proof ledger](V020_RESEARCH_PROOF_LEDGER.md) | What is implemented in proposed v0.2.0, what passed at a specific commit, and which proof/empirical gates remain open? |
| [A2 primitive-kernel perturbation](LANE_A2_PRIMITIVE_TV.md) | Which bounded typed alpha/world/update errors imply a finite constitutive margin under matched interventions? Merged PR #64 on main; consult exact-commit proof evidence. |
| [B2 four-corner sequential effects](LANE_B2_SEQUENTIAL_EFFECTS.md) | Source and tests for scoped joint effects and conditional margins; PR #65 merged, with exact theorem hypotheses governing scope |
| [C-Exit destination routing research](LANE_C_EXIT_ROUTING.md) | First-exit destination submeasure and QSD routing; PR #66 merged, with later C-Exit work in separate PRs |
| [C10 exact rational execution ledger](LANE_C10_EXACT_CONSTITUTIVE_EXECUTION.md) | How do exact absorption, original constitutive margins, checked receipts and release gates fit together? |
| [C10 source-bound release evidence](C10_RELEASE_EVIDENCE.md) | How is the six-state literal proof bound to the exact PR source, synthetic merge, specification and receipt? |
| [C11-A rational stationary-class certification](LANE_C11_CLASS_STATIONARY_CERTIFICATION.md) | How are complete exact stationary class receipts related to genuine typed C2 occupation laws? |
| [CQ-1 finite-path bridge](CQ1_FINITE_PATH_BRIDGE.md) | Bounded finite-horizon property/TV foundations and their limits |
| [CQ-1 finite constitutive certificate](CQ1_FINITE_CONSTITUTIVE_CERTIFICATE.md) | Second CQ-1 stage, with its own assumptions and proof limits |
| [CQ-1 certificate transport](CQ1_CERTIFICATE_TRANSPORT.md) | Third CQ-1 stage: scoped model-error certificate transfer |
| [D0 frozen-menu reverse solver](D0_FROZEN_MENU.md) | Finite-menu rational optimization and conditional typed bridge |
| [D0-B rational evaluator and certification](D0_FROZEN_MENU.md#d0-b-theorem-inventory-pr-40) | The exact historical D0-B theorem inventory and conditional limit |

## Archives are not onboarding instructions

The [provenance guide](../provenance/README.md) identifies preserved release records.
The [release-gate guide](../verification/v0.1.8_release_gate/README.md) distinguishes
Run 34 from historical Runs 31–33 and explains their external package requirements.
The [destructive-suite guide](../verification/destructive/suite/README_RERUN.md)
explains the compact Run 30 source fixture and unavailable legacy workpacks.

The v0.1.7 sketch and historical PASS reports remain unchanged as records of their
own stages. They do not redefine the frozen v0.1.8 paper, a later application contract,
or the current manuscript. The [version-lineage page](paper2/VERSION_LINEAGE.md) identifies the date and role of each preserved roadmap or contract.

The [September documentation review](DOCUMENTATION_REVIEW.md) retains its historical usability findings. The [November documentation review](paper2/DOCUMENTATION_REVIEW.md) records the v2.0.1 publication/navigation change and its actual checks. The [13 December review](DOCUMENTATION_REVIEW_2026-12-13.md) records the #162 audit. The [15 December release review](DOCUMENTATION_REVIEW_2026-12-15.md) records the new navigation, baseline inventory and evidence boundaries.
