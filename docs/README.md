# Documentation index

[Home](../README.md) · [Paper PDF](../paper2/v2.1.0/Permansson_Regimes_v2.1.0.pdf) · [Reference PDF](reference/v2.1.0/Permansson_Reference_v2.1.0.pdf) · [Citations](../paper2/README.md#citation) · [Research archive](archive/README.md)

## Choose a reading path

You can read both books without installing anything. For calculations, choose
either a source checkout or the published Python package. Lean is needed for
compiling the proofs and replaying the examples in proof mode.

| Task | Where to start | What to check next |
| --- | --- | --- |
| Understand the distinction between GR and PR | [Follow an oscillating system](PROOF_GUIDE.md#follow-a-core-proof) | [Definitions](paper2/GLOSSARY.md) and [the intervention test](PROOF_GUIDE.md) |
| Try a calculation in a checkout | [Standard-library example](../README.md#try-an-exact-calculation) | [Why the margin stays positive](PROOF_GUIDE.md#r6-finite-state-histories) |
| Verify a result with the application | [Install 0.3.0](../apps/permansson/application-successor/README.md#install-the-published-release) | [Change an input and replay](APPLICATION_WALKTHROUGH.md#first-replay), then [try the 47 examples](APPLICATION_WALKTHROUGH.md#run-the-example-collection) |
| Find a theorem or check a proof | [Look up a numbered statement](archive/CLAIMS.md) | [Formalization scope](CURRENT_FORMALIZATION_MAP.md), [uniqueness](research/UNIQUENESS_CROSSWALK.md) and [Lean builds](RESEARCH_BUILD.md) |
| Assess a claim about observations | [Work through an identification example](research/EMPIRICAL_GUIDE.md) | [Input sources](../apps/permansson/application-successor/docs/DOMAIN_IMPORTS.md) and [case decisions](paper2/RESIDUAL_STATUS.md) |
| Compare papers | [Read the chronology](archive/README.md) | [Changes in the papers](archive/EDITION_CHANGES.md), [guide revisions](archive/GUIDE_HISTORY.md) and [source records](archive/SOURCES.md) |
| Reproduce or contribute | [Choose a checkout and check](VERIFYING_A_CHECKOUT.md#choose-the-check) | [Contributing](CURRENT_QUICKSTART.md#contributing), [operations](operations/README.md) and [advanced qualification](operations/UNIFIED_INTEGRATION_HANDOFF.md) |

## Current manuscript and reference — v2.1.0

The [15 December author preprint](../paper2/v2.1.0/README.md) extends the
November manuscript with [Chapters 32–37](UNIFIED_INTEGRATION.md#read-the-new-chapters).
The [technical guide](reference/v2.1.0/README.md) adds eight worked chapters
in [Volume G](reference/v2.1.0/unified_volume.md). For exact versions use the
[publication manifest](../paper2/v2.1.0/publication_manifest.json) and
[preprint BibTeX](../paper2/v2.1.0/CITATION.bib). The paper and the
[published software](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0)
have separate release records.

<a id="current-manuscript-and-source-documentation--v201"></a>

### Preserved reviewed manuscript — v2.0.1

The [20 November draft](../paper2/v2.0.1/README.md) has its own
[review report](../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Review_Report_2026-11-20.pdf)
and [BibTeX](../paper2/v2.0.1/CITATION.bib). Its [documentation](paper2/README.md)
connects the [sections](paper2/MATHEMATICAL_CROSSWALK.md) to
[earlier work](paper2/EARLIER_PAPER_CONCORDANCE.md) and [corrections](paper2/COMPATIBILITY_AND_CORRECTIONS.md).
The [addenda](../paper2/addenda/) and [9 December preview](../paper2/next-edition-candidate/README.md)
show how the next edition took shape. For the original discrete theory, use
[paper v0.1.8](../paper/README.md) and its [glossary](GLOSSARY.md).

## Earlier mathematical reference (proofread v1.1.1)

Read the [November PDF](reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf)
or [Markdown](reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md).
The [chapter map](reference/CHAPTER_SOURCE_CROSSWALK.md) and
[56 case routes](reference/CASE_SOURCE_CROSSWALK.md) link into a checkout.
Use the [historical comparison](archive/GUIDE_HISTORY.md) to recover the
original source where it has changed. See also the [module inventory](reference/MODULE_MANIFEST_v1.1.1.json),
[guide-to-paper map](paper2/GUIDE_TO_PAPER.md) and [December guide preview](reference/next-edition-candidate/README.md).

## Application tasks

- Choose a [native profile](UNIFIED_INTEGRATION.md#select-a-candidate-profile) or a [retained numerical profile](../apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md). Check [what the receipt records](../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md).
- [Validate a report](CURRENT_QUICKSTART.md#getting-started) with the draft reporting standard and [seven fixtures](../application/examples/README.md).
- [Review installed packages](../apps/permansson/application-successor/docs/REVIEWER_GUIDE.md), [qualify a release](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release) or [prepare an offline evaluation](../tools/offline_evaluation/README.md).

## Finite examples

These two standalone programs run from source. For each one the numeric mode
computes the result, while replay additionally checks a Lean proof.
See [supported inputs and evidence](paper2/APPLICATION_COMPATIBILITY.md#native-c10-and-c11).

| Interface | Supported input | Result on the example below |
|---|---|---|
| [C10 v0.1.0](../apps/permansson/closure-successor/README.md) | Frozen six-state model, its legal menu and both comparison starts | Selects `full` with optimum `1` |
| [C11 v0.2.0](../apps/permansson/closure-successor-c11/README.md) | One to six states, exact rational transition matrix and a Boolean descriptor | Finds two bottom classes with distinct stationary laws |

Use Bash with CPython 3.13 from the repository root. C11 alone makes no
claim about the strategic generator.

```bash
out=$(mktemp -d)
python3.13 -B apps/permansson/closure-successor/cli.py \
  apps/permansson/closure-successor/examples/frozen_six_state.json \
  --mode numeric --output "$out/c10"
python3.13 -B apps/permansson/closure-successor-c11/cli.py \
  apps/permansson/closure-successor-c11/examples/multiclass_three_state.json \
  --mode numeric --output "$out/c11"
cat "$out/c10/result.json" "$out/c11/result.json"
```

For Lean replay, start with a clean Git checkout and the pinned build, rerun
the block with a fresh directory outside the repository and replace both
`--mode numeric` flags with `--mode replay`. Check `lean_status` separately.
The [C10 metadata](../apps/permansson/closure-successor/VERSION.json) still carries its draft marker.

If a command reports an existing output, run the block from the first line
to create a fresh directory. For compiler errors, check the [toolchain and
build order](RESEARCH_BUILD.md) before repeating the replay.

## Reference map

For older project codes start with the [guide to the ledgers](LANE_READING_GUIDE.md).
The [research chronology](research/README.md) connects dated records to later
results, including [generalized dynamics](research/GENERALIZED_DYNAMICS_CROSSWALK.md).

### Report format

| Reference | What it answers |
|---|---|
| [Application Standard](../application/APPLICATION_STANDARD.md) | What must an application declare? |
| [Schema guide](../application/schemas/README.md) | How do the seven JSON schemas fit together? |
| [Validator reference](../application/validator/README.md) | What do options, output, hashes, and exit codes mean? |
| [Application boundary](CURRENT_QUICKSTART.md#application-boundary) | What does each verification layer establish? |

### Mathematics, source and verification

| Reference | What it answers |
|---|---|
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

### Finite applications and historical evidence

| Reference | What it answers |
|---|---|
| [C10 v0.1.0 proof-replay application](../apps/permansson/closure-successor/README.md) | Frozen six-state model only; exact arithmetic and real Lean replay, with unreconciled draft status metadata |
| [C11 v0.2.0 proof-replay application](../apps/permansson/closure-successor-c11/README.md) | Stationary laws for one to six states with rational probabilities |
| [Post-PR79 source/CI evidence index](../research/paper_closures/post_merge_79/source_ci_index.json) | Merged proof source, CI and reviewer-receipt provenance for the October 18 closure build |
| [Post-PR79 acceptance decisions](../research/paper_closures/post_merge_79/acceptance_decisions.json) | Historical 45-case acceptance status; later PRs need separately reconciled proof and acceptance evidence |
| [Accepted v0.2.0 research companion](../release/v0.2.0/README.md) | Accepted release `d8a4ffb5…`; exporter/research source argument `5822cdff…`; its own TeX/PDF, crosswalk and source-bound receipts |
| [v0.2.0 master implementation index](V020_IMPLEMENTATION_INDEX.md) | Dated October 16–17 anchor map and theorem scopes; not a live acceptance index for PRs #79–102 |

### Research by topic

| Reference | What it answers |
|---|---|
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

<a id="archives-are-not-onboarding-instructions"></a>

## Historical verification records

The [inventory comparison](archive/INVENTORY.md) explains how to reproduce
the document counts and compare this checkout with the preserved
[#164 inventory](DOCUMENTATION_INVENTORY.json).

The [provenance guide](../provenance/README.md) identifies preserved release records.
The [release-gate guide](../verification/v0.1.8_release_gate/README.md) distinguishes
Run 34 from historical Runs 31–33 and explains their external package requirements.
The [destructive-suite guide](../verification/destructive/suite/README_RERUN.md)
explains the compact Run 30 source fixture and unavailable legacy workpacks.

The v0.1.7 sketch and historical PASS reports remain unchanged as records of their
own stages. They do not redefine the frozen v0.1.8 paper, a later application contract,
or the current manuscript. The [version-lineage page](paper2/VERSION_LINEAGE.md) identifies the date and role of each preserved roadmap or contract.

The [September documentation review](DOCUMENTATION_REVIEW.md) retains its historical usability findings. The [November documentation review](paper2/DOCUMENTATION_REVIEW.md) records the v2.0.1 publication/navigation change and its actual checks. The [13 December review](DOCUMENTATION_REVIEW_2026-12-13.md) records the #162 audit. The [15 December release review](DOCUMENTATION_REVIEW_2026-12-15.md) records the new navigation, baseline inventory and evidence boundaries.
