# PermanssonLean

**When does a persistent pattern depend on how people or agents make decisions?**

PermanssonLean studies this question with mathematical models, Lean proofs and
executable checks. A **Generated Regime (GR)** describes a persistent process.
A **Permansson Regime (PR)** also depends on a specified strategic component
in a way that can be tested by intervention.

For example, a system can alternate between two states forever and still spend
half its time in each. That observation tells us about long-run occupation.
To test what sustains it, we need to specify which decision rule we can replace,
what stays fixed and which outcomes we will compare. The [proof guide](docs/PROOF_GUIDE.md)
follows this example and a counterexample through the Lean source.

[Documentation](docs/README.md) · [Paper v2.1.0](paper2/v2.1.0/README.md) · [Reference v2.1.0](docs/reference/v2.1.0/README.md) · [Run an example](docs/APPLICATION_WALKTHROUGH.md) · [Release guide](release/unified-v2.1.0/README.md)

## Start here

This release source brings together the **0.3.0 native application**, the
**v2.1.0 author preprint** and its **v2.1.0 technical reference**. It follows
the merged [PR #164](https://github.com/HMarcusWH/PermanssonLean/pull/164)
baseline [`80a093c8`](https://github.com/HMarcusWH/PermanssonLean/commit/80a093c892fbaca2f6f4e3fbd479c52ea95af561).
The [release guide](release/unified-v2.1.0/README.md) identifies the application
and publication artifacts, their manifests and the steps for checking a tagged
build. A source checkout, a CI run and a published artifact each have their own
identity.

The application retains the 26 exact numeric profiles and includes the unified
interface's 20 profiles, 30 profile/mode pairs and 47 examples. The two interfaces
overlap; these counts do not represent 46 independent capabilities. The
[capability map](docs/UNIFIED_INTEGRATION.md#select-a-candidate-profile) explains
the modes and their limits. Independent scholarly review, historical case
acceptance and aggregate external-provider qualification retain their separate
status.

| Goal | Start with |
|---|---|
| Understand the framework | [Reading routes](docs/paper2/GETTING_STARTED.md) and [glossary](docs/paper2/GLOSSARY.md) |
| Read the current paper and reference | [Author preprint v2.1.0](paper2/v2.1.0/README.md) · [Technical reference v2.1.0](docs/reference/v2.1.0/README.md) · [Chapter map](docs/UNIFIED_INTEGRATION.md#read-the-new-chapters) |
| Install an application release | [Package installation](apps/permansson/application-successor/README.md#install-the-published-release), [native release scope](release/unified-v2.1.0/README.md) and [26 retained exact profiles](apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md) |
| Run the unified interface | [List or reproduce the 47 examples](docs/APPLICATION_WALKTHROUGH.md#run-the-example-collection), [work through a receipt](docs/APPLICATION_WALKTHROUGH.md#1-select-one-request) or choose from [20 profiles](docs/UNIFIED_INTEGRATION.md#select-a-candidate-profile) |
| Check a theorem or an application report | [Trace a proof](docs/PROOF_GUIDE.md) or [validate a report](#draft-application-reporting-standard) |
| Review or contribute | [Checks by purpose](docs/VERIFYING_A_CHECKOUT.md#choose-the-check) · [Operations](docs/operations/README.md) · [How to contribute](docs/CURRENT_QUICKSTART.md#contributing) |
| Trace an older claim to later work | [Research chronology and bounded successors](docs/research/README.md) · [Verification lanes](verification/research/README.md) |
| Prepare a standalone evaluation | [Offline evaluation kit](tools/offline_evaluation/README.md) and its source/artifact prerequisites |

## Try an exact calculation

From the repository root, run this example with Python 3.12 or 3.13. It uses
the standard library and writes the result to standard output.

```bash
python3 -B paper2/v2.1.0/computations/unified_exact.py
```

Look for `one_leg_loss` of `271/1000` and `two_leg_margin_lower` of `229/500`.
In the [three-step example](paper2/v2.1.0/sections/C33.tex),
both the baseline and intervention can change under approximation. Each
can cost up to `271/1000`, leaving a guaranteed margin of at least
`1 − 2 × 271/1000 = 229/500`. The [proof guide](docs/PROOF_GUIDE.md#r6-finite-state-histories)
explains the assumptions behind that inequality. For a separate two-step
example with a replayable result, follow the [application walkthrough](docs/APPLICATION_WALKTHROUGH.md).

## Repository architecture and version boundaries

The strategic generator `G = (α, U)` supplies action selection and strategic
updating. One step selects an action with `α`, advances the world with `P`
and updates the strategic state with `U`. The resulting joint process is the
object being classified. A claim about a real system also needs evidence
that the model, interventions and observations represent that system.

| Component | What it covers |
|---|---|
| [PermanssonLean](PermanssonLean.lean) | Frozen discrete formalization of **Permansson Regimes: A General Framework for Strategic Dynamics Beyond Equilibrium v0.1.8** through Proposition 8.1. The [ledger](docs/FORMALIZATION_MAP.md#completion-boundary) specifies the exclusions. The Lake package version remains `0.1.0`. |
| [PermanssonResearch](PermanssonResearch.lean) | Separate Lean library for later mathematics, including [generalized dynamics](docs/research/GENERALIZED_DYNAMICS_CROSSWALK.md) and [receiving proofs](docs/PROOF_GUIDE.md). The [accepted research companion v0.2.0](release/v0.2.0/README.md) describes an earlier subset. |
| [Application Standard](application/README.md) | Draft v0.1.0 reporting contract for theory v0.1.8. Its validator checks declared structure and consistency. |
| [Executable applications](apps/permansson/) | The [0.3.0 native package](apps/permansson/application-successor/README.md), retained [numeric scope](apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md), separate [C10/C11 replay](#two-supported-proof-replay-applications) and [unified profile map](docs/UNIFIED_INTEGRATION.md). |
| [Verification](verification/README.md) | Historical replays, exact calculations, tests and source-preservation checks. Use the [checkout guide](docs/VERIFYING_A_CHECKOUT.md) to select a check. |

## Build the Lean libraries

From the repository root, use elan with the checked-in [Lean 4.34.0 toolchain](lean-toolchain)
and [dependency revisions](lake-manifest.json).

```bash
lake exe cache get
lake build
lake build PermanssonResearch
```

The default target builds the frozen core. The last command builds the research
root. Keep the dependency pins intact for reproduction. The [build guide](docs/RESEARCH_BUILD.md)
distinguishes current source coverage from dated compiler runs.

## Two supported proof-replay applications

<a id="c10-frozen-six-state-strategic-intervention-replay-v010"></a>
<a id="c11-finite-rational-stationary-family-replay-v020"></a>

| Interface | Supported input | Result on the example below |
|---|---|---|
| [C10 v0.1.0](apps/permansson/closure-successor/README.md) | Frozen six-state model, its legal menu and both comparison starts | Selects `full` with optimum `1` |
| [C11 v0.2.0](apps/permansson/closure-successor-c11/README.md) | One to six states, exact rational transition matrix and a Boolean descriptor | Finds two bottom classes with distinct stationary laws |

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
The [C10 metadata](apps/permansson/closure-successor/VERSION.json) still carries its draft marker.

## Draft application-reporting standard

With Python 3.13 in a fresh environment, run from the repository root.

```bash
python -m pip install -r application/requirements.txt
python application/validator/validate_application.py \
  application/examples/grounded_pr_minimal/application.json --json
```

The synthetic example returns `contract_valid=true` and
`scientific_claims_verified=false`. [Getting started](docs/CURRENT_QUICKSTART.md#getting-started)
explains the fixtures and [validator options](application/validator/README.md).
Digest generation alone leaves validation outstanding.

<a id="current-manuscript--reviewed-second-edition-v201"></a>

## Current manuscript — author preprint v2.1.0

The [v2.1.0 publication](paper2/v2.1.0/README.md) integrates 37 chapters and the
retained technical appendices, with a matching [reference guide](docs/reference/v2.1.0/README.md)
and source companion. Its versioned manifest binds the document and source bytes.
The publication is an author preprint: its availability does not imply journal
acceptance, independent case acceptance or proof of every prose statement.

The [v2.1.0 build instructions](paper2/v2.1.0/README.md) reproduce the paper and
reference together. Use the edition's statement/source index to locate a claim,
then inspect its hypotheses and the corresponding Lean declarations.

### Preserved reviewed manuscript v2.0.1

Marcus Hermansson's [reviewed draft](paper2/README.md) of *Permansson Regimes:
Structure, Intervention, and Computation Beyond Equilibrium* is dated
20 November 2026. Its [218-page PDF](paper2/v2.0.1/Permansson_Regimes_v2_0_1_Reviewed_Manuscript_2026-11-20.pdf),
[source package](paper2/v2.0.1/Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip)
and [review report](paper2/v2.0.1/Permansson_Regimes_v2_0_1_Review_Report_2026-11-20.pdf)
cover 31 sections and 16 appendices at mathematical source `c5a36cd6189e2a249d5f4bc11f31698917dc8b10`.
The [December candidate](paper2/next-edition-candidate/README.md) retains that
body and adds chapters 32–37 and a compatibility appendix.

<a id="current-reference-guide-and-module-crosswalk--v111"></a>

## Technical reference guide — v2.1.0

The [current technical reference](docs/reference/v2.1.0/README.md) brings the
54-chapter guide into the same release as the paper. It covers the mathematical
interfaces, current application routes, worked examples and evidence boundaries.
Use the [application walkthrough](docs/APPLICATION_WALKTHROUGH.md) for executable
commands and the [verification guide](docs/VERIFYING_A_CHECKOUT.md) to choose the
check appropriate to your task.

### Preserved reference guide v1.1.1

The [proofread guide](docs/reference/README.md) has 46 chapters in
[PDF](docs/reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf)
and [Markdown](docs/reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md).
Its [chapter map](docs/reference/CHAPTER_SOURCE_CROSSWALK.md),
[case routes](docs/reference/CASE_SOURCE_CROSSWALK.md) and
[module inventory](docs/reference/MODULE_MANIFEST_v1.1.1.json) retain their
original source pin. For the new chapters, read [Volume G](docs/reference/next-edition-candidate/unified_volume.md).

## Mathematical scope and open boundaries

Use the [mathematical crosswalk](docs/paper2/MATHEMATICAL_CROSSWALK.md)
and [residual ledger](docs/paper2/RESIDUAL_STATUS.md) for the reviewed draft.
For later work, inspect [the native release and separate research obligations](docs/UNIFIED_INTEGRATION.md#what-remains-to-verify).
A proof about a constructed model leaves empirical identification open.
The [56-case dossier](research/post_v201/unified_integration/case_evidence_crosswalk.v2.json)
records independent review separately from compiler evidence.

## Historical verified source checkpoint

The [19 October build record](docs/RESEARCH_BUILD.md#verified-integrated-checkpoint--19-october-2026)
covers `3931e4dccafb`. The [historical acceptance decisions](research/paper_closures/post_merge_79/acceptance_decisions.json)
belong to their respective cases. For a different revision, inspect its own
[Actions runs](https://github.com/HMarcusWH/PermanssonLean/actions).

## Papers, provenance and verification

Cite the [current author preprint](paper2/v2.1.0/README.md) using its edition's
citation. The [original paper](paper/README.md) retains [CITATION.cff](CITATION.cff),
and the reviewed November draft retains its [BibTeX entry](paper2/v2.0.1/CITATION.bib).
For source or candidate work, include the exact commit, document or module path and
the verification record supporting the claim. See [version lineage](docs/paper2/VERSION_LINEAGE.md),
[earlier-paper concordance](docs/paper2/EARLIER_PAPER_CONCORDANCE.md) and
[provenance](provenance/README.md).

**Acknowledgements**

The author gratefully acknowledges Luetin09, whose systems-level analysis of the Warhammer 40,000 fictional universe provided creative inspiration for the development of this framework.

The initial conceptual precursor, *The Octarius Equilibrium*, emerged from an analysis of Ork–Tyranid co-escalation and asymmetric endogenous self-limitation. This speculative exercise subsequently motivated the broader mathematical investigation of equilibrium-generated regimes and constitutive regime formation.

The acknowledgement concerns intellectual inspiration; responsibility for the mathematical formulation, derivations, and conclusions remains with the author.
