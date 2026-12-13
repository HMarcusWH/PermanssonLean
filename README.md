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

[Documentation](docs/README.md) · [Reviewed paper](paper2/README.md) · [Unified candidate](docs/UNIFIED_INTEGRATION.md) · [Run an example](docs/APPLICATION_WALKTHROUGH.md) · [Verify a checkout](docs/VERIFYING_A_CHECKOUT.md)

## Start here

The December research, application and publication **candidate** is integrated
through [PR #162](https://github.com/HMarcusWH/PermanssonLean/pull/162), merged at
[`77e990cd`](https://github.com/HMarcusWH/PermanssonLean/commit/77e990cdd780df9a717ce207e7ad2ea90fe3c610).
[PR #156](https://github.com/HMarcusWH/PermanssonLean/pull/156) is its original
integration checkpoint. The reviewed November manuscript and released numeric
application retain their own identities. The [December documentation review](docs/DOCUMENTATION_REVIEW_2026-12-13.md)
explains the current reading routes and preserved records.

| Goal | Start with |
|---|---|
| Understand the framework | [Reading routes](docs/paper2/GETTING_STARTED.md) and [glossary](docs/paper2/GLOSSARY.md) |
| Read the editorial preview (review only) | [Candidate manuscript, 243 pages](paper2/next-edition-candidate/Permansson_Unified_Integration_Manuscript_Candidate_2026-12-09.pdf) · [Candidate reference, 205 pages](docs/reference/next-edition-candidate/Permansson_Unified_Integration_Reference_Candidate_2026-12-09.pdf) · [Chapter map](docs/UNIFIED_INTEGRATION.md#read-the-new-chapters) |
| Use a released numeric tool | [Install the 0.2.0 application](apps/permansson/application-successor/README.md#install-the-published-release) and browse its [26 exact profiles](apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md) |
| Try the candidate from source | [List or reproduce the 47 examples](docs/APPLICATION_WALKTHROUGH.md#run-the-example-collection), [work through a receipt](docs/APPLICATION_WALKTHROUGH.md#1-select-one-request) or choose from [20 opt-in profiles](docs/UNIFIED_INTEGRATION.md#select-a-candidate-profile) |
| Check a theorem or an application report | [Trace a proof](docs/PROOF_GUIDE.md) or [validate a report](#draft-application-reporting-standard) |
| Review or contribute | [Verification commands and CI](docs/VERIFYING_A_CHECKOUT.md) · [Operations](docs/operations/README.md) · [How to contribute](docs/CURRENT_QUICKSTART.md#contributing) |
| Trace an older claim to later work | [Research chronology and bounded successors](docs/research/README.md) · [Verification lanes](verification/research/README.md) |
| Prepare a standalone evaluation | [Offline evaluation kit](tools/offline_evaluation/README.md) and its source/artifact prerequisites |

## Try an exact calculation

From the repository root, run this example with Python 3.12 or 3.13. It uses
the standard library and writes the result to standard output.

```bash
python3 -B paper2/next-edition-candidate/computations/unified_exact.py
```

Look for `one_leg_loss` of `271/1000` and `two_leg_margin_lower` of `229/500`.
In the [three-step example](paper2/next-edition-candidate/sections/C33.tex),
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
| [Executable applications](apps/permansson/) | Released [numeric scope](apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md), [native replay](#two-supported-proof-replay-applications) and the separate [unified candidate](docs/UNIFIED_INTEGRATION.md). |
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

## Reviewed manuscript — second edition v2.0.1

Marcus Hermansson's [reviewed draft](paper2/README.md) of *Permansson Regimes:
Structure, Intervention, and Computation Beyond Equilibrium* is dated
20 November 2026. Its [218-page PDF](paper2/v2.0.1/Permansson_Regimes_v2_0_1_Reviewed_Manuscript_2026-11-20.pdf),
[source package](paper2/v2.0.1/Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip)
and [review report](paper2/v2.0.1/Permansson_Regimes_v2_0_1_Review_Report_2026-11-20.pdf)
cover 31 sections and 16 appendices at mathematical source `c5a36cd6189e2a249d5f4bc11f31698917dc8b10`.
The [December candidate](paper2/next-edition-candidate/README.md) retains that
body and adds chapters 32–37 and a compatibility appendix.

<a id="current-reference-guide-and-module-crosswalk--v111"></a>

## Technical reference guide and module crosswalk — v1.1.1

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
For later work, inspect [what remains to verify](docs/UNIFIED_INTEGRATION.md#what-remains-to-verify).
A proof about a constructed model leaves empirical identification open.
The [56-case dossier](research/post_v201/unified_integration/case_evidence_crosswalk.v2.json)
records independent review separately from compiler evidence.

## Historical verified source checkpoint

The [19 October build record](docs/RESEARCH_BUILD.md#verified-integrated-checkpoint--19-october-2026)
covers `3931e4dccafb`. The [historical acceptance decisions](research/paper_closures/post_merge_79/acceptance_decisions.json)
belong to their respective cases. For a different revision, inspect its own
[Actions runs](https://github.com/HMarcusWH/PermanssonLean/actions).

## Papers, provenance and verification

Cite the [original paper](paper/README.md) using [CITATION.cff](CITATION.cff)
or the reviewed draft using its [BibTeX entry](paper2/v2.0.1/CITATION.bib).
For candidate work, include the exact commit, document or module path and
the verification record supporting the claim. See [version lineage](docs/paper2/VERSION_LINEAGE.md),
[earlier-paper concordance](docs/paper2/EARLIER_PAPER_CONCORDANCE.md) and
[provenance](provenance/README.md).

**Acknowledgements**

The author gratefully acknowledges Luetin09, whose systems-level analysis of the Warhammer 40,000 fictional universe provided creative inspiration for the development of this framework.

The initial conceptual precursor, *The Octarius Equilibrium*, emerged from an analysis of Ork–Tyranid co-escalation and asymmetric endogenous self-limitation. This speculative exercise subsequently motivated the broader mathematical investigation of equilibrium-generated regimes and constitutive regime formation.

The acknowledgement concerns intellectual inspiration; responsibility for the mathematical formulation, derivations, and conclusions remains with the author.
