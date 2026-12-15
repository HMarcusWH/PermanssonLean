# Current checkout quickstart

[Documentation index](README.md) · [Capability map](UNIFIED_INTEGRATION.md) · [Release guide](../release/unified-v2.1.0/README.md)

## Getting started

Choose either a calculation from the paper or a replay with the released
application. Each works on its own. Neither requires a Lean build.

### Run the released application

1. [Install the 0.3.0 wheel and check the downloads](../apps/permansson/application-successor/README.md#install-the-published-release).
   Use Linux x86_64 with CPython 3.12 or 3.13. The commands create a fresh
   environment and check which package you imported. No checkout is needed.
2. [Run and verify one saved request](APPLICATION_WALKTHROUGH.md#first-replay).
   Change a single probability row. The original receipt should fail for
   the changed input, and the distance between the two observation laws
   should drop from 1 to 1/2.
3. [Choose another question](UNIFIED_INTEGRATION.md#select-a-candidate-profile)
   or [replay the collection](APPLICATION_WALKTHROUGH.md#run-the-example-collection).
   The V2 runner includes 47 cases. For the separate `permansson-app`
   commands, see the [26 numeric profiles](../apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md).

### Try a calculation with just Python

From the repository root, use CPython 3.12 or 3.13. The inputs are in the
script and the result prints as JSON. If the file is missing, check that
your checkout includes the [v2.1.0 computations](../paper2/v2.1.0/computations/unified_exact.py).

```bash
python3 -B paper2/v2.1.0/computations/unified_exact.py
```

Look for `one_leg_loss` of `271/1000` and `two_leg_margin_lower` of
`229/500`. Over three steps the error bound on each side of the comparison
is 1 − (9/10)³. Subtracting both error bounds from a reference difference
of 1 leaves at least 229/500. [Chapter 33](../paper2/v2.1.0/sections/C33.tex)
gives the assumptions. The optional [source walkthrough](APPLICATION_WALKTHROUGH.md#1-select-one-request)
uses a **two-step** example with a different lower bound.

### Other tasks

| Task | Start here |
|---|---|
| Read the integrated theory | [Paper v2.1.0](../paper2/v2.1.0/README.md), [reference v2.1.0](reference/v2.1.0/README.md) and [formalization scope](CURRENT_FORMALIZATION_MAP.md) |
| Check whether observations determine an effect | [Synthetic example with two compatible models](../apps/permansson/application-successor/docs/identified-model-set.md#try-the-installed-example) and [data provenance](../apps/permansson/application-successor/docs/DOMAIN_IMPORTS.md) |
| Validate a report against draft 0.1.0 | [Set up the validator](GETTING_STARTED.md#setup), [run the first example](GETTING_STARTED.md#run-the-first-example) or [read the fixtures](#fixture-narratives) |
| Check a mathematical claim | [Follow a proof](PROOF_GUIDE.md) or [verify a checkout](VERIFYING_A_CHECKOUT.md) |
| Reproduce the November 2026 software | [Install historical 0.2.0](../apps/permansson/application-successor/README.md#historical-numeric-release-020) and [check the release record](../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE_0_2_0.md#released-versions) |

## Application boundary

The original [application boundary](APPLICATION_BOUNDARY.md) and
[Application Standard](../application/APPLICATION_STANDARD.md) describe reporting
consistency. A well-formed record can report an invalid or unresolved result.
For the [unified application](UNIFIED_INTEGRATION.md), match each claim to its evidence:

| Claim | Evidence to inspect |
|---|---|
| Numeric or interval result | Exact request, selected profile and mode, result and independently recomputed receipt |
| Receiving theorem | Generated Lean subject and hypotheses, then a separate compiler execution for that subject |
| Source verification | Commit, tree, compiler and actual results of the applicable regression and integrity jobs |
| Native installed qualification | Wheel and source-distribution bytes, both Python minors and both installation routes, exact example set and generated-source byte bindings |
| Claimed receiving execution | Separate compiler observation for the exact generated subject; the native software manifest retains `NOT_EXECUTED` |
| Full portfolio qualification | Separately selected source and composite observations satisfying the unchanged portfolio contract |
| Provider, historical case or publication decision | Separate [review records](operations/README.md) identifying the relevant source, run and reviewers |

## Glossary

Read the [original glossary](GLOSSARY.md) with the [v0.1.8 paper](../paper/README.md).
For the November manuscript, use the [v2.0.1 glossary](paper2/GLOSSARY.md).
The [current reference](reference/v2.1.0/README.md), [capability map](UNIFIED_INTEGRATION.md) and [research chronology](research/README.md)
trace later definitions and results to their own sources and hypotheses.

## Contributing

Start with the [original contribution guide](../CONTRIBUTING.md). Identify the
interfaces affected and keep the paper, reporting contract, numeric release,
native distribution and Lean package [versions](paper2/VERSION_LINEAGE.md)
distinct. Preserve historical evidence and link to it from current guides.
Keep relative links in standalone application documentation inside the package;
label external links as current guidance or evidence at a particular revision.

For a release PR, list the changed code, documentation, catalogues,
[publication sources and PDFs](../paper2/v2.1.0/README.md). Run the checks that
cover those changes, then use the final source for CI and artifact qualification.
Keep new execution receipts outside Git and link them from the PR. A later code
or artifact change requires evidence for that revision; a prose correction does
not by itself require a new full-portfolio campaign. Preserve the exact source
identity of earlier receipts.

## Verification

Start with [checks by purpose](VERIFYING_A_CHECKOUT.md#choose-the-check).
Ordinary CI, native artifact release, scientific reproduction and full portfolio
qualification serve different tasks. Select the needed task and stop when its
applicable checks have passed. New tests should cover a changed behavior or an
identified defect.

The [original verification guide](../verification/README.md) covers the reporting
contract, numerical Runs 17–30, repository gate and historical release packages.
For just the [D0 certificates](../verification/README.md#reproduce-d0-research-certificates),
use this narrower test selection from the repository root with CPython 3.13:

```bash
python3.13 -B -m unittest verification.research.test_d0_frozen_menu verification.research.test_d0_certificate -v
```

For full research discovery, prepare the [checkout environment](VERIFYING_A_CHECKOUT.md#test-the-application-and-examples)
and build both roots with the pinned toolchain from the repository root:

```bash
lake exe cache get
lake build Cli
lake build PermanssonLean PermanssonResearch
```

Follow the [research verification index](../verification/research/README.md#targeted-checks-and-full-discovery)
for full discovery. The methods depend on the selected source. For a fresh
native release, follow [installed qualification](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release).
If the intended claim is the full portfolio certificate, use the
[environment and source freeze](operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment)
and the [separate result criteria](../verification/research/README.md#current-replay-lanes).

## Fixture narratives

Each original reporting fixture has a specification and an argument alongside
its JSON record. These are preserved synthetic examples; expected-invalid
records exercise rejection rather than asserting an empirical result.

| Fixture | Specification | Argument |
|---|---|---|
| `exact_gr_minimal` | [Read](../application/examples/exact_gr_minimal/specification.md) | [Read](../application/examples/exact_gr_minimal/argument.md) |
| `grounded_pr_minimal` | [Read](../application/examples/grounded_pr_minimal/specification.md) | [Read](../application/examples/grounded_pr_minimal/argument.md) |
| `invalid_application_record` | [Read](../application/examples/invalid_application_record/specification.md) | [Read](../application/examples/invalid_application_record/argument.md) |
| `invalid_posthoc_specification` | [Read](../application/examples/invalid_posthoc_specification/specification.md) | [Read](../application/examples/invalid_posthoc_specification/argument.md) |
| `quasi_regime_minimal` | [Read](../application/examples/quasi_regime_minimal/specification.md) | [Read](../application/examples/quasi_regime_minimal/argument.md) |
| `unresolved_identification` | [Read](../application/examples/unresolved_identification/specification.md) | [Read](../application/examples/unresolved_identification/argument.md) |
| `valid_posthoc_exploratory` | [Read](../application/examples/valid_posthoc_exploratory/specification.md) | [Read](../application/examples/valid_posthoc_exploratory/argument.md) |
