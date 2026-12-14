# Current checkout quickstart

[Documentation index](README.md) · [Candidate map](UNIFIED_INTEGRATION.md) · [Operator handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md)

## Getting started

Choose the task first. The original [getting started guide](GETTING_STARTED.md)
covers the reporting format; the released application and the December candidate
have separate entry points.

| Task | Start here |
|---|---|
| Use the published numeric application | [Install 0.2.0](../apps/permansson/application-successor/README.md#install-the-published-release) and select a [numeric profile](../apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md) |
| Try the V2 candidate from source | [List or run 47 examples](APPLICATION_WALKTHROUGH.md#run-the-example-collection), then [inspect one request and receipt](APPLICATION_WALKTHROUGH.md#1-select-one-request) |
| Validate a report against draft 0.1.0 | [Set up the validator](GETTING_STARTED.md#setup), [run the first example](GETTING_STARTED.md#run-the-first-example) or [read the fixtures](#fixture-narratives) |
| Check a mathematical claim | [Follow a proof](PROOF_GUIDE.md) and [verify a checkout](VERIFYING_A_CHECKOUT.md) |

## Application boundary

The original [application boundary](APPLICATION_BOUNDARY.md) and
[Application Standard](../application/APPLICATION_STANDARD.md) describe reporting
consistency. A well-formed record can report an invalid or unresolved result.
For the [candidate](UNIFIED_INTEGRATION.md), match each claim to its evidence:

| Claim | Evidence to inspect |
|---|---|
| Numeric or interval result | Exact request, selected profile and mode, result and independently recomputed receipt |
| Receiving theorem | Generated Lean subject and hypotheses, then a separate compiler execution for that subject |
| Source qualification | Commit, tree, compiler, selected methods and every required observation |
| Installed qualification | Wheel and source-distribution bytes, interpreter routes, cases and receiving executions |
| Provider, historical case or publication decision | Separate [review records](operations/README.md) identifying the relevant source, run and reviewers |

## Glossary

Read the [original glossary](GLOSSARY.md) with the [v0.1.8 paper](../paper/README.md).
For the November manuscript, use the [v2.0.1 glossary](paper2/GLOSSARY.md).
The [December map](UNIFIED_INTEGRATION.md) and [research chronology](research/README.md)
trace later definitions and results to their own sources and hypotheses.

## Contributing

Start with the [original contribution guide](../CONTRIBUTING.md). Identify the
interfaces affected and keep the paper, reporting contract, numeric release,
candidate distribution and Lean package [versions](paper2/VERSION_LINEAGE.md)
distinct. Preserve historical evidence and link to it from current guides.
Keep relative links in standalone application documentation inside the package;
label external links as current guidance or evidence at a particular revision.

For a documentation and replay PR, list any regenerated catalogues,
[publication sources, PDFs](../paper2/next-edition-candidate/README.md#reproduction)
and manifests. Complete all tracked changes before selecting the replay commit.
Keep receipts outside Git and link them from the PR. A later tracked edit needs
a new source selection and matching replay.

## Verification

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
qualification, follow the [environment and source freeze](operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment)
and check the [separate result criteria](../verification/research/README.md#current-replay-lanes)
for source, foundation, installed artifacts and historical declarations.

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
