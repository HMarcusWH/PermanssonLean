# Unified integration candidate

[Application guide index](README.md) · [Examples and limits](EXAMPLES_AND_LIMITS.md)
· [Reviewer guide](REVIEWER_GUIDE.md)

The December candidate has its own module entry point and
[versioned registry](../src/permansson_app/data/successor_candidate_registry.v2.json).
The merged [PR #162](https://github.com/HMarcusWH/PermanssonLean/pull/162)
adds an executable catalogue runner. The published 0.2.0 wheel and its
[26-profile numeric contract](CAPABILITY_SCOPES.md) retain their November scope.

The candidate catalogue contains **20 profiles and 47 complete literal examples**,
including finite-law correspondence, observation histories, identification,
full state-marked R6 transport, full-domain common-clock R7 enclosures, and a
registered composition of their actual guarantees. The composed numerical
mode is `interval_numeric`; the R7 enclosure remains visible in the result.
There are 30 registered profile/mode pairs and six modes: `exact_numeric`,
`interval_numeric`, `conditional_numeric`, `receiving_source`,
`data_correspondence` and `evidence_only`. A case is a complete request,
not an additional profile.

## Set up the selected source or installed candidate

Use Linux x86-64 with CPython 3.12 or 3.13. Execution also needs
`/usr/bin/prlimit`, `libseccomp.so.2`, pidfds and support for the worker's
process filters. These requirements belong to the single-worker candidate;
the [external native pipeline](NATIVE_PIPELINE_CANDIDATE.md) has a separate
privileged host and provision contract.

For source exploration, start at the repository root of the chosen checkout.
Select a fresh virtual-environment path whose parent already exists:

```bash
python3.13 -m venv /tmp/permansson-v2-env
. /tmp/permansson-v2-env/bin/activate
python -m pip install './apps/permansson/application-successor[full-schema]'
python -B -c 'import permansson_app; print(permansson_app.__file__)'
```

This installs the selected checkout. Its source metadata still reads 0.2.0;
that version string does not identify it as the published November wheel.
Record the checkout's commit and tree when reporting source results.

The separate installed-qualification procedure builds a development overlay
with version `0.3.0.dev20261209+g<full-source-head>`. To inspect that candidate,
install the exact wheel from its checked artifact inventory into a clean
environment, using the matching hash-locked dependency set, then run the
commands below with that environment's Python. Its qualification record must
name the same source, wheel, sdist and interpreter; a source installation or
an ordinary example run does not supply that record. Follow the
[current operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
for the complete source-freeze and installed-artifact procedure.

## List or replay the packaged examples

The runner reads the installed
[literal catalogue](../src/permansson_app/data/successor_candidate_examples.v2.json)
and checks its coverage against the registry:

```bash
python -B -m permansson_app.successor_examples_v2 --list
python -B -m permansson_app.successor_examples_v2 --case scalar_exp --output /tmp/permansson-v2-scalar
python -B -m permansson_app.successor_examples_v2 --all --output /tmp/permansson-v2-all
```

Choose exactly one of `--list`, `--case NAME` and `--all`. Listing takes no
`--output`; case/all requires it. Each output directory must be new and its
parent must already exist. Choose a different path for another attempt.

For each selected case, the runner executes the bounded candidate operation,
then verifies the first receipt in a second operation and requires identical
receipt bytes. Its files are:

| File | Meaning |
| --- | --- |
| `NAME.request` | Exact literal request bytes from the packaged catalogue |
| `NAME.receipt` | First candidate receipt |
| `NAME.checked` | Receipt from the second operation, which verifies the first |
| `NAME.lean`, when present | Generated receiving source with its checked digest |
| `summary.json` | Selected case identities and hashes, published only after every selected case agrees |

`complete_catalogue` is true only for the complete selection. The summary
keeps `lean_execution=NOT_EXECUTED`, `installed_qualification=false` and
`release_authorized=false`. A failed attempt can retain diagnostic files;
an absent summary or partial directory is not a successful replay. Generated
Lean text needs its own compiler and axiom evidence.

The released-interface walkthrough remains
[`scripts/end_to_end.py`](../scripts/end_to_end.py), with its own reflection
bounds and optional `--lean` stage. It does not run this V2 catalogue. For a
portable delivery with a viewer and local wheelhouse, follow the
[offline evaluation guide](https://github.com/HMarcusWH/PermanssonLean/blob/main/tools/offline_evaluation/README.md).

## Evaluate a particular request

Each request selects one registered profile and one mode. Unsupported
combinations fail before dispatch. The direct entry point writes a receipt
file at a fresh output path; `--verify` checks a previous receipt:

```bash
python -B -m permansson_app.successor_candidate_v2 request.json receipt.json
python -B -m permansson_app.successor_candidate_v2 request.json checked.json --verify receipt.json
```

Use the exact V2 request format. The earlier
[generalized dynamics module](GENERALIZED_DYNAMICS_CANDIDATE.md) and
[identified-model-set checker](identified-model-set.md) expose their own
interfaces; their inputs are not interchangeable with the V2 envelope.

## Execution boundary

The supervisor bounds the complete producer and checker operation in one
Linux worker, forbids child-process creation, counts combined output, and
terminates the worker when its parent dies. External provider execution is
disabled until an aggregate process-tree backend and exact installation are
qualified. Supplying a candidate to an independent arithmetic checker does
not execute or authenticate the provider that allegedly produced it.

## Receiving modules

`FiniteMarkedPathPortV2` receives a complete bounded finite mark-word table,
four typed primitive models, both model-error legs and every comparison start.
Marks are fixed functions of the joint state. Correlated joint-action laws
cannot borrow the checked product-policy premise, and separate best-response
projections do not establish a Nash equilibrium.

`FullDomainIntervalPortV2` receives endpoint, signed endpoint and killed-path
enclosures for all selected starts and rational initial mixtures. The generator,
clock, scores and intervention roles are checked on each leg. Cancellation
precedes absolute value and the domain minimum; an interval crossing the
threshold remains unresolved.

`HistoryQuotientReceiptV2` receives finite labeled histories, the complete
row table, readout, initial support and stable partition trace. Its emitted
proof source refers to actual word laws and quotient rows. Property descent
requires the stated finite property; a history compression is not evidence
of richness or strong well-mixedness.

`BeliefLawReceiptV2` receives the complete finite observation-policy tree,
including negative rewards, missing legal actions and absent continuation
policies. Its represented joint law retains hidden states and the selected
observe-first chronology. A terminal observation marginal does not identify
the hidden transition law, and no separate act-first optimizer is asserted.

`IdentifiedSetReceiptV2` receives the entire declared finite model family and
all declared starts. Bounds, signs and minimum absolute effects are computed
over that complete family. The empty family has no invented extrema.
Count-based coverage is conditional on the actual observation sampling law;
a design timestamp cannot discharge that hypothesis. Finite-family membership
does not establish empirical model exhaustiveness.

`FiniteLawCorrespondenceV2` relates literal count measures to their represented
probability law while preserving original counts. Zero-mass conditioning,
killed subprobability mass, complete channel rows and half-L1 total variation
have distinct contracts. Equal normalized laws need not be equal input data.

`CertifiedBounds` receives two exact LP certificates for a bounded real affine
polytope. The affine offset and the opposite objective for the lower bound
are checked. These are bounds over the complete declared real domain; no
finite grid is substituted for that domain. Empirical inclusion and coverage
remain separate premises.

## Evidence and qualification

Numerical replay, source generation, successful Lean compilation, authenticated
execution, independent mathematical review and release approval are separate
facts. Source generation records `NOT_EXECUTED`. The candidate does not grant
scientific certification or release authority. The installed qualification
runner builds from an exact clean source commit, uses both selected Python
versions, checks wheels and normalized source distributions, and binds its
observations to exact artifact hashes. A source-checkout test pass is not an
installed-package qualification.

The original December 9 plan and workorders are preserved without byte changes
in `research/post_v201/unified_integration/`. That directory also contains
the source census, provider ownership, historical case dossier, candidate
platform/artifact policies, and the explicit unresolved release conditions.
