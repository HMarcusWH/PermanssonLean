# Native application interface (V2 wire format)

[Application guide index](README.md) · [Examples and limits](EXAMPLES_AND_LIMITS.md)
· [Reviewer guide](REVIEWER_GUIDE.md)

The native 0.4.1 application uses the existing
[versioned V2 registry](../src/permansson_app/data/successor_candidate_registry.v2.json)
and unchanged request/receipt formats. The installed `permansson-native`
command aliases `python -m permansson_app.successor_candidate_v2`. The original
0.2.0 release retains its [26-profile historical contract](RELEASE_ACCEPTANCE_0_2_0.md).
See [native release qualification](RELEASE_ACCEPTANCE.md) for the exact artifact
and platform evidence required for 0.4.1 publication. The [44 research operations](RESEARCH_040.md)
use a separate request format.

The native catalogue contains **20 profiles and 47 complete literal examples**,
including finite-law correspondence, observation histories, identification,
full state-marked R6 transport, full-domain common-clock R7 enclosures, and a
registered composition of their actual guarantees. The composed numerical
mode is `interval_numeric`; the R7 enclosure remains visible in the result.
There are 30 registered profile/mode pairs and six modes: `exact_numeric`,
`interval_numeric`, `conditional_numeric`, `receiving_source`,
`data_correspondence` and `evidence_only`. A case is a complete request,
not an additional profile.

## Set up the selected source or installed candidate

[Install the published wheel](../README.md#install-the-published-release) and
keep the Bash session open. The examples below run in the activated environment
outside a checkout. They use Linux x86_64 with CPython 3.12 or 3.13,
`/usr/bin/prlimit`, `libseccomp.so.2`, pidfds and support for the worker's
process filters. The [external native pipeline](NATIVE_PIPELINE_CANDIDATE.md)
requires a separate host setup.

For development, [install from a source checkout](../README.md#install-from-a-source-checkout)
in a separate environment. Record the commit and tree. The version string
alone cannot identify a published release.

The earlier December V2 full portfolio candidate procedure remains available
at its exact historical source. Its `0.3.0.dev20261209+g<full-source-head>`
overlay and qualification claims have not been relabeled as the final release.
The [current native release procedure](RELEASE_ACCEPTANCE.md) is the routine
route for building and checking final 0.4.1 software. The
[operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
retains the broader source-freeze and portfolio evidence obligations.

## List or replay the packaged examples

The runner reads the installed
[literal catalogue](../src/permansson_app/data/successor_candidate_examples.v2.json)
and checks its coverage against the registry. List the cases and run one of
them. The first column holds the case name. The next two give its profile
and mode.

```bash
set -e
work=$(mktemp -d "$HOME/permansson-examples.XXXXXXXX")
echo "$work"
python -B -m permansson_app.successor_examples_v2 --list
python -B -m permansson_app.successor_examples_v2 \
  --case history_exact_numeric --output "$work/original"
```

To run the entire catalogue, use this optional command.

```bash
python -B -m permansson_app.successor_examples_v2 --all --output "$work/all"
```

Choose exactly one of `--list`, `--case NAME` and `--all`. Only the last two
require `--output`. Each output directory must be new and its parent must
already exist. Choose a different path for another attempt.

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

For the 26 compatible numeric profiles, the separate
[`scripts/end_to_end.py`](../scripts/end_to_end.py) walkthrough includes
reflection bounds and an optional `--lean` stage. The
[offline evaluation kit](https://github.com/HMarcusWH/PermanssonLean/blob/main/tools/offline_evaluation/README.md)
with a viewer and local wheelhouse requires additional inventory and
qualification files beyond the four public release assets.

## Evaluate a particular request

Each request selects one registered profile and one mode. Unsupported
combinations fail before dispatch. Use the files from the single-case
example above. Calculate a receipt, then verify the runner's earlier receipt
in another operation. The second positional argument is a new output file.

```bash
base="$work/original/history_exact_numeric"
permansson-native "$base.request" "$work/receipt.json"
permansson-native "$base.request" "$work/checked.json" --verify "$base.receipt"
cmp "$work/receipt.json" "$work/checked.json"
cmp "$work/checked.json" "$base.receipt"
```

Expect `verified_prior` to change from `false` to `true` in the two reports
and both comparisons to succeed silently. The receipt gives `max_tv` of
`"1"`. In the [current walkthrough](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/APPLICATION_WALKTHROUGH.md),
“First replay” changes one probability row to show why the prior receipt
must fail for a different request.

Use the exact V2 request format. The earlier
[generalized dynamics module](GENERALIZED_DYNAMICS_CANDIDATE.md) and
[identified-model-set checker](identified-model-set.md) expose their own
interfaces. Their inputs are distinct from the V2 envelope.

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

The native software release manifest authenticates the selected installed
platform matrix. V2 request/receipt authority flags stay conservative because
a receipt does not authenticate the distribution that produced it. A release
does not turn a conditional result into an unconditional theorem, execute Lean
implicitly or admit an external provider. Detached receiving observations can
be produced after four-route agreement with the `receive` command documented
in [RELEASE_ACCEPTANCE.md](RELEASE_ACCEPTANCE.md#detached-receiving-source-compilation).
