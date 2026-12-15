# Permansson application successor

A native application for finite strategic-world models, with exact rational
and validated interval computations
(`α` action selection, `P` world transition, `U` strategic update). For a
declared finite model it computes a result. An **independent checker**
recomputes that result. Optionally, it then produces a **source-bound Lean
candidate**, in which the request's numbers appear as literal rationals in
theorems that transfer results of the `PermanssonResearch` library.

> **Current source version: 0.3.0.** The native release combines the compatible
> 26-profile finite numeric interface with the versioned 20-profile native
> interface, covering 30 profile/mode pairs and 47 literal examples. It targets
> Linux x86_64 with CPython 3.12 and 3.13. Publication is established by the
> actual `permansson-app-v0.3.0` tag and authenticated release manifest, not by
> the version string or this page. See the [release procedure](docs/RELEASE_ACCEPTANCE.md).
>
> The [published 0.2.0 numeric release](docs/RELEASE_ACCEPTANCE_0_2_0.md) keeps
> its original source, scope and hashes. The native software release does not
> claim independent security review, independent mathematical acceptance or
> empirical identification. Receiving source remains `NOT_EXECUTED` until an
> actual subject-specific compiler observation is supplied separately.

Use `permansson-app` for the established numeric commands and `permansson-native`
for the versioned native request/receipt interface. The latter is a console
alias of `python -m permansson_app.successor_candidate_v2`; the V2 wire schemas
and conservative receipt authority fields are unchanged. `permansson-governance`
remains available for the evidence and policy tools.

The native release qualifies both a wheel and a normalized-sdist wheel on each
supported interpreter. Its four-route procedure checks installed imports,
all selected application methods, all 47 native examples and the compatible
numeric/native walkthrough. Its scope is separate from the historical full
portfolio certificate and external-provider admission.

## Using the research checkout

Choose the route for the object you want to run:

| Object | Start here | Evidence scope |
| --- | --- | --- |
| Published 0.2.0 numeric application | [Install the release](#install-the-published-release), then [profile reference](docs/CAPABILITY_SCOPES.md) | 26 finite numeric profiles; dated release assets and Linux CPython 3.12/3.13 qualification |
| Native 0.3.0 interface | [Set up the selected source or wheel](docs/UNIFIED_INTEGRATION_V2.md#set-up-the-selected-source-or-installed-candidate), then [replay examples](docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples) | 20 profiles, 47 cases and 30 profile/mode pairs; compiler and installed-artifact checks remain separate |
| External native provider qualification | [Native pipeline](docs/NATIVE_PIPELINE_CANDIDATE.md) and [static supervisor](docs/STATIC_SUPERVISOR_CANDIDATE.md) | Exact provision, actual host controls and candidate backend review |

The native C10/C11 wrappers retain their [separate numeric and replay route](#native-c10--c11-numeric-execution).
They are distinct from the external provider pipeline. The
[current integration map](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/UNIFIED_INTEGRATION.md)
connects the release source to the operator handoff and scoped execution records. The [guide index](docs/README.md) lists the local contracts.

After the native setup, list, replay one, or replay all packaged cases:

```bash
python -B -m permansson_app.successor_examples_v2 --list
python -B -m permansson_app.successor_examples_v2 --case scalar_exp --output /tmp/permansson-v2-scalar
python -B -m permansson_app.successor_examples_v2 --all --output /tmp/permansson-v2-all
```

Case/all output directories must be new with existing parents. The
[runner contract](docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
explains its two receipt operations, generated source, complete summary and
diagnostic files after failure. The summary keeps Lean execution, installed
qualification and release authorization unclaimed. For a qualified portable
delivery, use the [offline evaluation guide](https://github.com/HMarcusWH/PermanssonLean/blob/main/tools/offline_evaluation/README.md).

## Read the mathematics

The [paper reading map](docs/PAPER2_MAPPING.md) connects every registered profile
to the reviewed v2.0.1 manuscript, including exact arithmetic, independent
receipts, reflected Lean instances and the separate native C10/C11 routes.
It also links the versioned PDF, source package and reviewed-edition residual ledger.
The [v2.1.0 manuscript](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/README.md) has its own edition.
The application release and each paper edition retain their separate evidence scopes.

## Quick start

Linux with Python 3.12 or 3.13. Other platforms are unsupported for this
release: the whole-run budget relies on Linux process limits.

### Install the published release

The following commands reproduce the historical 0.2.0 numeric release. To use
0.3.0 after its release is published, set `V=0.3.0` and verify that the downloaded
manifest names `successor-native.v1`, both platforms and all four installed routes.

In a fresh download directory outside the source checkout, download the
release files, check them and install the wheel:

```bash
V=0.2.0
URL=https://github.com/HMarcusWH/PermanssonLean/releases/download/permansson-app-v$V
for f in permansson_application_successor_recovery-$V-py3-none-any.whl \
         permansson_application_successor_recovery-$V.tar.gz SHA256SUMS release-manifest.json; do
  curl -fsSLO "$URL/$f"
done
sha256sum -c SHA256SUMS
python -m pip install permansson_application_successor_recovery-$V-py3-none-any.whl
permansson-app about                              # version 0.2.0, imported from your environment
```

The wheel pins its two dependencies (`jsonschema` and `referencing`) to
exact versions. To hash-check the dependencies too, run the following from
the repository root of a checkout of `permansson-app-v0.2.0`, with the
downloaded wheel outside that checkout:

```bash
python -m pip install --require-hashes \
  -r apps/permansson/application-successor/requirements-runtime.lock
python -m pip install --no-deps \
  /path/to/downloads/permansson_application_successor_recovery-0.2.0-py3-none-any.whl
```

`release-manifest.json` names the commit, and a clean checkout of that
commit rebuilds the same wheel and sdist bytes
([0.2.0 release record](docs/RELEASE_ACCEPTANCE_0_2_0.md)).

### Install from a source checkout

From the repository root, with offline Draft 2020-12 schema checking:

```bash
python -m pip install './apps/permansson/application-successor[full-schema]'
permansson-app capabilities                       # registered profiles and their exact scopes
permansson-app about                              # where the package is imported from, version, Python
permansson-app resources --full --output /tmp/permansson-resources
```

This source installation reports package metadata 0.3.0. Record its checkout
commit and tree; a source installation does not establish that it is the
published release wheel. The [native release procedure](docs/RELEASE_ACCEPTANCE.md)
qualifies final distribution bytes without a development-version overlay.

Run one numeric profile, then emit and recheck its Lean candidate. The final compiler
command additionally requires the pinned Research library build described in
[`NATIVE_PROOF_REPLAY.md`](docs/NATIVE_PROOF_REPLAY.md#requirements).

```bash
EX=/tmp/permansson-resources/examples
permansson-app finite-private-stage $EX/private_stage.v1.json --output /tmp/ps
cat /tmp/ps/independent_check.json                # status PASS, both saddle sides checked
permansson-app lean-emit --family private-stage $EX/private_stage.v1.json \
  /tmp/ps/private_stage_receipt.json --output /tmp/ps-lean
permansson-app lean-recheck --family private-stage $EX/private_stage.v1.json \
  /tmp/ps/private_stage_receipt.json --candidate /tmp/ps-lean
lake env lean /tmp/ps-lean/ReifiedPrivateStage.lean   # from the repository root, pinned toolchain
```

Successful checked numeric-profile runs write a **new** output directory
with a profile-specific receipt, `independent_check.json` and
`scientific_report.json`. `lp-propose` stores its certificate inside
`proposal.json`; if no certificate is found, it writes only that proposal
and makes no verification claim. `lp-check` consumes a supplied certificate
and writes the independent check and scientific report. Lean candidate
commands and the native `run` wrapper have their own output shapes; see
[`docs/EVIDENCE_AND_RECEIPTS.md`](docs/EVIDENCE_AND_RECEIPTS.md).
Rejected numeric-profile inputs leave no published output directory;
ordinary input/contract errors exit with status 2 and a JSON error on stderr.

## What it computes

26 exact profiles, each with its own command, independent checker and Lean
candidate family. The full table is in
[`docs/CAPABILITY_SCOPES.md`](docs/CAPABILITY_SCOPES.md).

| Area | Commands | Documentation |
| --- | --- | --- |
| Finite kernels, LP certificates, survival, occupation, exit, menus, Bellman, safety, perturbation | `finite-kernel`, `lp-propose`, `lp-check`, `finite-survival`, `finite-occupation`, `finite-exit`, `frozen-menu`, `finite-bellman`, `finite-safety`, `finite-perturbation` | [`NUMERIC_FOUNDATIONS.md`](docs/NUMERIC_FOUNDATIONS.md) |
| Residence monitors, nonlinear classwise objectives | `finite-residence`, `nonlinear-stationary` | [`NUMERIC_RESIDENCE_NONLINEAR.md`](docs/NUMERIC_RESIDENCE_NONLINEAR.md) |
| Patch grammars, typed quotients, adaptive block control | `finite-grammar`, `finite-quotient`, `finite-adaptive-grammar` | [`NUMERIC_GRAMMAR_QUOTIENT.md`](docs/NUMERIC_GRAMMAR_QUOTIENT.md), [`NUMERIC_ADAPTIVE.md`](docs/NUMERIC_ADAPTIVE.md) |
| Robust control: rectangular nature, private-stage saddle | `finite-robust-nature`, `finite-private-stage` | [`NUMERIC_ROBUST_NATURE.md`](docs/NUMERIC_ROBUST_NATURE.md), [`NUMERIC_PRIVATE_STAGE.md`](docs/NUMERIC_PRIVATE_STAGE.md) |
| One-step risk occupancy and cap infeasibility | `one-step-risk`, `one-step-risk-infeasibility` | [`NUMERIC_RISK_OCCUPANCY.md`](docs/NUMERIC_RISK_OCCUPANCY.md) |
| Partial observation | `one-step-belief`, `finite-belief-tree` | [`NUMERIC_BELIEF_CONTROL.md`](docs/NUMERIC_BELIEF_CONTROL.md), [`NUMERIC_MULTISTAGE_BELIEF.md`](docs/NUMERIC_MULTISTAGE_BELIEF.md) |
| CQ-1 finite constitutive certificates and their transport | `finite-cq1`, `finite-cq1-transport` | [`NUMERIC_CQ1.md`](docs/NUMERIC_CQ1.md) |
| W1 contraction, rational algebra witnesses, two-player protocols | `finite-metric`, `finite-algebra`, `finite-multiagent` | [`NUMERIC_METRIC.md`](docs/NUMERIC_METRIC.md), [`NUMERIC_ALGEBRA.md`](docs/NUMERIC_ALGEBRA.md), [`NUMERIC_MULTIAGENT.md`](docs/NUMERIC_MULTIAGENT.md) |
| Native C10 / C11 numeric execution | `run --source-root <checkout>` | below |

Every numeric profile above is bounded: dimensions, horizons and rational sizes are capped,
and Lean reflection often has a smaller cap than the numeric profile. Each
command also runs under one whole-run budget for wall clock, CPU, memory and
output. An exhausted run leaves no output. See
[`docs/EXAMPLES_AND_LIMITS.md`](docs/EXAMPLES_AND_LIMITS.md).

## How results are checked

The pipeline is engine, independent checker, report, Lean candidate,
byte recheck, then pinned compile. Each stage is separate evidence:

- [`docs/IMPLEMENTATION_OVERVIEW.md`](docs/IMPLEMENTATION_OVERVIEW.md) — the pipeline and package layout.
- [`docs/EVIDENCE_AND_RECEIPTS.md`](docs/EVIDENCE_AND_RECEIPTS.md) — receipt fields and the separate levels of evidence. Optima and impossibilities carry certificates such as duals, Farkas rays and saddle mixtures, checked directly.
- [`docs/NATIVE_PROOF_REPLAY.md`](docs/NATIVE_PROOF_REPLAY.md) — compiling a candidate, the axiom audit, and what a pass does not show.

## Verify it yourself

Run these commands from the repository root. The distribution builder
requires a clean checkout; reproducing the published 0.2.0 bytes specifically
requires the release tag's commit, as described in
[the 0.2.0 verification instructions](docs/RELEASE_ACCEPTANCE_0_2_0.md#checking-a-published-release-yourself).

```bash
# unit, CLI and emitter tests (no Lean needed)
python -B -m unittest discover -s apps/permansson/application-successor/tests

# released-interface examples, including numeric-only reflection exclusions;
# --lean compiles and audits each emitted candidate, not the native numeric runs
python apps/permansson/application-successor/scripts/end_to_end.py --lean

# the same against an installed wheel (PYTHONPATH is removed and the app's import
# location is checked, so the run cannot fall back to the source tree)
python apps/permansson/application-successor/scripts/end_to_end.py --app /path/to/venv/bin/permansson-app

# the inventory matches the tracked tree (current counts, dispositions of planned paths)
python apps/permansson/application-successor/scripts/inventory.py --check

# byte-reproducible wheel and sdist from a clean commit, built with the hash-locked tools
# install the locked build tools into the interpreter used by the builder
python -m pip install --require-hashes -r apps/permansson/application-successor/requirements-build.lock
python apps/permansson/application-successor/scripts/build_distributions.py --output /tmp/permansson-dist

# pinned-Lean live replays with semantic mutations (needs `lake build PermanssonResearch`)
cd verification/research && python -B -m unittest discover -p 'test_application_*'
```

Reviewers should start with [`docs/REVIEWER_GUIDE.md`](docs/REVIEWER_GUIDE.md).
The November 1 numeric release and bridge evidence are recorded in
[`docs/ACCEPTANCE_STATUS.md`](docs/ACCEPTANCE_STATUS.md). The
[V2 qualification route](docs/UNIFIED_INTEGRATION_V2.md#evidence-and-qualification)
identifies the separate current candidate checks. The
[roadmap](docs/ROADMAP.md) preserves the earlier plans and maps later bounded
implementations without changing release or independent-acceptance decisions.
`IMPLEMENTATION_MANIFEST.json` records every inventory path with its state
and digest.

## Native C10 / C11 numeric execution

`permansson-app run` invokes the existing C10 or C11 provider with
`--mode numeric`; it never invokes Lean. These routes need an exact
repository source tree, which is checked against the providers' stored SHA-256
pins:

```bash
permansson-app run /tmp/permansson-resources/examples/c10.request.json \
  --source-root /path/to/PermanssonLean --output /tmp/permansson-c10
```

The same command accepts the C11 periodic and multiclass example requests.
Each output directory must be new and **outside the source root**. A source
ZIP can supply byte-identical providers for local inspection, but does not
authenticate a Git commit or enable Lean replay. The wrapper writes
`application_result.json`, with `numeric_status=EXACT_RATIONAL_VERIFIED` and
`lean_status=NOT_EXECUTED`, plus the native receipts and logs.

For compiler replay, invoke the native CLI directly with `--mode replay`:
the [C10 instructions](https://github.com/HMarcusWH/PermanssonLean/blob/09c4341c22dfb22c750bfb02d4eaa4486782b77d/apps/permansson/closure-successor/README.md#run)
and [C11 instructions](https://github.com/HMarcusWH/PermanssonLean/blob/09c4341c22dfb22c750bfb02d4eaa4486782b77d/apps/permansson/closure-successor-c11/README.md#supported-inputs)
specify the clean Git checkout, pinned compiler and provider checks, and fresh
output directory outside the repository. A separate successful compiler run
does not change an earlier numeric wrapper result.

## Evidence import, legacy validation and detached bundles

```bash
permansson-app legacy-validate /path/to/application.json \
  --source-root /path/to/PermanssonLean --output /tmp/legacy-check
permansson-app domain-validate /path/to/known_at_evidence.json --output /tmp/domain-check
permansson-app bundle-inventory /path/to/result_files --scope numeric-only \
  --source-commit <commit> --source-tree <tree> --output /tmp/detached-manifest
permansson-app bundle-verify /path/to/result_files /tmp/detached-manifest/detached_manifest.json \
  --output /tmp/bundle-check
```

- **Legacy validation.** The legacy reader runs the historical offline
  validator without editing the seven original schemas or source.
- **Domain evidence.** `domain-validate` keeps the evidence role, the
  original event and `known_at` dates, the source publication time,
  missingness and uncertainty. It refuses to promote measurement support or
  a simulation into an identified causal transition law. It checks the
  **envelope only**
  ([`docs/DOMAIN_IMPORTS.md`](docs/DOMAIN_IMPORTS.md),
  [`docs/FEDERATION_CONTRACT.md`](docs/FEDERATION_CONTRACT.md)).
- **Detached bundles.** A bundle manifest lists exact relative paths, content
  SHA-256 and source *claims*. Verification checks the bytes and rejects path
  traversal, symlinks and unlisted files. A self-created manifest is not
  independently trusted, so pass `--expected-manifest-sha256` from an
  independent channel when one exists.

## Scientific and release boundaries

The nine dimensions of the original certificate stay separate from numeric
verification and are reported as `null` (not assessed), never as `VALID`,
`PR` or `CERTIFIED`. No `sorry`, custom axioms or placeholder modules simulate
completion. The following are outside this application and are not claimed:

- independent mathematical certification of the original 45 cases and the
  later 11 claims;
- empirical identification;
- a release decision by a numeric run; the separate owner-activated software
  release is recorded in [`RELEASE_ACCEPTANCE.md`](docs/RELEASE_ACCEPTANCE.md);
- the 30-workflow GitHub Actions trust-profile migration (T2). The
  `archive-reproducibility` check itself was repaired separately, in pull
  request #116, under an owner-engineering policy that is not an independent
  security review (`docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V1.md` at the
  repository root).

The original Application Standard 0.1.0 and its digest profile are **not**
reinterpreted as the newer typed-rational identity profile
([`docs/SEMANTIC_DIGEST_PROFILE.md`](docs/SEMANTIC_DIGEST_PROFILE.md)).

All documentation is indexed in [`docs/README.md`](docs/README.md).
