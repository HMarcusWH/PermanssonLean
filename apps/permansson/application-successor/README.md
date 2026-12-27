# Permansson application successor

Permansson calculates exact values and interval bounds for finite strategic
worlds. A second calculation checks the result against the same inputs.
The saved record of that calculation is called a **receipt**.

**Can you tell two starting states apart by observing what happens next?**
In one [packaged example](docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
the states look identical under the usual rule. Change the rule and one
observation tells you the starting state with certainty.

[Try 0.4.1](docs/RESEARCH_040.md) · [Install 0.4.1](#install-the-published-release) · [Recheck a receipt](#recheck-a-saved-result) · [Pick an example](docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples) · [Numeric commands](#what-it-computes) · [Guide index](docs/README.md)

## Quick start

### Run a 0.4.1 research calculation

Start with [the two-state experiment](docs/RESEARCH_040.md). Install the
application, change the target frequency and see why a closed class fails
the new target. For another question, use `permansson-native --research-list`
to find a calculation and its paper references. All 44 research operations
include editable requests and a separate numerical check.

### Install the published release

Follow the [0.4.1 installation and checks](docs/RESEARCH_040.md#get-the-application).
The wheel includes the examples. No source checkout or Lean installation is needed.
Verify the tag and manifest in [GitHub Releases](https://github.com/HMarcusWH/PermanssonLean/releases)
before treating a build as published.

#### Worker prerequisites

- **Host** — Linux x86_64, CPython 3.12 or 3.13 with `venv` and pip, Bash, `curl`, `sha256sum` and `cmp`.
- **Worker** — `/usr/bin/prlimit`, `libseccomp.so.2`, working `pidfd_open` and permission to use the single-worker process filters.
- **Files** — use a writable home directory on a filesystem that supports hard links and running a virtual environment. The commands create a fresh directory there.

### Recheck a saved result

Version 0.4.1 fixes checks that could accept an invalid distance table,
a reordered state axis, missing or surplus witness coordinates, or a JSON
boolean in place of a number. The checkers also validate the original
intervention, private-stage and risk requests. An incomplete invariant
transport now produces a validation error.

Keep the original request, receipt and version together. Use a fresh 0.4.1
environment and a new output directory. Confirm the installed version with
`permansson-app about`. For a numeric profile, rerun the original command and
compare its result with the saved one. To check a saved metric certificate
directly, use the [metric replay](docs/NUMERIC_METRIC.md#check-a-saved-receipt).
For a native request, follow the [verification example](docs/UNIFIED_INTEGRATION_V2.md#evaluate-a-particular-request).
Investigate rejections before relying on an earlier result.

### Reproduce an earlier release

Use the [0.4.0 release](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.4.0)
with its [original installation guide](https://github.com/HMarcusWH/PermanssonLean/blob/permansson-app-v0.4.0/apps/permansson/application-successor/docs/RESEARCH_040.md#get-the-application).
The [0.2.0 instructions](#historical-numeric-release-020) cover the November release.

#### Install 0.3.0

The commands below reproduce [0.3.0](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0)
with its original checksums.

Open a fresh Bash session in any directory. Choose your Python command on the
first line. Run the blocks in order in that shell. `set -e` stops the session
if a download, check or installation fails.

```bash
py=python3.13  # or python3.12
set -e
unset PYTHONPATH PYTHONHOME
work=$(mktemp -d "$HOME/permansson-0.3.0.XXXXXXXX")
cd "$work"
echo "$work"
V=0.3.0
url="https://github.com/HMarcusWH/PermanssonLean/releases/download/permansson-app-v$V"
stem="permansson_application_successor_recovery-$V"
wheel="$stem-py3-none-any.whl"
for file in "$wheel" "$stem.tar.gz" release-manifest.json SHA256SUMS; do
  curl -fsSLo "$file" "$url/$file"
done
echo '4fc829bdec3f3b76d2aba28d52ddf83a712f38d81b4ea2387c78f009f1b13b42  SHA256SUMS' | sha256sum -c -
sha256sum -c SHA256SUMS
```

Expect four `OK` lines. The first checks the checksum file itself. Its three
entries cover the wheel, source distribution and release manifest. Check the
manifest against [the release commit](https://github.com/HMarcusWH/PermanssonLean/commit/399623db9407083eb9edebc9df31f9c349efe479)
and [publication run](https://github.com/HMarcusWH/PermanssonLean/actions/runs/49548983196),
then install the wheel in its own environment.

```bash
"$py" -I - <<'PY'
import json, platform, sys
from pathlib import Path
m = json.loads(Path("release-manifest.json").read_bytes())
assert m["source"]["commit"] == "399623db9407083eb9edebc9df31f9c349efe479"
assert m["activation"]["run_id"] == 49548983196
assert m["tag"] == "permansson-app-v0.3.0" and m["scope"] == "successor-native.v1"
assert m["coverage"]["installed_routes"] == 4
system = platform.system().lower()
minor = f"{sys.version_info.major}.{sys.version_info.minor}"
host = f"{system}-{platform.machine()}-{sys.implementation.name}-{minor}"
if host not in m["subject"]["platforms"]:
    raise SystemExit(f"Unsupported platform: {host}")
print(m["tag"], host)
PY
"$py" -m venv .venv
. .venv/bin/activate
python -m pip install --only-binary=:all: "./$wheel"
python -m pip check
permansson-app about
```

Look for `No broken requirements found.`, `distribution_version` equal to
`0.3.0` and a `location` inside the new `.venv` under `site-packages`.
A different location means the shell is selecting another installation.
Start again in a fresh shell if any check fails. For a digest mismatch,
compare the four files with the release before trying another download.

**Next, keep this environment active.** Use the
[local example guide](docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
to run one example and verify the saved result. To change one input, follow
“First replay” at the top of the [current walkthrough](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/APPLICATION_WALKTHROUGH.md).

Run `deactivate` when you finish. To return later, change to the directory
printed above and run `. .venv/bin/activate`.

The wheel pins `jsonschema` and `referencing`. For an installation that also
checks dependency hashes, save the [runtime lock from the release commit](https://github.com/HMarcusWH/PermanssonLean/blob/399623db9407083eb9edebc9df31f9c349efe479/apps/permansson/application-successor/requirements-runtime.lock)
as `requirements-runtime.lock` alongside the four downloads. In a fresh
environment use `python -m pip install --only-binary=:all: --require-hashes -r requirements-runtime.lock`
followed by `python -m pip install --no-deps "./$wheel"` in place of the wheel
installation above. Keep the same dependency and version checks.

### Choose a command

| Goal | Start with |
| --- | --- |
| Calculate or verify a V2 request | `permansson-native` and the [example runner](docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples) cover 20 profiles, 30 profile/mode pairs and 47 cases. |
| Explore 0.4.1 operations | [Find the right calculation](docs/RESEARCH_040.md#choose-a-calculation) and export its inputs with `permansson-native --research-example NAME`. |
| Use an established numeric command | `permansson-app capabilities` and the [26-profile reference](docs/CAPABILITY_SCOPES.md) describe the compatible numeric interface. |
| Inspect evidence and assumptions | `permansson-governance --help` and the [domain guide](docs/DOMAIN_IMPORTS.md) describe the records required for each task. |

Some questions appear in both calculation interfaces, so their profile counts
overlap. The [release procedure](docs/RELEASE_ACCEPTANCE.md) checks both the
direct wheel and a wheel rebuilt from the source distribution on each Python
minor. Each calculation remains conditional on its inputs and assumptions.
Generated Lean text has status `NOT_EXECUTED` until a separate compiler run
provides evidence for that particular source. The software release makes
no claim of independent security review, independent mathematical acceptance
or empirical identification.

## Using the research checkout

The [source installation](#install-from-a-source-checkout) is for development.
The [C10 and C11 wrappers](#native-c10--c11-numeric-execution) require pinned
source files. The [external provider pipeline](docs/NATIVE_PIPELINE_CANDIDATE.md)
has its own host and qualification requirements. The
[private offline evaluation kit](https://github.com/HMarcusWH/PermanssonLean/blob/main/tools/offline_evaluation/README.md)
expects a development delivery with additional inventory and qualification
files. The four public release assets alone cannot build that kit.

## Read the mathematics

The [current guide](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/UNIFIED_INTEGRATION.md#read-the-new-chapters)
connects the native interface to the v2.1.0 manuscript and reference.
The [earlier reading map](docs/PAPER2_MAPPING.md) connects the 26 numeric
profiles to the reviewed v2.0.1 manuscript and its residual questions.

## Historical numeric release 0.2.0

Use this route only to reproduce the [1 November 2026 release](docs/RELEASE_ACCEPTANCE_0_2_0.md#released-versions).
Start in another fresh Bash session with a separate environment so that the
older wheel does not replace 0.3.0. The November wheel predates the V2 runner.

```bash
set -e
work=$(mktemp -d "$HOME/permansson-0.2.0.XXXXXXXX")
cd "$work"
python3.13 -m venv .venv  # or python3.12
. .venv/bin/activate
V=0.2.0
URL=https://github.com/HMarcusWH/PermanssonLean/releases/download/permansson-app-v$V
for f in permansson_application_successor_recovery-$V-py3-none-any.whl \
         permansson_application_successor_recovery-$V.tar.gz SHA256SUMS release-manifest.json; do
  curl -fsSLO "$URL/$f"
done
sha256sum -c SHA256SUMS
python -m pip install permansson_application_successor_recovery-$V-py3-none-any.whl
permansson-app about
```

Expect version `0.2.0` and the new environment's package location. To check
the dependencies by hash, use a checkout of tag `permansson-app-v0.2.0` and
the download directory saved in `$work`. From that checkout's root, substitute
these commands for the installation step above.

```bash
python -m pip install --require-hashes \
  -r apps/permansson/application-successor/requirements-runtime.lock
python -m pip install --no-deps \
  "$work/permansson_application_successor_recovery-0.2.0-py3-none-any.whl"
```

Use the [November verification instructions](docs/RELEASE_ACCEPTANCE_0_2_0.md#checking-a-published-release-yourself)
to compare both distributions with a rebuild of that tag.

## Install from a source checkout

For development, start a separate Bash session at the repository root
with the same [host prerequisites](#install-the-published-release) and Git.
Use a fresh virtual environment. The `full-schema` option is a compatibility
alias for dependencies already included with this version.

```bash
set -e
unset PYTHONPATH PYTHONHOME
work=$(mktemp -d "$HOME/permansson-source.XXXXXXXX")
echo "$work"
git rev-parse HEAD 'HEAD^{tree}'
python3.13 -m venv "$work/.venv"  # or python3.12
. "$work/.venv/bin/activate"
python -m pip install './apps/permansson/application-successor[full-schema]'
python -m pip check
permansson-app about
permansson-app capabilities
permansson-app resources --full --output "$work/resources"
```

Keep the commit and tree printed by Git alongside any results. The source
installation reports version 0.4.1. Only the [release record](docs/RELEASE_ACCEPTANCE.md)
binds the published artifacts to the release commit.

### Run a compatible numeric profile

From the same shell, check the two sides of a saddle point. Then generate a
Lean candidate and recheck its bytes. You can run all three commands
without installing Lean.

```bash
input="$work/resources/examples/private_stage.v1.json"
permansson-app finite-private-stage "$input" --output "$work/stage"
cat "$work/stage/independent_check.json"
permansson-app lean-emit --family private-stage "$input" \
  "$work/stage/private_stage_receipt.json" --output "$work/stage-lean"
permansson-app lean-recheck --family private-stage "$input" \
  "$work/stage/private_stage_receipt.json" --candidate "$work/stage-lean"
```

Expect `PASS` in `independent_check.json`. To compile the candidate, first
prepare the [pinned research library](docs/NATIVE_PROOF_REPLAY.md#requirements).
Then run `lake env lean "$work/stage-lean/ReifiedPrivateStage.lean"` from the
repository root.

Successful checked numeric runs write a new directory with a profile-specific
receipt, `independent_check.json` and `scientific_report.json`. The `lp-propose`
command stores its certificate in `proposal.json`. If it finds no certificate,
it writes only the proposal and makes no verification claim. The `lp-check`
command checks a supplied certificate and writes the independent check and
report. [Lean candidate and native wrapper outputs](docs/EVIDENCE_AND_RECEIPTS.md)
have their own formats. Rejected numeric inputs leave no published output
directory. Ordinary input errors return exit code 2 with JSON on standard
error.

## What it computes

The compatible numeric interface covers 26 exact profiles, each with its own
command, independent checker and Lean candidate family. The full table is in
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

Choose the checks relevant to your review. Run each from the repository
root with the selected environment active. The distribution builder requires
a clean checkout. For a byte comparison use the commit in the matching
[release manifest](https://github.com/HMarcusWH/PermanssonLean/releases). For older results see the
[0.3.0 manifest](https://github.com/HMarcusWH/PermanssonLean/releases/download/permansson-app-v0.3.0/release-manifest.json)
or the [0.2.0 verification instructions](docs/RELEASE_ACCEPTANCE_0_2_0.md#checking-a-published-release-yourself).

```bash
# unit, CLI and emitter tests (no Lean needed)
python -B -m unittest discover -s apps/permansson/application-successor/tests

# released-interface examples, including numeric-only reflection exclusions;
# --lean compiles and audits each emitted candidate, not the native numeric runs
python apps/permansson/application-successor/scripts/end_to_end.py --lean

# the same against an installed wheel (PYTHONPATH is removed and the app's import
# location is checked, so the run cannot fall back to the source tree)
python apps/permansson/application-successor/scripts/end_to_end.py --app "$(command -v permansson-app)"

# the inventory matches the tracked tree (current counts, dispositions of planned paths)
python apps/permansson/application-successor/scripts/inventory.py --check

# byte-reproducible wheel and sdist from a clean commit, built with the hash-locked tools
# install the locked build tools into the interpreter used by the builder
python -m pip install --require-hashes -r apps/permansson/application-successor/requirements-build.lock
python apps/permansson/application-successor/scripts/build_distributions.py --output "$(mktemp -d)/dist"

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
pins. From the repository root, continue in the shell from the
[source installation](#install-from-a-source-checkout) with the exported
examples in `$work/resources`.

```bash
permansson-app run "$work/resources/examples/c10.request.json" \
  --source-root "$PWD" --output "$work/c10"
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

From the repository root, continue after the
[private-stage calculation](#run-a-compatible-numeric-profile) at the same
commit. Validate an original synthetic record, inventory the three output
files from the calculation and check their hashes. The manifest records
the commit and tree you supply. Use a fresh output directory for each run.

```bash
permansson-app legacy-validate application/examples/exact_gr_minimal/application.json \
  --source-root "$PWD" --output "$work/legacy-check"
permansson-app bundle-inventory "$work/stage" --scope numeric-only \
  --source-commit "$(git rev-parse HEAD)" --source-tree "$(git rev-parse 'HEAD^{tree}')" \
  --output "$work/detached"
permansson-app bundle-verify "$work/stage" "$work/detached/detached_manifest.json" \
  --output "$work/bundle-check"
```

Expect `contract_valid=true` with `scientific_claims_verified=false`, then
`HASH_INTEGRITY_VERIFIED` with `origin_authenticated=false`.

- **Legacy validation.** The legacy reader runs the historical offline
  validator without editing the seven original schemas or source.
- **Domain evidence.** See `permansson-app domain-validate --help` for the
  arguments. This check keeps the evidence role, the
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
