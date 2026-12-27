# Releasing the native application

The current source version is **0.4.1**, with release scope
`successor-native.v2`. Its publication requires an actual successful owner
dispatch of `application-release.yml` on `main`. A merged version change, a
local qualification report or this document does not establish that the
release has been published. The published tag and its authenticated manifest
are the release record.

Version 0.4.1 includes [the receipt validation fixes](../README.md#recheck-a-saved-result)
from [PR #168](https://github.com/HMarcusWH/PermanssonLean/pull/168).
Only the version changes in the v2 release policy. Both distributions must
reproduce the existing request and receipt hashes for all 44 operations.
Keep the [0.4.0 publication](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.4.0)
and its [tagged policy](https://github.com/HMarcusWH/PermanssonLean/blob/permansson-app-v0.4.0/verification/application_successor/native_release_policy.v2.json)
for historical replay.

For 0.3.0, use the [0.3.0 release record](https://github.com/HMarcusWH/PermanssonLean/blob/permansson-app-v0.3.0/apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md)
and its [pinned installation](../README.md#install-030).

The [0.2.0 numeric release record](RELEASE_ACCEPTANCE_0_2_0.md), with scope
`successor-finite-numeric.v1`, is preserved with its original source, run and
distribution hashes. That historical contract still selects the original 26
exact finite profiles. The stricter December
V2 full portfolio candidate policy also remains unchanged and separately scoped.

## Release scope

| Field | Native 0.4.1 contract |
| --- | --- |
| Distribution | `permansson-application-successor-recovery` |
| Interfaces | `permansson-app`, `permansson-native`, `permansson-governance` |
| Compatible numeric interface | Original 26 exact finite profiles, unchanged request and receipt contracts |
| Native interface | 20 profiles, 30 profile/mode pairs and 47 literal examples from the V2 registry |
| [Research interface](RESEARCH_040.md) | 44 operations in eight families, each with a literal example, checked result and replay |
| Platforms | Linux x86_64, CPython 3.12 and 3.13 |
| Installed routes | Builder wheel and wheel rebuilt from the normalized sdist, on each platform |
| Runtime | `/usr/bin/prlimit`, `libseccomp.so.2`, pidfds and single-worker process filters |
| Release authority | Owner engineering policy, activated by an authenticated owner dispatch; no independent security review claimed |
| Receiving source | Generated source only in this release workflow; compiler observations have their own detached route |

The interfaces overlap. Their counts do not represent 46 distinct mathematical
capabilities. Native C10/C11 retain their separate numeric/replay scope and are
exercised as compatibility checks. Aggregate process containment and external
provider admission remain outside this release.

The exact contract is
[`native_release_policy.v2.json`](https://github.com/HMarcusWH/PermanssonLean/blob/main/verification/application_successor/native_release_policy.v2.json).
It binds the profile/mode matrix, all example IDs, both platforms, both
installed routes, the original 26-profile interface and the closed list of
source-only installed skips. It also pins the additional method names and
the input and receipt hashes for all 44 research operations. From the
repository root, run `python3 -B verification/application_successor/research_scope.py --check`
to compare those pins against the source examples. Review all changes
before accepting an intentional policy update with `--write`.

## Build and qualify

Use a clean checkout of the exact source commit. Output directories must be
new and outside the checkout. The following commands assume both supported
Python interpreters and the required Linux runtime are present.

```bash
python3.13 -m venv /tmp/permansson-release-tools
/tmp/permansson-release-tools/bin/python -m pip install --require-hashes \
  -r apps/permansson/application-successor/requirements-build.lock
mkdir /tmp/permansson-native-release
for build in one two; do
  python3.13 -B apps/permansson/application-successor/scripts/build_distributions.py \
    --output "/tmp/permansson-native-release/build/$build" \
    --python /tmp/permansson-release-tools/bin/python
done
python3.12 -B verification/application_successor/native_installed_qualification.py \
  --repo . --build /tmp/permansson-native-release/build \
  --output /tmp/permansson-native-release/py312 --platform linux-x86_64-cpython-3.12
python3.13 -B verification/application_successor/native_installed_qualification.py \
  --repo . --build /tmp/permansson-native-release/build \
  --output /tmp/permansson-native-release/py313 --platform linux-x86_64-cpython-3.13
python3.13 -B verification/application_successor/native_release_gate.py inspect \
  --repo . --build /tmp/permansson-native-release/build \
  --qualification-py312 /tmp/permansson-native-release/py312 \
  --qualification-py313 /tmp/permansson-native-release/py313
```

For offline qualification, supply `--wheelhouse /path/to/locked-wheels` to each
qualification invocation. That directory must already contain the exact
hash-locked build and runtime wheels. Without it, pip downloads only the
hash-locked requirements. The producer records which provisioning route ran.

Each platform invocation:

1. Checks the complete clean source commit and both byte-identical builds.
2. Verifies the wheel's complete package payload and metadata against source.
3. Runs every selected application method against source. Every method must pass.
4. Builds the normalized sdist wheel twice and compares the complete wheel payload.
5. Installs each distribution route in a fresh environment and checks import
   origins, metadata, all packaged resources and dependency consistency.
6. Runs the exact application method set against installed imports. The 15
   explicitly listed checkout-only tests may skip in the source-free mirror
   only because all their source executions already passed. No test is
   removed merely because it fails.
7. Runs all 47 native examples through the installed `permansson-native`
   command, independently rechecks every receipt, and retains literal bytes.
8. Exports all research requests and runs and replays each in fresh workers.
   Both sets of bytes must agree with the reviewed policy.
9. Runs the 26-profile numeric walkthrough, including its LP certificate
   checker, and the three C10/C11 compatibility requests; checks the governance CLI.

The final inspection re-derives method coverage, installed identities and
literal hashes from the raw records. All four routes must agree on every
request, receipt and generated source. This yields **188 V2 and 176 research example executions**.
Each execution includes a producer run and an independent receipt replay.
The local inspection records these observations. Publication requires the
separate owner workflow.

## Detached receiving-source compilation

After the four installed routes agree, execute the registered literal Lean
subjects once each using the pinned compiler and prepared research libraries:

```bash
python3.13 -B verification/application_successor/native_release_gate.py receive \
  --repo . --build /tmp/permansson-native-release/build \
  --qualification-py312 /tmp/permansson-native-release/py312 \
  --qualification-py313 /tmp/permansson-native-release/py313 \
  --python /path/to/python3.13 --wheelhouse /path/to/locked-wheels \
  --compiler /path/to/lean --compiler-sha256 COMPILER_SHA256 \
  --output /tmp/permansson-native-release/receiving
```

`receiving-observations.json` binds each literal subject and generated source
to the actual compiler executable, source commit/tree, positive replay,
axiom/type checks and targeted semantic rejection. Equal bytes across the four
routes allow reference to this one observation; they do not become four
compiler runs. A failed or interrupted run remains a failure/diagnostic record.
The ordinary application receipts and hosted software release manifest retain
`lean_status=NOT_EXECUTED`; they do not import the authority of this detached run.

## Publish from GitHub

The manual workflow keeps five jobs: repeated build, one qualification job per
Python platform, authenticated gate and publication. Its default token is
read-only. Only the publication job receives `contents: write`; no job name
can replace an ordinary required check.

After the final source has merged and its required checks succeed, the owner
dispatches `application-release.yml` on `main`, confirms version `0.4.1` and
selects `publish`. The gate:

- authenticates the repository, exact commit, manual event, owner and triggering
  owner, run attempt and successful producer jobs through GitHub;
- downloads every producer artifact and verifies the digest GitHub recorded;
- re-derives the complete four-route qualification from raw evidence;
- binds the policy, source, distribution bytes and exact scope in
  `Permansson.App.NativeReleaseManifest.v1`;
- writes release notes and checksums from those verified records.

The publication job creates `permansson-app-v0.4.1` at that commit with exactly
four assets: wheel, sdist, `SHA256SUMS` and `release-manifest.json`. Its final
verification downloads all four again and checks the tag and hashes. The paper
and reference guide have their own publication assets and version.

The [archive policy v3](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V3.md)
records the exact workflow transition. Policies v1/v2 and the historical
archive are preserved. No independent review is asserted by that transition.

## What is established

The native manifest establishes which software bytes passed the selected
installed platform matrix under owner engineering release authority. It does
not establish that a declared empirical model is identified, that conditional
premises are true, that all historical review cases are accepted, or that an
external process provider has been admitted. These remain explicit separate
contracts; routine use of the native application does not require completion
of the full portfolio certificate.
