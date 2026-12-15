# Archive successor policy v3: native application release

Policy v3 records the narrow transition from the 0.2.0 numeric release workflow
to the native 0.3.0 software release. Its authority is the owner's engineering
decision, effective through merge into `main`. It does not record an
independent security review, mathematical acceptance or an actual release
activation. Activation still requires an authenticated owner dispatch at the
exact merged source.

## Preserved contracts

The repository still has exactly 26 workflow files. The ordinary required
checks, their names and source-binding commands are unchanged. The application
release workflow still runs only on manual dispatch on `main`, uses the same
five job names, and has one `contents: write` job: `release-publish`. Other jobs
remain read-only. Checkout credentials are not persisted; the action references
remain immutable source pins. No required check can be replaced by a release job.

The historical `archival/v0.2.0` tree, original T verifier, accepted B source,
packaged historical closure and the recorded PR #113 failure are unchanged.
Policies v1 and v2 remain in the repository with their original bytes and
continue to parse for their historical sources.

## Exact transition

[`archive_successor_policy_v3.json`](../../verification/research/archive_successor_policy_v3.json)
binds the preceding v2 policy by SHA-256 and records its original application
release workflow blob. It approves the native release workflow and current
integrity contract at explicit Git blob identities. These are reviewed source
pins, not a claim that the policy authenticates its own independent review.

The workflow calls:

- `verification/application_successor/native_installed_qualification.py` for
  both installed routes on each supported Python platform;
- `verification/application_successor/native_release_gate.py` to authenticate
  the owner dispatch and producer artifacts, re-derive all four route records,
  and verify the four published assets;
- the unchanged reproducible distribution builder for the wheel and sdist.

The existing archive gate reads policy v3 by default. The PR #113 migration
readers select the newest policy present in the source they inspect and set
aside only the application release workflow at its recorded blob. An unknown
workflow, changed required context or wrong blob still fails. The original
v2 numeric gate and full portfolio candidate policy are preserved; the new
native release has its own explicit policy and evidence format.

## Release scope

The native policy qualifies the compatible 26-profile finite numeric
interface and the 20-profile V2 native interface on Linux x86_64 CPython 3.12
and 3.13, from both wheel and normalized-sdist wheel routes. It checks all 47
literal examples on all four routes, with exact method identities and
source-only skip accounting. Profile counts overlap and are not additive.

The release manifest retains `lean_status=NOT_EXECUTED`. Detached receiving
observations can execute the registered literal subjects after all four routes
agree; they do not activate the release or imply independent acceptance.
Aggregate containment, external providers and the full portfolio certificate
retain their separate obligations.

Use the [application release procedure](../../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md)
for build, qualification, inspection, optional compiler replay and publication.
The [v2 contract](ARCHIVE_SUCCESSOR_CONTRACT_V2.md) describes the earlier numeric
release transition and remains historical documentation.
