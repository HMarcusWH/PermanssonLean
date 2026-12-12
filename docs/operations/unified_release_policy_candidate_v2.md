# Unified successor qualification and inactive release policy v2

This candidate adds an offline installed-artifact runner, an isolated prerelease
metadata overlay, and a staged qualification workflow. It does not activate a
release or replace an existing required check. The original numeric release
policy still selects exactly 26 profiles, the active package metadata remains
`0.2.0`, and the C10/C11 routes and historical release claims remain unchanged.

The machine-readable contracts are
[`artifact_scope.v2.json`](../../research/post_v201/unified_integration/artifact_scope.v2.json),
[`platform_matrix.v2.json`](../../research/post_v201/unified_integration/platform_matrix.v2.json),
and [`release_policy_candidate.v2.json`](../../research/post_v201/unified_integration/release_policy_candidate.v2.json).
The exact historical anchor is commit
`5d15113348be61000e2bf764a3eaf1fd88c10099`, tree
`b497c01599a45013812a6135de582a48da37556f`.

## Version and source identity

The prospective distribution version is
`0.3.0.dev20261209+g<full-source-commit>`. The full 40-character commit suffix
binds a candidate version to one source commit; it is not truncated. The runner
requires the exact requested commit and tree, an entirely clean checkout, and
ancestry from the preserved anchor. It rejects a dirty working tree instead of
quietly qualifying an earlier HEAD.

The runner constructs the application from the selected Git object bytes.
Ignored files, untracked modules, ambient build products and a caller's
`PYTHONPATH` do not become distribution inputs. Only the project version in
`pyproject.toml` and `permansson_app.__version__` change in an isolated copy
outside every Git checkout. An overlay receipt records both original and
modified file digests, and a complete file comparison rejects additional
changes. Active source metadata is never rewritten by this operation.

The preserved builder is reused without editing its source or its historical
record format. Its isolated-copy record correctly has no Git source identity;
the enclosing v2 record separately binds the selected commit, tree, original
input hashes and exact version overlay. The candidate must not be published
under `0.2.0`, and a candidate version is not a release authorization.

## What the qualification runner executes

The entry point is
[`unified_installed_qualification.py`](../../verification/research/unified_installed_qualification.py).
It requires two actual Linux x86_64 CPython interpreters, one 3.12 and one 3.13.
It probes their actual versions; two paths to the same minor version do not
satisfy the matrix. Windows, macOS, other architectures and other Python minors
remain unqualified.

All environments are fresh. The runner installs the unchanged build and test
locks with `--require-hashes`, `--only-binary=:all:` and `--no-index` from an
explicitly supplied wheelhouse. Missing dependencies fail the run. Network
provisioning is a separate, visible preparation step; qualification does not
silently fetch a package, provider executable, source repository or workflow.

The required sequence is:

1. Run the unchanged historical installed-application qualification on both
   Python minors in a separate clean checkout of the exact anchor. Run the
   complete historical PR155 candidate CLI there as well, including its
   original distribution and receiving-proof requirements. Its older PR154
   protected-source checks remain intact.
2. Execute the complete application source contract on the clean enlarged
   candidate with its unchanged historical metadata. Record every discovered
   method and require actual passing outcomes.
3. Build the prerelease wheel and normalized sdist twice with the locked
   tools. Require repeated wheel and sdist bytes to match. Rebuild a wheel
   twice from the exact normalized sdist, require those bytes to match, and
   compare the complete direct and rebuilt wheel payloads.
4. Install each distribution route in each Python minor. Verify installed
   module location, distribution and module versions, complete packaged
   resource bytes, closed candidate registry and fixture catalog. Run the
   application test methods against a mirror with all package source modules
   removed, so inserting that mirror into `sys.path` cannot supply application
   code.
5. Execute every packaged candidate example through the installed isolated
   CLI, then independently replay its receipt. Every registered profile/mode
   pair must have an example. All four route/platform combinations must
   produce identical literal request, receipt and generated-source bytes.
6. For registered receiving adapters, reconstruct and check the legacy
   subject from the installed request and receipt, require its generated
   source to equal the unified candidate's source exactly, and perform a
   fresh pinned-compiler positive, audit and semantic-negative execution.
   Preserve source, logs, types, axioms, dependency and direct-object hashes.

One literal subject-specific compiler execution is recorded after the four
installed routes agree on its bytes. It is not described as four independent
compiler runs. A route without a registered independent replay adapter keeps
`GENERATED_SOURCE_ONLY_REPLAY_ADAPTER_NOT_REGISTERED`. It receives no substitute
execution claim.

The exact frozen test
`test_packaging_metadata.PackagingMetadataTests.test_version_and_description_do_not_overstate`
requires `0.2.0`. It runs unchanged at the historical anchor and in the candidate
source-contract lane. It is explicitly excluded from the prerelease installed
lane, where exact distribution/module/overlay version checks replace that
historical version assertion. The 15 specifically enumerated checkout-only
methods in the artifact scope may be skipped in the source-free installed
mirror only after actually passing in the same candidate source lane. Other
skips, omitted method IDs, equal-count substitutions, loader errors and failures
block qualification.

## Running a prepared candidate

The checkout must already be committed and its selected Lean sources built.
The historical checkout must also contain the exact anchor and the dependency
objects required by its unchanged gate. Sharing an already pinned dependency
checkout is allowed; both original dependency verification and the new
receiving snapshot still inspect their own declared revisions and objects.
The outer CPython 3.12 driver needs the locked build and test dependencies,
including `packaging==26.3` for wheel metadata checks. Prepare it in a fresh
virtual environment outside the checkout using the same offline wheelhouse.
Invoke that environment's launcher directly so it retains its package paths.

```bash
python3.12 -B -m verification.research.unified_installed_qualification \
  --repo /path/to/clean-candidate \
  --head FULL_CANDIDATE_COMMIT \
  --tree FULL_CANDIDATE_TREE \
  --python /path/to/python3.12 \
  --python /path/to/python3.13 \
  --wheelhouse /path/to/provisioned-hash-locked-wheels \
  --historical-checkout /path/to/clean-pr155-anchor \
  --compiler /path/to/pinned/lean \
  --compiler-sha256 RECEIVER_SELECTED_COMPILER_SHA256 \
  --output /path/to/new-output-directory
```

`qualification.json` is written only after all selected replay steps finish.
Failures after output setup produce `failure.json` and retained diagnostics.
Input validation can fail before the output directory exists.
Successful evidence is exported under `delivery/` with an
exact member inventory; virtual environments, source mirrors and build working
copies are excluded. The exported inventory is not self-authenticating.

## Scope that remains blocked

The maximum successful status of this runner is
`SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED`.

The I05 supervisor candidates still require isolated host qualification and
independent review. The public gate admits no aggregate backend. A cgroup
CPU rate is not a cumulative CPU budget, process-group cleanup does not contain
arbitrary detached descendants, and sampling does not establish a hard joint
memory/CPU limit. Provider escape prevention, cancellation and supervisor-death
lifetime guarantees need real enforceable mechanisms and kernel controls.
There is no permissive external-provider fallback.

The receiving executor records its narrower local compiler observations. Its
direct-object inventory does not establish complete object/source
correspondence; its resource profile does not imply aggregate provider
containment. These limitations remain explicit in every returned proof record.
Compiler success does not authenticate GitHub provenance, independent review,
scholarly novelty or empirical identification.

## Staged workflow and artifact provenance

[`unified_workflow_candidate/qualification.yml`](unified_workflow_candidate/qualification.yml)
is outside `.github/workflows`. Its manifest records the exact candidate bytes,
all 26 preserved active workflow hashes, immutable action pins, unique proposed
job names, permissions and trigger. There are no publishing commands or write
permissions. Candidate qualification itself does not require policy activation.

The staged workflow uses `workflow_dispatch` and read-only permissions. It
checks the two real interpreter paths and all three lock files before
downloading wheels. It then installs the outer driver from the wheelhouse
with hash verification and the index disabled.

The producer checks the [Linux x86_64 Lean archive](https://github.com/leanprover/lean4/releases/tag/v4.34.0)
and [audit script](https://github.com/leanprover/lean-action/blob/24581d74d674803a25a81b10b059c5c0cdd344c6/scripts/run_axiom_audit.sh)
against fixed SHA-256 values before extraction or execution. This removes
the moving elan installer. The PR155 matrix selects Lean, Lake, five shared
libraries and the dependency lock. The build downloads the Mathlib cache for
imports in both roots, builds Cli and PermanssonResearch and runs the pinned
axiom audit. Before offline replay the producer rechecks the binaries, exact
historical checkout, shared package sources and required object directories.
The compiler digest passed to the runner comes from the historical matrix.
The validator separately pins the entire staged workflow.

The producer's step limits total 346 of 360 minutes including diagnostics,
with 245 minutes for offline replay. These are proposed limits. The historical
commands alone allow 520 minutes in aggregate. The job logs disk and memory
snapshots and measures replay with GNU time. Measure a complete cold run on
the actual runner before activation, including peak storage, memory and the
20-minute verifier. A timeout blocks qualification. A split run would need
separate binding and review of evidence across jobs.

The success artifact contains only the complete evidence directory and uses
the actual run, attempt and full event commit in its name. A producer failure
records the individual step outcomes even before Python setup completes. A
separate 14-day upload includes those outcomes and any `failure.json`. Runner
loss or cancellation can still prevent upload.

A separate read-only verifier uses the GitHub API to obtain the exact run
attempt, successful producing job, workflow bytes, commit tree and artifact
metadata. It checks creation time against that job, checks GitHub's artifact
digest, rejects unsafe archives, and rechecks every member against the
inventory. It binds the embedded source/event/run/attempt context to those
independently fetched facts. The verifier retains a separate receipt with
selected API fields, workflow hash, job times, archive size and digest.
Both successful artifacts have 30-day retention. Preserve original API
observations separately for independent review. Passing caller-written JSON to the pure validators
does not authenticate a run. Even API-verified provenance does not authorize a
release or authenticate a reviewer.

The staged policy keeps owner and independent scope decision references empty.
It distinguishes engineering, mathematical, scholarly and empirical review.
Adding approval booleans, changing the old full-scope profile set, reusing a
required-check context name, altering an action pin, borrowing another attempt's
artifact or requiring the policy to activate itself is rejected by executable
adversarial controls.

## JavaScript action runtime review

Inspection of the immutable `action.yml` sources confirms that the selected
[checkout pin](https://github.com/actions/checkout/blob/11d5960a326750d5838078e36cf38b85af677262/action.yml),
[setup-python pin](https://github.com/actions/setup-python/blob/a26af69be951a213d495a4c3e4e4022e16d87065/action.yml),
and [upload-artifact pin](https://github.com/actions/upload-artifact/blob/ea165f8d65b6e75b540449e92b4886f43607fa02/action.yml)
declare `node20`. The manifest records the retrieved action-source digests
and URLs. The staged producer runs the verified audit script directly.

Runtime support and migration remain a separate unresolved activation review.
This change neither substitutes an unreviewed newer action nor claims those
Node20 declarations are a current platform-support guarantee. A later migration
must review exact replacement bytes, nested actions, permissions, source/event
binding and check names, then repeat qualification on the actual receiving
environment. All active action pins remain unchanged here.
