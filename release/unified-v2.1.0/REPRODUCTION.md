# Reproduction and publication

Run commands from the repository root unless a different directory is shown.
Use a fresh output directory for each build or qualification attempt.

## 1. Prepare the publication artifacts

Finish the application and document source changes. Follow
[the manuscript build instructions](../../paper2/v2.1.0/README.md) to generate
the statement/source catalogs, reproduce both PDFs in two clean directories
with the fixed epoch, inspect the page/font/link audit and review the rendered
pages. Preserve the actual build receipts and create the source companion.

The paper and guide are author publications; their review status is included
in the manifest. Use the exact source companion and PDF bytes recorded there.
This preparation occurs before the final source commit so the committed tree
contains the reviewed artifacts and their actual reproduction evidence.

## 2. Refresh the joined source index

After the application and publication inputs are final, before committing:

```sh
python -B release/unified-v2.1.0/refresh.py --write
python -B release/unified-v2.1.0/refresh.py --check
```

This checks the file and scope index. It does not execute the application,
run Lean, decide independent reviews or create a release. Actual execution
and publication evidence is recorded separately after the source commit.
Refresh the application inventory and full integration source-selection
catalog with their existing maintainers when their inputs have changed.

## 3. Commit and qualify the application

Commit the final source, documentation, catalogs and publication artifacts.
Use that exact commit for validation. Normal repository CI remains the
required check for the PR. Earlier PR-head results retain their identities.

Follow the [native release instructions](../../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md).
The manual `application-release.yml` workflow builds the distribution twice,
qualifies both supported Python minors, validates the four installed routes
and permits only the final publisher job to write release assets.

The native qualifier is
`verification/application_successor/native_installed_qualification.py`.
Use its `--help` for the exact local build, interpreter, wheelhouse and output
arguments. Local qualifications use the same source and asset contracts but
retain a local evidence origin. Detached receiving-proof execution must bind
the actual compiler, source commit/tree, literal request and generated source.
The hosted software release keeps `lean_status=NOT_EXECUTED`.

Keep new qualification receipts outside the checkout. If a correction changes
the committed source, identify the new commit and repeat the affected checks.
Do not relabel an earlier receipt with a new source identity.

## 4. Merge and publish

Merge only after the applicable PR checks pass. Inspect the checks on the
actual merge commit before release. With an authenticated GitHub CLI and the
final merge on `main`, the owner can start application publication with:

```sh
gh workflow run application-release.yml \
  --repo HMarcusWH/PermanssonLean --ref main \
  -f version=0.3.0 -f publish=true
```

Inspect that run's actual commit. If `main` has moved beyond the reviewed
release source, reconcile and qualify the new source before publishing.
The gate checks the initiating identity, workflow event, jobs, artifacts and
source bindings; manual publication does not bypass those checks.

The application tag is `permansson-app-v0.3.0`, with exactly four assets:
the wheel, source distribution, `SHA256SUMS` and `release-manifest.json`.
Publish the paper, guide, source companion, publication manifest and their
checksums separately under `permansson-paper-v2.1.0`, targeting the final
source commit. Do not overwrite an existing version or point the tag at an
earlier candidate. A GitHub release is an actual delivery operation, separate
from generating files or preparing a tag name.

## 5. Verify the downloads

Verify the final release links, install the downloaded wheel in a fresh
supported environment, run a packaged example, and compare the published
paper/reference hashes with the manifest. Preserve any failed observation;
correct a real release defect with a new source commit and affected replay.
Optional full-portfolio qualification uses its existing separate runbooks.
