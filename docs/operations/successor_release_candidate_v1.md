# Successor release candidate — A-09 / XCOMP-08, first qualification slice

This staged scope descends from merged PR #154, preserves all existing application
and formal source bytes, and does not change the active registry, package version,
release workflow, native provider policy or published assets. The frozen policy
identifies the five selector capabilities (six capability/mode tuples), eight
installed example cases, five receiving proof cases, two Linux x86_64 CPython
targets and the exact source anchors.

The existing builder already creates a wheel from an intermediate sdist. This
slice additionally extracts the exact normalized sdist bytes emitted by that
builder and rebuilds its wheel twice. Both archive builds must be reproducible;
the file payload of the archive-derived wheel must match the builder's wheel.
Each wheel route is installed in a fresh environment for each interpreter. The
existing independent selected-receipt checker is replayed, and the request,
receipt and generated Lean bytes must agree across all four combinations. The
existing receiving compiler replay is then invoked for all five proof-bearing
cases against the selected commit and tree, checking literal subject hashes.
Evidence-only and finite-model computation cases do not acquire proof authority.
Raw request, receipt, checked receipt and emitted source files are retained.

Run on the actual clean selected source, with the hash-locked build tooling,
pinned Lean toolchain/dependencies and both real supported interpreters present:

```sh
python verification/research/successor_release_candidate.py \
  --head "$(git rev-parse HEAD)" --tree "$(git rev-parse HEAD^{tree})" \
  --python /absolute/path/to/python3.12 --python /absolute/path/to/python3.13 \
  --output /absolute/new/output-directory
```

The existing research discovery executes the pure policy/byte/archival negative
controls. The full command is intentionally separate: it needs the installed
tooling and both interpreters. It refuses to write the qualification report
until all selected checks have executed. Its output is locally observed,
not independently authenticated or a production activation. The selected
candidate run does not substitute for the legacy release regression, full
dependency installation, whole-process resource qualification, source-bound
hosted artifacts, independent scope approval, or a separately authorized
versioned release. A PR merge is not permission to publish a package.

The source anchor is PR154's actual merge; the runner verifies its ordered
parents and tree in the canonical Git database and the unchanged protected
paths and exact input blobs. New application source or a changed profile must
be qualified under a new reviewed policy revision; no automatic widening.
