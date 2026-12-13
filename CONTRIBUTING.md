# Contributing

[Repository home](README.md) · [Documentation index](docs/README.md)

Start from the [setup guide](docs/GETTING_STARTED.md) and select the interface you
are changing. Use the [checkout guide](docs/VERIFYING_A_CHECKOUT.md) for the
current source, [V2 examples](docs/APPLICATION_WALKTHROUGH.md#run-the-example-collection)
for the candidate application, [publication instructions](paper2/next-edition-candidate/README.md)
for rendered documents, and the [research chronology](docs/research/README.md)
for historical boundaries. Explain the affected layers and their dependencies.
Keep theorem hypotheses and historical source identities explicit.

## Before editing

Create a branch from the intended base and inspect the files you will change.
Check the [formalization boundary](docs/FORMALIZATION_MAP.md#completion-boundary)
and [application boundary](docs/APPLICATION_BOUNDARY.md). Version numbers have
different roles: original paper v0.1.8, reporting-contract draft 0.1.0, released
numeric application 0.2.0, reviewed manuscript v2.0.1, the December candidate,
and the frozen Lean package metadata. A candidate distribution records its
selected source in its development overlay. Do not synchronize these identities
by renaming or bumping them together.

Do not edit frozen paper PDF/TeX, release hashes, historical reports, or evidence
bytes to make a test pass. A scientific extension needs its own definition,
hypotheses, proof/counterexamples, tests, and release boundary; see the
[research roadmap](docs/FUTURE_THEORY_ROADMAP.md).

## Documentation changes

Start at the root README and follow the links affected by your change. Put setup
in the getting-started guide, command semantics in the application standard/CLI
reference, and proof scope in the formalization map. Avoid copying historical
PASS counts into undated claims about a new run.

Use relative repository links and state the working directory for commands.
Standalone application documentation must keep relative links inside its package;
label cross-package HTTPS links as current guidance or source-pinned evidence.
Rendered guide links must remain valid internal destinations or supported
HTTP(S)/mailto URIs under the existing PDF audit.
Distinguish a normal clone from an extracted release package. Test code examples
where the required environment is available, and report what was not executed.
Preserve existing anchors when practical. Check Linux/macOS and PowerShell
instructions without assuming environment activation is always permitted.

A prose-only change normally stays in documentation. A documentation and replay
PR may also refresh its affected generated catalogues, candidate TeX/PDF artifacts
and declared manifests. List those artifacts explicitly, preserve frozen bodies,
and finish every tracked edit before selecting the replay commit. Keep its final
receipts outside Git and attach them through CI artifacts and the PR evidence
record. A later tracked edit selects a new source and requires matching replay.
See the [canonical handoff](docs/operations/UNIFIED_INTEGRATION_HANDOFF.md).

## Application-contract changes

Run from the repository root after installing the application requirements:

```bash
python -m unittest discover -s application/tests -v
python application/examples/build_examples.py
python verification/application_gate.py
```

Add positive and negative regression cases for the changed rule. Check JSON/text
output, digest bootstrap, argument errors, exit codes, read-only behavior, raw
artifact bytes, and both supported CI platforms when relevant. Never use digest
proposal success as contract-validation success, or contract validation as
scientific certification.

Keep application studies outside `application/examples/` unless they are deliberate
synthetic fixtures. The fixture generator has an explicit `--write` mode; routine
testing does not require it. Review any intentional fixture change together with
its generator, hashes, and expected error codes. Do not upload private data or
credentials as evidence.

The current schema vocabulary and digest profile are versioned. Wire-rule changes
need an explicit application-version decision; do not quietly reinterpret an
existing identifier. Documentation clarifications alone do not change wire rules.

## Verification and Lean changes

Use the [verification guide](verification/README.md) for the commands and environment
for each layer. Runs 17–30 and the repository gate cover the historical numerical
suite. Current candidate changes use their selected tests and the
[source/installed qualification sequence](docs/operations/UNIFIED_INTEGRATION_HANDOFF.md).
After a Lean change, build on the pinned toolchain and inspect the Lean workflow's
axiom/placeholder checks. New formal claims need an accurate paper-to-Lean mapping;
no placeholder or assumed theorem may stand in for the requested proof.

Do not present compact repository fixtures as a fresh reconstruction of unavailable
historical workpacks. Use the corresponding release package to reproduce a
package-level audit. A rerun in a different dependency environment must say so.

## Pull-request checklist

- State the base commit, changed layer, reason, and preserved boundaries.
- List exact checks and their actual results; distinguish local execution from CI,
  current-head results from earlier runs, and unrun checks from passed checks.
- Review the diff for unrelated files, evidence changes, and documentation drift.
  Read all new review comments, add regression coverage for fixes, and verify the
  updated head before describing the PR as green.

A green job or a clean automated review is evidence from that check, not a guarantee
that no issue can remain. Report a minimal reproduction with the command, commit,
working directory, versions, exit code, and redacted output when a problem is found.
