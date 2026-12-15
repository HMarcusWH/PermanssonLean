# Reviewer guide

This page is for someone reviewing the successor application or one of its
Lean bridges without having written it. It says where to look, what each
piece is supposed to establish, and how to re-run the evidence yourself.

Start with the [guide index](README.md) to choose between the released numeric
interface, the [native 0.3.0 interface](UNIFIED_INTEGRATION_V2.md), and
[external native-provider qualification](NATIVE_PIPELINE_CANDIDATE.md).
They share some source, but their inputs and execution evidence have distinct scopes.

## Connect a manuscript claim to its evidence

Start with [`PAPER2_MAPPING.md`](PAPER2_MAPPING.md) for the reviewed v2.0.1 paper
and the authoritative compatibility table. For a particular claim, record:

1. The exact paper label and hypotheses.
2. The actual source declaration or algorithm and any narrower instance scope.
3. The registered profile, parsed input and independent receipt equations.
4. The reflected literal data, transferred Lean theorem and source-binding check.
5. The actual compiler/axiom/mutation evidence and its checked source identity.
6. The current residual, historical acceptance and empirical-identification states.

This connects the exposition to a reviewable implementation without treating a
topic link as statement equivalence. The steps below remain the reproduction
route; reading or uploading the paper does not record a new run.

## 1. Reproduce before reading

For the native software release, begin with [RELEASE_ACCEPTANCE.md](RELEASE_ACCEPTANCE.md):
repeated distributions, both Python versions, both installed routes, exact
method coverage and the 47 literal examples. This is the ordinary engineering
release route. Detached compiler observations and the full portfolio review
remain separately scoped; they should be run when reviewing those claims.


For the numeric-family route, use a checkout with the pinned toolchain and
prepared dependencies; see the
[current research build instructions](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/RESEARCH_BUILD.md).
Run the following at its repository root:

```bash
lake build
lake build PermanssonResearch                                    # every bridge module
python -B -m unittest discover -s apps/permansson/application-successor/tests
python apps/permansson/application-successor/scripts/end_to_end.py --lean
python apps/permansson/application-successor/scripts/inventory.py --check
cd verification/research && python -B -m unittest test_application_private_stage_live_lean
```

`scripts/end_to_end.py` runs the released-interface numeric/native fixtures as a user would. It runs
each command and requires the independent check and an unpromoted report.
Within a family's reflection bounds it emits and byte-rechecks a Lean
candidate and checks that a tampered copy is rejected.
Out-of-reflection examples and native wrapper runs remain numeric-only.
Each profile must report its exact expected checker and CLI
status, so a forged or unexpected status fails the run. With `--lean` it
compiles each candidate and audits axioms with the Research harness's
parser. Use `--app <venv>/bin/permansson-app` to run it against an installed
wheel; the app's import location is checked and reported.
`scripts/inventory.py --check` verifies that the manifest matches the
tracked tree. The
live tests (`verification/research/test_application_*_live_lean.py`) add
single-line semantic mutations that must fail at the targeted proof
obligation under the [family-specific diagnostic requirements](NATIVE_PROOF_REPLAY.md#what-a-passing-compile-shows).

For the V2 collection, use the
[source or installed setup](UNIFIED_INTEGRATION_V2.md#set-up-the-selected-source-or-installed-candidate)
and the [47-case runner](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples).
Check the selected case count, `complete_catalogue`, original request hashes,
receipt hashes and, where present, generated-source hashes in `summary.json`.
That command executes two bounded receipt operations per case. It does not
compile receiving source or qualify a wheel. A failed operation may retain
diagnostic files without publishing a successful summary.

The [operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
preserves the broader source, receiving, installed-artifact and historical
qualification sequence. It is not the ordinary native software release gate. Perform all writing inventory and documentation
updates before its final source commit/freeze. Retain the actual selected
commit, tree, environment, commands, logs and output digests; an earlier green
run is evidence only for its own subject.

## 2. Anatomy of one profile

Take `finite-private-stage` as the numeric-family example. Its five parts
illustrate the source-bound bridge pattern; V2 profiles select their own
registered modes and receiving interfaces.

| Part | File | What to check |
| --- | --- | --- |
| Producer | `src/permansson_app/engines/private_stage.py` | strict parsing (exact field set, canonical rationals, bounds); the computation matches the docstring |
| Independent checker | `src/permansson_app/receipts/private_stage.py` | does **not** import the producer; recomputes every field (often in a different loop order); certificates checked directly; extra or changed fields rejected |
| Lean bridge | `PermanssonResearch/ApplicationBridge/PrivateStageReceipt.lean` | a decidable check over literal rationals, its soundness, and a theorem that transfers an existing Research result. Check the transferred statement matches the Research original, and that no hypothesis is assumed that the check does not decide |
| Emitter | `src/permansson_app/proof/private_stage_emit.py` | runs the checker first; every number in the Lean file comes from the request or receipt; theorem statements name the Research objects |
| Live replay | `verification/research/test_application_private_stage_live_lean.py` | positive instances compile with audited axioms; each mutation is semantically meaningful and fails at the stated theorem |

The profile's `docs/NUMERIC_*.md` and `docs/*_LEAN_BRIDGE.md` describe the
intended mathematics and its limits. Read them against the code, not
instead of it.

## 3. Questions worth asking of every bridge

- **What does the instance theorem quantify over?** For example: all real
  mixed controllers, all behavioral policies, all admissible randomized
  policies, or only the listed menu.
- **Where does each premise come from?** It should be decided by
  `decide +kernel` on the literal data, proved on the reflected α/P/U tables
  (`HeldFixed`, patch-row theorems), or a theorem of Research. Nothing should
  be assumed.
- **Is a claimed optimum or impossibility certified?** Look for a
  certificate (dual, Farkas ray, saddle mixtures, monitor table) rather than
  trust in a solver.
- **What is explicitly not claimed?** Each module docstring and bridge
  document lists it. Check that the application output does not overstate
  it: candidate metadata retains `lean_status=NOT_EXECUTED`; scientific
  reports retain `kernel_checked_proof=NOT_EXECUTED`,
  `scientific_claims_verified=false` and
  `empirical_identification=NOT_IDENTIFIED`. Check raw receipts and
  independent checks against their [profile-specific schemas and fields](EVIDENCE_AND_RECEIPTS.md),
  rather than requiring every record to repeat the report fields.

## 4. Boundaries a change must respect

- Do not modify `PermanssonLean/`, `application/`, accepted release
  artifacts, `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`, or the
  native C10/C11 providers. `PermanssonResearch.lean` only gains imports.
- No `sorry`, `admit`, `native_decide` or custom axioms. The axiom audit
  accepts only `propext`, `Classical.choice` and `Quot.sound`.
- Do not weaken a test to make it pass. Changes to emitter output must keep
  earlier candidates byte-identical unless the change is intended and
  documented. The source recheck compares bytes.
- Every new or changed file is recorded in `IMPLEMENTATION_MANIFEST.json`.
  Planned paths that were implemented under another name are marked
  `RECONCILED_SUPERSEDED_BY_IMPLEMENTED_EQUIVALENT`, not duplicated.

## 5. Where the status lives

- [`ACCEPTANCE_STATUS.md`](ACCEPTANCE_STATUS.md) — November 1 numeric-release
  and bridge evidence, including its original live-test counts.
- [`UNIFIED_INTEGRATION_V2.md`](UNIFIED_INTEGRATION_V2.md) and the
  [current integration map](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/UNIFIED_INTEGRATION.md)
  — current candidate scope, replay routes and separate remaining gates.
- [`ROADMAP.md`](ROADMAP.md) — preserved plans and the later bounded implementations.
- `IMPLEMENTATION_MANIFEST.json` — every inventory path with its state and
  digest.
- [Pull request #115](https://github.com/HMarcusWH/PermanssonLean/pull/115)
  — original development summaries and exact-head CI results. Later PR and
  merge evidence must retain their own source identities.
