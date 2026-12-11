# Receiver-selected proof evidence v2

This additive interface leaves the v1 proof consumer, origin policy and wire
formats unchanged. It separates a transcript that matches receiver expectations,
a locally observed compiler execution, and an authenticated detached statement.
None of these states authenticates a GitHub Actions run or authorizes release.

## Selected subjects

`permansson_app.federation.provider_registry_v2.registry()` lists eight fixed
source generators: R6 finite survival, deterministic one-tick history, five CT
interval quantities, and the real Dirac first-moment profile. The latter selects
either existing duality or attainment theorem. Each subject is an object with
exactly `format`, `profile`, `request` and `receipt`; its format is
`Permansson.App.ReceivingSubject.v2`. Generalized receipts are independently
recomputed by the existing emitter. Dirac subjects require a null receipt.
Arbitrary Lean source, catalogue theorem evidence and unregistered profiles are
not executable subjects.

`proof.subject_binding_v2.subject(descriptor)` reconstructs the literal source,
the complete declaration inventory and a reflection probe. The probe reads
fully elaborated kernel types, universe parameters and transitive axiom sets.
The negative control retains the generated proof and attempts to use its first
audited theorem to prove `False`. It must fail at that exact line with a type
mismatch. This checks the receiver-owned false conclusion; it is not advertised
as a perturbation of a numerical threshold. Compiler absence, syntax errors,
resource failures, unrelated diagnostics and missing imports do not pass it.

## Explicit local replay

The callable interface is:

```python
from permansson_app.proof.receiving_execution_v2 import run_local

report = run_local(
    descriptor, clean_repo, actual_lean_binary, new_output_directory,
    head=exact_commit, tree=exact_tree,
    compiler_sha256=expected_executable_sha256,
)
```

The output directory must be new and outside the source checkout. The runner
requires a clean exact checkout, Git-pinned clean dependency sources, existing
compiled dependencies and the selected Lean 4.34.0 binary. It sets an explicit
search path, hashes direct imported objects, executes positive, negative and
kernel-type probes, then checks source, dependency and compiler identities again.
Publication uses Linux atomic no-replace directory rename. Failed or incomplete
execution publishes no successful receipt.

The executable SHA-256 and version-output SHA-256 are separate fields. A fresh
local attempt identifier is generated for each execution. The output contains
the twelve literal artifacts, an expectation file and a report. A successfully
observed local run has status `LOCAL_COMPILER_OBSERVED_REVIEW_REQUIRED`.

The local resource profile is per-process CPU/address-space/output limits plus
wall time and process-group cleanup, including cleanup after normal leader exit.
It does not enforce an aggregate process-tree budget. The import inventory is
explicitly `DIRECT_IMPORTS_ONLY`; it does not establish transitive compiled-object
and source correspondence. Both qualifications remain false in the report.

## Read-only detached intake

`proof.receiving_execution_v2.assess(artifacts, subject, expected)` is a pure
byte/metadata assessment. Its result is `TRANSCRIPT_CONSISTENT_ONLY`; it executes
no supplied code and authenticates no origin.

`federation.trust_policy_v2.verify_execution(receiver, bundle_root, manifest,
envelope)` adds the existing Ed25519 origin verifier. The receiver directory
contains the existing `policy.json` and one-use `request.json`, plus receiver-owned
`proof_subject.v2.json` and `proof_expectation.v2.json`. The latter selects exact
source, executable, attempt and complete elaborated declaration records before
intake. These files are rechecked before challenge consumption. The existing
expiry, key scope, manifest revocation and nonce database rules are reused; there
is no second trust store.

The purpose is `proof_execution_v2`; the signed capability is the exact registered
profile. Successful intake produces
`SIGNED_RECEIVING_EVIDENCE_MATCHED_REVIEW_REQUIRED`. A signer may assert hosted
run identifiers, but this consumer never converts them into GitHub authentication.
Provider signatures cannot supply expected types, discharge omitted premises,
authorize execution or award independent mathematical certification.

## Validation scope

The packaged `proof_execution_receipt.v2.schema.json` describes report states,
subject descriptors, execution metadata and expectations. Structural validity
does not replace semantic comparison or signature verification. Tests explicitly
exercise I03.D01–I03.D06, compiler identity separation, exact attempts, equal
numeric answers for different goals, premise/type/universe changes, nonce reuse,
revocation, expiry, receiver-policy races and publication collisions. Synthetic
transcript fixtures are marked as such and do not claim a Lean execution.
