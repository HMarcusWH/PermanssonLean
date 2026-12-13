# Run the frozen compatibility portfolio

`verification.research.xcomp.qualify_v2` now connects operator provisioning,
receiver-owned expected policies, exact source selection, fresh execution,
mandatory controls, evidence binding and S0–S6 reporting. The thirteen tuple
identities and all original controls remain the selected contract.

[Compatibility index](README.md) · [Policy and stage definitions](COMPATIBILITY_POLICY_V2.md) ·
[Source freeze and local replay](../../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)

## Source and input contract

Provision each required provider as a separate clean checkout at the exact
commit and tree in `acceptance_matrix.v2.json`. Pass it explicitly with
`--provider-root ROLE=/absolute/checkout`. The runner checks actual `HEAD`, its
tree, every tracked source blob, hidden index flags and working-tree state.
Having an old commit object somewhere in a newer checkout is insufficient.
The source and runtime must be provisioned before execution; the runner never
clones a repository, downloads a compiler or installs a dependency.

For `arithmetic-i64`, supply all three roots. E1 produces the numeric
result. The historical signed-Gram replay uses ZE as its source and E2
as its host, so changing E2 invalidates this tuple too.

Source pins authenticate content. They do not grant redistribution rights or
authenticate a GitHub account. The selected catalogue retains reference-only
FFBBP correspondence and does not vendor or execute private FFBBP assets.

All evidence output must be new and outside every source checkout. Every
request, descriptor and provision file in an operational plan has an explicit
SHA-256. Compiler and Node executables are hashed separately. Inputs are
rechecked before and after each job. The frozen selection binds the exact
resolved jobs and input inventory, as well as receiver policies and source.

## Minimal controls run

This command runs the original wire controls without claiming candidate
qualification:

```bash
python -B -m verification.research.xcomp.qualify_v2 \
  --mode python-controls --tuple wire-v2 \
  --output /absolute/new/wire-controls
```

Omitting `--tuple` selects all thirteen tuples. Selecting a tuple automatically
includes the required upstream slices. Tests that require Lean are reported as
not executed in controls-only mode. Their absence cannot qualify a candidate.

## Operational plans

The plan is JSON with exactly `format` and `jobs`. Jobs are keyed by
`tuple-id:evidence-role`. There is no command, environment, callback, importable
plugin or serialized-observation field. Paths may be absolute or relative to
the plan file. The following illustrates a generic count-law correspondence
scope; replace the executable path and digest with the provisioned values:

```json
{
  "format": "Permansson.XComp.OperationalPlan.v2",
  "jobs": {
    "count-law-v2:receiving": {
      "adapter": "receiving_scope",
      "compiler": {
        "path": "/absolute/lean-4.34.0-linux/bin/lean",
        "sha256": "EXACT_COMPILER_EXECUTABLE_SHA256"
      }
    }
  }
}
```

The placeholder above is intentionally not an executable fixture. The real
digest must be 64 lowercase hexadecimal characters and must match the bytes.
The full pinned Lean distribution, dependency commits and built objects are
checked by the existing receiving runtime verifier.
When selected mandatory controls invoke Lean, the CLI takes their compiler
and closed import path from this same explicit receiving runtime. An ambient
`lake` or `PERMANSSON_PAPER_LEAN` cannot replace it.

| Adapter | Fields after `adapter` | Allowed role and execution |
|---|---|---|
| `receiving_scope` | `compiler: {path, sha256}` | Receiving role for the fixed complete correspondence modules of count law, history, identification, LP, exponential enclosure or common-clock interval scope. Fresh source compilation, all theorem types/universes/axioms and the full compiler-loaded object closure are observed. |
| `receiving_subject` | `compiler`, `descriptor: {path, sha256}` | Receiving role for a fixed registered receiver-generated subject. Runs the positive proof, an attempted proof of False and the declaration audit, then replays the actual instance with a complete loaded-object inventory and verifies that the required correspondence modules are present. |
| `source_replay` | `toolchain: path`, `node: null` or `{path, sha256}` | OPICA native/historical consumer roles, or selected signed-Gram historical reverse consumers. Reuses the fixed source/toolchain recipes and exact historical proof/type/closure checks. |
| `native_pipeline` | `provision: {path, sha256}`, `request: {path, sha256}` | Registered native role for the selected arithmetic, LP, conditional or scalar-exp tuple. Invokes the receiver-selected pipeline, whose platform and actual adapter requirements must be satisfied. |
| `independent_native` | `native_role: "same-tuple:native"` | Independent role consuming only the fresh candidate retained by the same invocation's native job. Conditional proof roles bind the actual separate reference-program report from that run, retaining the foreign script's source and all used antecedents. No old result file can substitute for the producer. |
| `receiver_candidate` | `request: {path, sha256}` | CT interval independent role only, using the existing bounded single-worker numeric candidate. It cannot replace foreign native execution. |

`receiving_scope` explicitly records generic mathematical correspondence. It
does not identify an empirical model or assert a theorem about a supplied
numeric instance. Use the registered instance route when that is the intended
receiving subject. The expected policy separately binds native result bytes,
semantic subject, complete expected type and allowed axioms.

For each OPICA role, replay the pinned producer and verifier, then use the
receiver's universe probe on the verifier objects. The historical export omits
universe names. The probe checks the type, proof, axioms and imported object
hashes before attaching the observed names. Keep the entire `replay/` directory
and, for OPICA, `audit/` alongside the digest inventory. The import list can
exceed the wire size limit. Verify detached file digests before using these
records for review. Prepare fresh policies after a verifier change.

The pipeline provision schema belongs to
`permansson_app.federation.registered_pipeline_v2.load_provision`. A provision
selects an immutable runtime closure, exact provider installation, authentic
cgroup delegation and dedicated worker identity. Supplying the provision does
not admit that host or activate a public backend. An unavailable adapter or
missing kernel surface records `EXECUTION_FAILED`; the driver does not replace
it with Python arithmetic or a receipt-shaped dictionary.

## Prepare expected policies, then replay

For a new exact source selection, a nonqualifying discovery pass can record
the full expected kernel/API and native-result policies. This output is labeled
`PREPARATION_ONLY`. It returns no bound accepting evidence and does not run
qualification stages:

```bash
python -B -m verification.research.xcomp.qualify_v2 \
  --mode candidate --tuple count-law-v2 \
  --execution-plan /absolute/count-plan.json --prepare-policies \
  --output /absolute/new/count-policy-discovery
```

The accepting invocation freezes the resulting policies before it runs a new
execution. Each job's actual result must match those frozen expectations:

```bash
python -B -m verification.research.xcomp.qualify_v2 \
  --mode candidate --tuple count-law-v2 \
  --execution-plan /absolute/count-plan.json \
  --policies /absolute/new/count-policy-discovery/preparation/prepared_policies.json \
  --output /absolute/new/count-candidate-replay
```

For historical/native tuples, add every relevant `--provider-root` argument.
An operator may instead supply an independently prepared policy file directly;
its schema is validated by `authority_v2.validate_policy` and each source/mode
must match the tuple's fixed evidence role. No CLI path loads an `Observation`
from disk. The only accepting objects come from a fresh fixed adapter in the
receiver process.

For the eight aggregate routes, follow the [backend review sequence](../../../docs/operations/XCOMP_BACKEND_REVIEW_V2.md):
collect the real static and dynamic observations on the selected host, provision
the receiver-owned store, prepare the exact scope, obtain the separate genuine
review, and start a fresh accepting run with matching inputs. A
`PREPARATION_ONLY` record and a reviewed backend alone do not satisfy a tuple's
native, independent or receiving roles. A changed source, host or provision
invalidates that review's scope.

Preparation does not approve an expected scientific claim. The actual closed
checker or Lean kernel supplies the computation/proof evidence, and later
review and authorization retain separate stages.

## Outputs and exit status

The output contains the pre-run `selection.json`, raw `controls.log`, an
operational `execution/` tree and the final `report.json`. Successful jobs
retain the actual goal, subject, result, evidence, log and bound receipt.
Failures retain their specific exception classification and any adapter output
already written. They are never promoted to an observed receipt. Missing jobs
remain missing evidence roles in the stage report.

For a literal receiving job, retain `instance-evidence.json` alongside
`evidence.json`. Check its exact file digest, including the final newline,
against the `files` entry in the latter. The detached file contains the
instance report, full observed import inventory and fresh compilation records.
The receiving policy still binds the actual import digest. The wire size limit
is unchanged. Log or output write failures exclude the job from policy
preparation, acceptance and subsequent native checks.

An accepting candidate run exits zero only when every selected tuple and its
dependencies pass through S3. The CLI summary and `report.json` record this
as `selected_candidate_S3_qualified`. The separate field
`portfolio_candidate_S3_qualified` requires all thirteen tuples to pass in the
same attempt. A wire-only candidate can therefore exit zero with the first
field true and the second false.
Green unit controls with missing provider, Lean or aggregate-containment
observations return a nonzero exit. Controls-only mode reports its narrower
test execution result separately. Neither mode can grant S4 activation, S5
merged/installed qualification or S6 release authorization.

Use repeatable `--invalidate DEPENDENCY_KEY` arguments to include the exact
forward and historical reverse consumers affected by a source, lock, mapping,
policy or package change. Unknown keys invalidate the whole selected portfolio.

## Execution limits still requiring observation

This driver is implementation, not evidence that all thirteen tuples ran.
Full source/Lean/provider/installed observations must be produced at the final
clean commit. Kernel containment still requires the actual selected host.
The scalar-exp native tuple requires its pinned validated-real driver in the
provisioned runtime, and conditional proof reference checking requires its real
independent reference execution; the local arithmetic checker deliberately
cannot substitute for either.
The driver's tests include an actual bounded CT numeric worker and adversarial
source/plan/policy controls. Mocked execution events in its unit tests are
explicitly synthetic and are not exported as qualification evidence.
