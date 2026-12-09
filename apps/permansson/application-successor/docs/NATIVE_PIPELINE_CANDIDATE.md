# Native pipeline candidate

The explicit receiver API in `federation.registered_pipeline_v2` now connects
preprovisioned native programs, an enclosing process budget, independent
mathematical checks and literal execution observations. It is a qualification
candidate. The active application still calls the source-owned aggregate
admission gate, whose admitted set is empty. No JSON field, environment variable
or matching executable digest changes that gate.

## Executed stage graph

The registered profiles are `encabulator-v2-i64`, `encabulator-v2-i128`,
`encabulator-v2-i128-to-i64`, `encabulator-v2-metered`,
`encabulator-v2-linear-program`, `encabulator-v2-signed-gram`,
`encabulator-v2-native-closed`, `encabulator-v2-native-conditional` and
`encabulator-v2-exp`. They use fixed receiver code and fixed program roles.
Requests cannot supply commands, Python imports or executable overrides.

| Profile | Native work | Independent check |
| --- | --- | --- |
| Matrix arithmetic | Selected E1/E2 matrix driver | Exact rational multiplication in original dimensions and selected integer domain |
| LP | Pinned Node CLI proposal, Rust policy and direct Rust proof replay | Separate Python calculus, then original-coordinate shift/slack/sign/objective/certificate check |
| Signed Gram | Pinned Node proposal and Rust proof replay | Separate Python calculus, original labels/mask/norm and lifted negative witness |
| Closed or conditional proof | Rust policy and direct Rust replay of the exact proof/goal/policy files | Separate Python calculus and exact agreement on statement, input hashes, status and used antecedents |
| Scalar exp | Prebuilt adapter calling the selected validated-real `Interval::exp` | Exact rational Taylor/geometric-tail checker; scalar scope remains distinct from CT path semantics |

The five ordered ledger roles remain producer, provider, native verifier,
independent checker and finalize. Arithmetic/exp explicitly record that a native
proof role does not apply; a numeric result never claims native proof or Lean
execution. Failed executions are errors, never infeasibility or accepted
mathematics. All stage streams and final envelope share the output ceiling.

The Rust CLI is invoked directly on read-only receiver-created input files.
The upstream Python SDK uses temporary files, so its subprocess launcher is
not used inside this read-only runtime. The receiver checks the full native
receipt format, exact proof/goal/policy identities, registry/source identities,
work count and premise list before running the separate reference checker.
Encabulator wire encoding retains its code-point ordering, indentation and
final newline; application JCS bytes are not substituted for that dialect.

For conditional requests, the explicit goal antecedents are allowed as
assumptions in the selected native policy. The used subset comes from actual
native replay and must agree with the reference calculus and proof dependencies.
This never establishes or discharges those assumptions. Conditional mode stays
conditional. The complete reference stdout, actual policy bytes and runtime
script/executable identities remain available on `PipelineRun`.

## Provisioned runtime

`PipelineProvision` is constructed by trusted receiver code, or loaded with
`load_provision(path, independently_expected_sha256)`. Its JSON fields are:

```json
{
  "format": "Permansson.App.NativePipelineProvision.v2",
  "delegation": "/receiver/cgroup-delegation",
  "runtime_parent": "/receiver/private-runs",
  "runtime_root": "/receiver/runtime-source",
  "runtime_manifest_sha256": "INDEPENDENTLY_SELECTED_SHA256",
  "installation_root": "/receiver/installed-provider",
  "installation_manifest_sha256": "INDEPENDENTLY_SELECTED_SHA256",
  "worker_uid": 65536,
  "worker_gid": 65536,
  "assets": {
    "planner": "provider/companions/proof-runtime/cli.mjs",
    "reference_closed": "provider/verification/check_proof_v1.py",
    "reference_conditional": "provider/verification/check_conditional_proof.py"
  }
}
```

The examples above are paths and schema illustrations, not supplied pins or a
working provider installation. The existing provider manifest continues to bind
the E1/E2 commits, trees, rule registries, locks, components and every installed
asset. The runtime manifest has format `Permansson.App.RuntimeClosure.v2` and
exact fields `format`, `toolchain`, `programs` and `files`. Each file records
`sha256`, `bytes` and a literal `executable` Boolean. Program roles map to
relative ELF paths. The required roles are `matrix_driver`, `rust_verifier`,
`node` and `python`. Every provider file must occur byte-for-byte beneath
`provider/` in the runtime inventory.

The runtime includes every selected dynamic loader, library, standard-library
module and script. The receiver does not execute `ldd` to discover a closure.
It inspects ELF program tables and requires any interpreter to be present in
the pinned inventory. Missing runtime dependencies fail at execution; host
libraries or environment paths are never used as a fallback.

The receiver snapshots exact inspected bytes into a fresh private root before
launch. Directories, regular-file identity and the inventory are checked; links,
special files, extra assets and `proc`, `sys`, `dev` or receiver-input collisions
are rejected. The untrusted worker sees a read-only mount of the snapshot.
Executable ELF bytes use a sealed descriptor; inputs are receiver-created,
read-only files or a sealed non-executable input descriptor. Input additions
occur only at quiescent stage boundaries. A narrowly extended dynamic-runtime
seccomp filter permits pipes and event polling while continuing to deny network
sockets, new executable memfds, namespaces, ptrace and huge pages.

Exp additionally requires an `exp_driver` program inside the pinned provider
file inventory, the literal adapter bytes returned by
`exp_driver_source_v2.source_bytes()` at `receiver/exp_driver.rs`, and the four
selected upstream source blobs at `provider/source/<upstream path>`. Their
canonical Git blob identities are checked against the selected E2 revision.
Compile and pin the adapter before execution; no request-time build is allowed.
Source presence alone is not a recorded successful build or native run.
The upstream API was checked at E2 commit
`488b503371d1d573824d6c4b9493afd468dec7fa`: `Interval::exp(self, terms: u16)`,
`Interval::new`, `endpoints` and the `Rational128` reexport agree with the
adapter. This host has neither `cargo`/`rustc` nor the complete selected E2
checkout. The adapter's current build status is **SOURCE_ONLY_NOT_BUILT**.

## Enclosing resource and lifetime boundary

`whole_run_candidate_v2.run_contained` creates an authentic cgroup v2 parent
with CPU, memory and PID limits. It creates separate receiver and guard leaves,
attaches stopped trusted children, and delegates the same parent to every
nested worker stage. The receiver's parsing, snapshotting, mathematical checks
and final serialization, its native workers, their descendants and both
watchdogs are included in the enclosing domain. The enclosing guard remains
effective if the host controller stops making progress. Closing the host-only
lifetime pipe kills the enclosing domain, including the guard itself.

The fixed host-side reader is outside that domain. Its cumulative CPU and
conservative peak RSS are explicitly added to the observed budget; adding the
two memory peaks is conservative. This reader's charge is an observation, not
an independently qualified kernel memory limit. The enclosing cgroup's memory
and PID limits are kernel controls. CPU uses a cumulative counter plus rate
limiting and polling, so scheduling overshoot remains explicit. Qualification
must measure this complete host/runtime combination; a static-worker test does
not qualify it.

Guard EOF is a failure even if it races the receiver's final output. The host
reaps only its known children, retains terminal statuses to avoid signalling a
reused PID, checks final cumulative counters after cleanup, and requires both
`populated = 0` and `pids.current = 0`. The outer completion record means the
counter domain was quiescent. It is distinct from the separately sealed stage
ledger and from any approval or backend admission.

`observe_registered_pipeline(..., publication=NEW_DIRECTORY)` optionally
publishes the retained child envelope using atomic no-replace directory
publication. The child first checks combined stage-stream and envelope bytes.
Only a successful child, a live guard through completion, complete cleanup,
final budget checks and quiescence reach publication. The output is an observed
candidate envelope, not release authorization.

## Validation and remaining execution

The application tests exercise exact runtime snapshots, interpreter inclusion,
changed/extra/link rejection, program-role binding, native wire dialects,
complete stage sequencing, original-input checks, conditional receipt mutations,
scalar exp boundaries, host/worker aggregate charges and final-iteration guard
loss. A separate unit test executes the dynamic seccomp filter on real pipes
and confirms network/new-image rejection. Stage doubles are explicitly
synthetic and are never treated as successful native execution or kernel
qualification.

This development host lacks the required privileged delegated cgroup v2
environment. Whole-pipeline native execution, dynamic runtime qualification,
the complete lifetime/resource control matrix and provider build provenance
therefore still require execution on the intended qualification host. The
static fixture harness remains available for its narrower twelve-control
scope; the enclosing receiver/dynamic runtime must additionally be exercised.
Every candidate report keeps aggregate admission, production qualification,
independent acceptance and release authority false.
