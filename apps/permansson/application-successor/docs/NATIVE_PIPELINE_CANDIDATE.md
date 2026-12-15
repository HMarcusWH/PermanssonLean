# Native pipeline candidate

The explicit receiver API in `federation.registered_pipeline_v2` now connects
preprovisioned native programs, an enclosing process budget, independent
mathematical checks and literal execution observations. It is a qualification
candidate. The active application still calls the source-owned aggregate
admission gate, whose admitted set is empty. No JSON field, environment variable
or matching executable digest changes that gate.

This external-provider route is distinct from the
[20-profile single-worker V2 application](UNIFIED_INTEGRATION_V2.md) and the
[native C10/C11 wrappers](../README.md#native-c10--c11-numeric-execution).
The [current operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
connects its source, installed and host-evidence lanes. The separately
[reviewed XCOMP candidate-backend route](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/XCOMP_BACKEND_REVIEW_V2.md)
can satisfy a candidate qualification condition with exact real observations
and independent review. It does not populate the production admission registry.

The native 0.3.0 software release covers the single-worker interface. It does
not populate this external-provider admission registry or promote any
aggregate-process claim. The [release procedure](RELEASE_ACCEPTANCE.md) and
this provider qualification contract remain distinct.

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
adapter. The authoring-host note retained in the
[merged #162 documentation snapshot](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/apps/permansson/application-successor/docs/NATIVE_PIPELINE_CANDIDATE.md)
(13 December 2026) records no `cargo`/`rustc` or complete selected E2 checkout,
and status **SOURCE_ONLY_NOT_BUILT**. That is a historical host observation.
For a new replay, record the actual selected source, compiler, adapter bytes,
build log and installed executable identity before claiming a successful build.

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

The same retained authoring-host note records unavailable privileged cgroup v2
delegation and no execution of the real dynamic controls on that host. A new
host must be assessed from its own preflight and execution records; neither
that earlier limitation nor a local unit-test pass determines its result.

| Required observation | Reproduction route |
| --- | --- |
| Static fixture containment | [Static supervisor harness](STATIC_SUPERVISOR_CANDIDATE.md#executable-qualification-harness): twelve enumerated controls and the separate stopped-supervisor check |
| Enclosing dynamic containment | Eighteen real controls below: five I05 discriminators plus thirteen supplemental controls |
| Native mathematical execution | Exact provision, producer/native/reference outputs, used antecedents and source/runtime identities for the selected registered pipeline |
| Candidate backend review | [XCOMP backend-review procedure](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/XCOMP_BACKEND_REVIEW_V2.md), retaining the host/context and raw-report bindings |

The [static harness source](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/verification/research/static_supervisor_kernel_qualification_v2.py)
and [dynamic harness source](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/verification/research/runtime_pipeline_kernel_qualification_v2.py)
at the audited merge state the actual selected controls. Follow the current
handoff for a later selected source and retain its exact report identities.
Every candidate report keeps aggregate admission, production qualification,
independent acceptance and release authority false.

## Explicit enclosing dynamic-runtime qualification harness

`verification/research/runtime_pipeline_kernel_qualification_v2.py` executes
the receiver's fixed C probe through `RuntimeSupervisorCandidate`, inside
`whole_run_candidate_v2.run_contained`. This is the same runtime snapshot,
worker launch, enclosing budget, lifetime guard, final decoding and publication
implementation used by registered provider pipelines. The probe exercises the
containment boundary; it does not replace an actual installed provider replay
or establish the correctness of a provider's mathematics.

The five mandatory discriminators have stable standalone control identifiers:

| Control | Actual execution and required evidence |
| --- | --- |
| `I05.D01` | Two separate 200 ms CPU baselines must each fit the enclosing 400 ms budget; two concurrent fixed workers must then exhaust that same enclosing ceiling. The report retains the individual observations and the actual cumulative counter failure. |
| `I05.D02` | The harness observes a worker and two descendants after both descendants have completed `setsid`, then cancels the enclosing run. All live tasks must terminate promptly and final PID charges must reach zero. |
| `I05.D03` | The fixed worker attempts 64 forks under the eight-task nested ceiling. A real `pids.events` exhaustion event and enclosing cleanup are required. |
| `I05.D04` | A successful first worker domain is closed and a fresh second domain is created under the same enclosing cgroup. The fresh inner budget must not reset the outer cumulative CPU ceiling. Both identities and continuing outer counters are retained. |
| `I05.D05` | The worker writes 400 bytes each to stdout, stderr and the artifact pipe. Their combined 1,200 bytes must exhaust the single 1,024-byte output ceiling. |

Thirteen supplemental controls are also mandatory for a complete local harness
observation: `I05.RUNTIME.MEMORY`, `RETRY`, `ORPHAN`, `MIGRATION`,
`COUNTER_RESET`, `NO_NETWORK`, `SUPERVISOR_DEATH`, `SUPERVISOR_STOP`,
`GUARD_DEATH`, `TRUSTED_CPU`, `PUBLICATION`, `FAILED_PUBLICATION` and
`DECODE_PUBLICATION` (each name has the `I05.RUNTIME.` prefix).

The supplemental controls cover concurrent memory, failed-attempt charging,
detached descendants after leader exit, migration and counter protection,
network/source isolation, non-executable inputs, host death and suspension,
guard loss, trusted receiver CPU, complete five-stage publication, no-replace
publication, and rejection before publication on provider or decoder failure.
A deliberate provider failure must follow a successful producer stage, reach
the fixture's exact exit code 1 in the provider role, and retain the receiver's
`QUALIFICATION_PROVIDER_FAILURE` frame. An unrelated loader error cannot satisfy
that discriminator.

Lifetime controls retain actual cgroup identities and post-`setsid` process
identities. Guard termination uses a pidfd with a fresh cgroup membership check.
Cancellation, host death and guard loss must produce an empty live-task domain
within two seconds and strictly before the separate eight-second wall cutoff.
The observation timestamp is checked after reading the kernel state, so a slow
read cannot convert the later wall cutoff into a passing lifetime control.
Zombie PID charges are checked separately after reaping. The stopped-host
control deliberately waits for the wall cutoff. All interrupted runs must
leave the publication target absent.

### Prepare and invoke on the intended qualification host

Use a privileged, single-threaded Linux x86_64 receiver with the required
namespace/chroot capabilities, pidfd support and a genuine cgroup v2 delegation
with CPU, memory and PID controllers. The delegation, runtime parent and fixed
UID-lock registry must already meet the source-owned sealed-directory checks.
Use an otherwise unused dedicated UID/GID of at least 65536. The harness does
not relax any of these requirements or create a substitute filesystem when
real cgroup access is unavailable.

Prebuild a **dynamic** ELF from
`verification/research/fixtures/static_supervisor_probe_v2.c`. For example, the
intended toolchain may compile this trusted source with
`cc -std=c11 -O2 -Wall -Wextra -Werror -fPIE -pie -Wl,-z,noexecstack` and an
explicit output path. Build and provision before running the harness; no
compiler, package download, source fetch or dependency discovery runs inside a
request. Retain and independently review compiler provenance. A matching source
file and executable hash alone do not establish that build provenance.

Create a runtime closure using the manifest schema described above, with exactly
one program role, `probe`. Include its ELF interpreter and complete selected
library closure as regular pinned files. Also include the unchanged receiver
fixture source at `receiver/static_supervisor_probe_v2.c`. The fixture closure
is limited to 32 assets and 16 MiB. A static executable is explicitly rejected
because it cannot exercise dynamic loader/runtime isolation. Select the exact
manifest SHA-256 independently before invocation.

From the repository root, the invocation is:

```sh
python -B -m verification.research.runtime_pipeline_kernel_qualification_v2 \
  --run \
  --delegation /sys/fs/cgroup/permansson-receiver \
  --runtime-parent /var/lib/permansson/runtime-qualification \
  --runtime-root /var/lib/permansson/provisioned-dynamic-probe \
  --runtime-manifest-sha256 INDEPENDENTLY_SELECTED_MANIFEST_SHA256 \
  --worker-uid 65536 \
  --output /var/lib/permansson/runtime-qualification-observation.json
```

All paths above are operator-selected examples. The output must be new. Without
`--run`, an otherwise eligible host reports `PREFLIGHT_ONLY_NOT_EXECUTED`.
Missing kernel access, privilege or a valid runtime provision produces
`BLOCKED_KERNEL_QUALIFICATION`, exit code 2 and eighteen `NOT_EXECUTED` rows.
Control failures also return a nonzero exit. Small private evidence directories
are retained under the runtime parent; cleanup is restricted to the exact
observed per-run cgroup and private snapshot. Emergency cleanup after a failed
control cannot turn that control into a pass.

Only execution of all eighteen real controls can produce
`LOCAL_RUNTIME_PIPELINE_CONTROLS_OBSERVED_REVIEW_REQUIRED`. Even that status
leaves every admission, production, independent-acceptance and release flag
false. Qualification of installed Encabulator/exp programs still requires the
separate exact-provision operational runs and independent review on the selected
host/runtime combination. The default unittest module
`verification.research.test_runtime_pipeline_kernel_qualification_v2` tests
fail-closed reporting, malformed provisions, discriminator predicates, routing
and cleanup boundaries. Its synthetic predicate/routing cases do not execute
kernel controls and must never fill the real I05 discriminator evidence fields.
