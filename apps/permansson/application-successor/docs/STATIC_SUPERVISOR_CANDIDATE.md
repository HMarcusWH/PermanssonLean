# Static supervisor candidate

The separately versioned [native pipeline candidate](NATIVE_PIPELINE_CANDIDATE.md)
adds an enclosing receiver/guard domain, immutable dynamic runtime snapshots
and registered mathematical provider stages. The static-only API described
here retains its narrower qualification scope and remains available unchanged
to the existing fixture harness.

`federation.static_supervisor_candidate_v2` supplies a privileged local qualification API for Linux x86_64 static ELF fixtures. It is an executable candidate, not an admitted provider backend. `execute_registered_pipeline` still refuses external execution, and the admitted backend registry remains empty. Python, Lean, Node, dynamically linked ELF, user-selected commands, source fetching, and arbitrary filesystem artifacts are outside this slice.

Use the [application guide index](README.md) for the other execution routes.
The [XCOMP candidate-backend review](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/XCOMP_BACKEND_REVIEW_V2.md)
consumes separately observed static and dynamic controls for an exact host,
source and provision. That review does not change the default production gate
or make the single-worker catalogue runner execute these controls.

## Receiver contract

The caller must be a single-threaded receiver with already-provisioned root-owned directories, an empty cgroup-v2 delegation with CPU/memory/pids controllers enabled, the capabilities needed to set up mount/network namespaces and drop identities, and an unused worker UID/GID of at least 65536. The receiver must also preprovision the fixed root-owned UID-lock registry at `/run/permansson-static-qualification-uids`; locks are shared across every runtime directory, and the watchdog retains the lease through parent-death cleanup. The receiver does not enable controllers, elevate its own privileges, install programs, fetch dependencies, or change the host's namespace. Modern Linux executable memfd support must be available; failure to create a sealed execution image refuses the attempt.

The receiver opens each selected root-owned program through a sealed directory descriptor, validates bounded ELF64 x86_64 `ET_EXEC` bytes, rejects interpreter/dynamic segments and executable stacks, checks the expected SHA-256, and copies the validated bytes into a sealed executable memfd. Execution uses that retained immutable descriptor. A concurrent privileged update of the original file cannot substitute the executed image. Input is a separate sealed, root-owned mode-0400 memfd; it cannot be executed or made executable by the worker.

A detached root watchdog acknowledges readiness before a worker is created. The worker arms a parent-death signal and checks parent identity before descriptor setup and the stop handshake. The receiver attaches the stopped child to the authentic cgroup before allowing setup to continue. The child enters private mount/network namespaces, mounts an empty read-only root, closes unrelated descriptors, drops supplementary groups and all saved identities, clears ambient/bounding capabilities, sets no-new-privileges, and installs an architecture-checked syscall allowlist. It re-arms parent-death protection after the identity change. The filter rejects network sockets, namespace changes, ptrace, huge-page allocation, and namespace/ptrace clone flags. Ordinary fork descendants retain the cgroup and filter. The receiver reaps only its specifically known launcher while polling cleanup; it never consumes watchdog or unrelated child statuses. Zombies may make `populated` false before `pids.current` becomes zero. The watchdog confirms absence of live tasks; final receiver/harness completion additionally requires released PID charges after receiver or host reaping.

## Accounting and output scope

CPU, memory and task observations cover the worker cgroup and its descendants. CPU cutoff reads the authentic cumulative counter; `cpu.max` only limits the rate. Both receiver and watchdog poll, so this is a sampled cumulative cutoff with scheduling overshoot, not a zero-overshoot CPU ceiling. The watchdog also enforces a wall deadline and observes real kernel memory/task exhaustion events when the receiver dies or stops making progress.

Trusted receiver and watchdog CPU/memory are outside that cgroup. The receiver bounds image bytes, argument/input sizes, open streams, process census, attempts, output accumulation and byte-oriented receiver work separately. It charges image bytes while reading (including a subsequently rejected image), input bytes, stream bytes and publication metadata to the shared work ledger. This is **worker-descendant accounting plus bounded receiver overhead**, and does not complete the broader whole-run I05 resource requirement.

One ledger persists through retries and the five ordered fixture roles: producer, provider, native verifier, independent checker, and finalize. These names do not establish mathematical independence: the qualification harness checks receiver-selected literal artifact hashes. Failed attempts retain all existing CPU/output/work charges. Standard output, standard error and the explicit artifact pipe share one output budget. The empty root provides no worker-writable artifact directory. Leader exit with a live descendant is an execution failure and triggers whole-cgroup cleanup.

Only five successful literal stages with an empty cgroup can publish. The receiver charges report metadata, obtains the watchdog's empty-cgroup acknowledgement, writes and syncs a private staging directory, and uses atomic no-replace publication. Any cancellation, failed setup, budget exhaustion, guard failure, residual descendant or existing destination prevents successful publication. Every report retains false production, release, independent-acceptance and provider-admission authority.

## Executable qualification harness

The repository harness is
[`static_supervisor_kernel_qualification_v2.py`](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/verification/research/static_supervisor_kernel_qualification_v2.py);
the receiver-built native fixture is
[`static_supervisor_probe_v2.c`](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/verification/research/fixtures/static_supervisor_probe_v2.c).
These links identify the audited #162 source; a new observation must name its
actual selected checkout. Build the fixture ahead of execution on the intended
qualification host with `cc -std=c11 -O2 -Wall -Wextra -Werror -static -no-pie`,
then provision the binary and directories under root-owned sealed ancestry.
The harness requires an explicit expected SHA-256 and `--run` for actual kernel
probes. Without `--run`, it records preflight only. No privileges or controller
delegation are changed by preflight.

The real harness enumerates the twelve existing kernel controls: joint CPU, joint memory, descendants after leader exit, cancellation, supervisor death, migration rejection, counter/limit reset rejection, pids exhaustion, failed-attempt charges, combined stream/artifact exhaustion, network/source isolation, and atomic publication. It also checks a stopped supervisor's watchdog deadline. Cases use real kernel counters and real native processes; an ordinary directory or a supplied mock cannot produce a pass. An unavailable kernel leaves every case `NOT_EXECUTED`. Even all observed static controls would leave broader I05 and dynamic-provider admission blocked.

Unit controls cover ELF boundaries, policy branches, shared retry/output accounting, fail-closed admission, actual unprivileged seccomp/input-execution rejection, and an actual stopped launcher's parent-death signal. They are separate from privileged cgroup qualification.

## Primary technical references

- [Linux cgroup v2 documentation](https://docs.kernel.org/admin-guide/cgroup-v2.html): cumulative CPU accounting, memory/task events, hierarchical process membership and `cgroup.kill`.
- [Linux seccomp filter documentation](https://docs.kernel.org/userspace-api/seccomp_filter.html): architecture checks, filter inheritance and the limits of syscall filtering alone.
- [Linux no-new-privileges documentation](https://docs.kernel.org/userspace-api/no_new_privs.html): inheritance and limits of the exec privilege boundary.
- [Linux executable memfd documentation](https://docs.kernel.org/userspace-api/mfd_noexec.html): explicit executable/non-executable memfd policy.
