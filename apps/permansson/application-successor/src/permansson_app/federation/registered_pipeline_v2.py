"""Executable receiver-selected native pipelines, separate from admission.

The operator supplies exact installed/runtime pins. Requests contain only
mathematical data, never executable names, Python imports or environment flags.
Each result below is created only after the actual provider, native replay and
independent checker stages have returned and the shared supervisor is quiescent.
"""
from __future__ import annotations

from dataclasses import dataclass
import base64
from hashlib import sha1, sha256
import json
from pathlib import Path

from ..identity import canonical_bytes
from ..strict_json import strict_loads
from .aggregate_budget_v2 import AggregateLimits, require
from .authority_v2 import Observation
from . import encabulator_candidate_v2 as arithmetic
from . import exp_enclosure_v2 as exponential
from .provider_artifacts_v2 import (
    InstallationExpectation, verify_installation, _read, MANIFEST, SOURCES, REGISTRY,
)
from .runtime_closure_v2 import RuntimeClosure, inspect_runtime, relative_path
from .runtime_supervisor_candidate_v2 import RuntimeSupervisorCandidate
from .worker_supervisor_v2 import MAX_REQUEST_BYTES
from .typed_exchange_v2 import ENCABULATOR, native_bytes as encode_native

PROVISION = "Permansson.App.NativePipelineProvision.v2"
PROOF_REQUEST = "Permansson.App.NativeProofRequest.v2"
VERIFIER_SOURCE = "76f77a384b1602635cb15a60dee2b01b0c82a7d7afbf4111f7d97f4fe2075394"
POLICY_PINS = {"closed": "e91144fe3d78b527135af6a86240f4c44422dd3be979e752dbdaa7f2f01720be",
               "conditional": "0436e5c566df091964be7e843a40d83230a0cc056c41bb2512d0531028bd0df5"}
PROFILES = frozenset({"encabulator-v2-i64", "encabulator-v2-i128", "encabulator-v2-i128-to-i64",
                      "encabulator-v2-metered", "encabulator-v2-linear-program", "encabulator-v2-signed-gram",
                      "encabulator-v2-native-closed", "encabulator-v2-native-conditional", "encabulator-v2-exp"})


def _native(value):
    # Encabulator uses code-point ordering and a final LF. It is not the
    # application's UTF-16 JCS dialect, even when ASCII examples look similar.
    return encode_native(ENCABULATOR, value)


def _load(raw):
    return strict_loads(raw, max_bytes=MAX_REQUEST_BYTES)


@dataclass(frozen=True)
class PipelineProvision:
    delegation: Path
    runtime_parent: Path
    runtime: RuntimeClosure
    installation_root: Path
    installation_expectation: InstallationExpectation
    worker_uid: int
    worker_gid: int
    assets: dict

    def __post_init__(self):
        require(all(type(path) is type(Path()) and path.is_absolute()
                    for path in (self.delegation, self.runtime_parent, self.installation_root))
                and type(self.runtime) is RuntimeClosure
                and type(self.installation_expectation) is InstallationExpectation
                and type(self.worker_uid) is int and type(self.worker_gid) is int
                and 65536 <= self.worker_uid < 2**31 and 65536 <= self.worker_gid < 2**31,
                "PIPELINE_PROVISION", "typed receiver paths, independent pins and dedicated identities required")
        require(type(self.assets) is dict and set(self.assets) == {"planner", "reference_closed", "reference_conditional"},
                "PIPELINE_PROVISION", "complete fixed native adapter asset map required")
        for value in self.assets.values(): relative_path(value)


def load_provision(path, expected_sha256):
    """Load a pinned *operator* configuration; never deserialize an observation."""
    raw, _ = _read(Path(path), 65536)
    require(sha256(raw).hexdigest() == expected_sha256, "PIPELINE_PROVISION", "operator provision pin differs")
    value = strict_loads(raw)
    require(type(value) is dict and set(value) == {"format", "delegation", "runtime_parent", "runtime_root",
            "runtime_manifest_sha256", "installation_root", "installation_manifest_sha256", "worker_uid", "worker_gid", "assets"}
            and value["format"] == PROVISION, "PIPELINE_PROVISION", "unsupported operator provision")
    return PipelineProvision(Path(value["delegation"]), Path(value["runtime_parent"]),
        RuntimeClosure(Path(value["runtime_root"]), value["runtime_manifest_sha256"]),
        Path(value["installation_root"]), InstallationExpectation(value["installation_manifest_sha256"]),
        value["worker_uid"], value["worker_gid"], value["assets"])


def prepare_provision(provision):
    require(type(provision) is PipelineProvision, "PIPELINE_PROVISION", "receiver-selected provision required")
    installed = verify_installation(provision.installation_root, provision.installation_expectation)
    runtime = inspect_runtime(provision.runtime)
    manifest = strict_loads(_read(provision.installation_root / MANIFEST, 1024**2)[0], max_bytes=1024**2)
    # Every provider asset must be the same bytes in the private closure. An
    # independently valid installation cannot authorize a different runtime.
    for path, row in manifest["files"].items():
        actual = runtime["files"].get("provider/" + path)
        require(actual is not None and actual["sha256"] == row["sha256"] and actual["bytes"] == row["bytes"],
                "PIPELINE_PROVISION", "runtime closure differs from installed provider bytes")
    for role in ("matrix_driver", "rust_verifier", "node", "python"):
        require(runtime["programs"].get(role) == "provider/" + manifest["components"][role],
                "PIPELINE_PROVISION", "runtime executable role differs from provider installation")
    for role in ("planner", "reference_closed", "reference_conditional"):
        require(provision.assets[role] == "provider/" + manifest["components"][role],
                "PIPELINE_PROVISION", "native adapter differs from installed component")
    return installed, runtime, manifest


def parse_request(profile_id, raw):
    require(profile_id in PROFILES and type(raw) is bytes and 0 < len(raw) <= MAX_REQUEST_BYTES,
            "PIPELINE_REQUEST", "registered profile and bounded mathematical request required")
    value = strict_loads(raw, max_bytes=MAX_REQUEST_BYTES)
    require(type(value) is dict, "PIPELINE_REQUEST", "mathematical request must be an object")
    # Installed execute() historically passes this explicit wrapper. Its
    # installation hash is checked by observe_registered_pipeline below.
    if set(value) == {"request", "prepared", "installation_sha256"}:
        require(canonical_bytes(value["prepared"]) == canonical_bytes(arithmetic.prepare_request(value["request"])),
                "PIPELINE_REQUEST", "prepared input differs from original request")
        value = value["request"]
    if profile_id == "encabulator-v2-exp":
        exponential.parse_request(value)
    elif profile_id in ("encabulator-v2-native-closed", "encabulator-v2-native-conditional"):
        require(set(value) == {"format", "kind", "proof", "goal"} and value["format"] == PROOF_REQUEST
                and value["kind"] in ("closed", "conditional")
                and profile_id == "encabulator-v2-native-" + value["kind"],
                "PIPELINE_REQUEST", "native proof profile and explicit kind differ")
        require(type(value["proof"]) is dict and type(value["goal"]) is dict,
                "PIPELINE_REQUEST", "literal native proof and goal required")
    else:
        arithmetic.prepare_request(value)
        selected = value["profile"] if value["operation"] == "matrix_product" else value["operation"].replace("_", "-")
        require(profile_id == "encabulator-v2-" + selected,
                "PIPELINE_REQUEST", "profile does not match the original operation")
    return value


def check_pipeline_candidate(profile_id, request, candidate):
    """Independent exact receiver check over fresh mathematical candidate bytes."""
    value = parse_request(profile_id, request)
    require(type(candidate) is bytes and len(candidate) <= MAX_REQUEST_BYTES,
            "PIPELINE_RESULT", "bounded mathematical candidate required")
    if profile_id == "encabulator-v2-exp":
        interval = _load(candidate)
        require(type(interval) is list, "PIPELINE_RESULT", "exact scalar interval required")
        return canonical_bytes(exponential.verify_enclosure(value, interval))
    require(value.get("format") == arithmetic.REQUEST,
            "PIPELINE_RESULT", "native proof replay requires the separate reference checker")
    return canonical_bytes(arithmetic.check_candidate(value, _load(candidate)))


def check_conditional_reference(proof, goal, policy, native_receipt, reference):
    """Bind fresh native/reference results to the same complete literal inputs.

    Calling this on supplied JSON alone establishes no replay observation. The
    pipeline calls it only on bytes produced by its separate successful runs.
    """
    require(all(type(raw) is bytes and 0 < len(raw) <= MAX_REQUEST_BYTES
                for raw in (proof, goal, policy, native_receipt, reference)),
            "PIPELINE_RESULT", "bounded literal proof, goal, policy and reports required")
    report, receipt, target = _load(reference), _load(native_receipt), _load(goal)
    fields = ("status", "statement", "usedAssumptions", "usedAntecedentIndices",
              "proofSha256", "goalSha256", "policySha256")
    require(type(report) is dict and type(receipt) is dict
            and report.get("format") == "riemann-encabulator/conditional-python-replay-v1"
            and receipt.get("format") == "riemann-encabulator/conditional-receipt-v1"
            and all(key in report and key in receipt and canonical_bytes(report[key]) == canonical_bytes(receipt[key]) for key in fields)
            and report["proofSha256"] == sha256(proof).hexdigest()
            and report["goalSha256"] == sha256(goal).hexdigest()
            and report["policySha256"] == sha256(policy).hexdigest(),
            "PIPELINE_RESULT", "native/reference receipt differs on exact input, statement or premise inventory")
    indices = report["usedAntecedentIndices"]
    antecedents = target.get("antecedents") if type(target) is dict else None
    require(type(indices) is list and type(antecedents) is list
            and all(type(index) is int and 0 <= index < len(antecedents) for index in indices)
            and indices == sorted(set(indices))
            and canonical_bytes(report["usedAssumptions"]) == canonical_bytes([antecedents[index] for index in indices])
            and canonical_bytes(report["statement"]) == canonical_bytes(target.get("consequent"))
            and report["status"] == ("conditional" if indices else "established"),
            "PIPELINE_RESULT", "conditional reference does not bind the actual used antecedents")
    return reference


def check_native_receipt(kind, proof, goal, policy, raw):
    """Check direct Rust CLI output without an SDK's writable staging directory.

    The private read-only runtime invokes ``verify``/``verify-conditional`` on
    receiver-created input files. This binding check and the independent Python
    calculus both run before a result is retained.
    """
    require(kind in ("closed", "conditional") and type(raw) is bytes
            and 0 < len(raw) <= MAX_REQUEST_BYTES, "PIPELINE_RESULT", "bounded native receipt required")
    value, target, settings = _load(raw), _load(goal), _load(policy)
    fields = {"format", "status", "statement", "usedAssumptions", "work", "proofSha256", "goalSha256", "policySha256", "registrySha256", "verifierSourceSha256"}
    if kind == "conditional": fields.add("usedAntecedentIndices")
    require(type(value) is dict and set(value) == fields
            and raw == _native(value)
            and value["format"] == "riemann-encabulator/" + ("verification-receipt-v1" if kind == "closed" else "conditional-receipt-v1")
            and type(value["work"]) is int and 0 <= value["work"] <= 1_000_000
            and value["proofSha256"] == sha256(proof).hexdigest()
            and value["goalSha256"] == sha256(goal).hexdigest()
            and value["policySha256"] == sha256(policy).hexdigest()
            and value["registrySha256"] == REGISTRY[kind]
            and value["verifierSourceSha256"] == VERIFIER_SOURCE,
            "PIPELINE_RESULT", "native receipt source, registry, exact input or bounded result differs")
    if kind == "closed":
        require(value["status"] == "established" and value["usedAssumptions"] == []
                and _native(value["statement"]) == goal,
                "PIPELINE_RESULT", "closed native receipt changed the target or admitted assumptions")
    else:
        antecedents, steps = target.get("antecedents"), _load(proof).get("steps")
        require(type(antecedents) is list and type(steps) is list,
                "PIPELINE_RESULT", "conditional proof lacks declared antecedents or steps")
        indices = [step.get("hypothesis") for step in steps if type(step) is dict and step.get("rule") == "assume"]
        require(all(type(index) is int and 0 <= index < len(antecedents) for index in indices),
                "PIPELINE_RESULT", "conditional proof references an absent hypothesis")
        indices = sorted(set(indices))
        require(value["usedAntecedentIndices"] == indices
                and canonical_bytes(value["usedAssumptions"]) == canonical_bytes([antecedents[index] for index in indices])
                and canonical_bytes(value["statement"]) == canonical_bytes(target.get("consequent"))
                and value["status"] == ("conditional" if indices else "established")
                and type(settings.get("allowedAssumptions")) is list
                and all(_native(atom) in [_native(item) for item in settings["allowedAssumptions"]] for atom in antecedents),
                "PIPELINE_RESULT", "native conditional status, statement or used assumptions differ")
    return True


def _validate_exp_driver(provision, runtime, manifest):
    from .exp_driver_source_v2 import source_bytes
    path = runtime["programs"].get("exp_driver")
    require(type(path) is str and path.startswith("provider/")
            and path[9:] in manifest["files"] and manifest["files"][path[9:]]["kind"] == "elf",
            "PIPELINE_PROVISION", "validated-real driver is absent from the pinned installation")
    adapter = runtime["files"].get("receiver/exp_driver.rs")
    raw = source_bytes()
    require(adapter is not None and adapter["bytes"] == len(raw) and adapter["sha256"] == sha256(raw).hexdigest(),
            "PIPELINE_PROVISION", "validated-real adapter source differs from receiver code")
    for source, expected_blob in exponential.expected_provider()["source_blobs"].items():
        path = "provider/source/" + source
        require(path in runtime["files"], "PIPELINE_PROVISION", "validated-real source blob is absent")
        raw, _ = _read(provision.runtime.root / path, 128 * 1024**2)
        actual = sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        require(actual == expected_blob, "PIPELINE_PROVISION", "validated-real source does not match the selected E2 pin")


@dataclass(frozen=True)
class PipelineRun:
    profile_id: str
    request: bytes
    candidate: bytes
    mode: str
    goal: bytes
    subject: bytes
    result: bytes
    evidence: bytes
    log: bytes
    environment: dict
    used: dict
    accounting: dict
    reference: bytes = b""
    native_policy: bytes = b""
    reference_execution: dict | None = None

    def observation(self):
        return Observation(mode=self.mode, goal=self.goal, subject=self.subject, result=self.result,
                           evidence=self.evidence, log=self.log, succeeded=True,
                           environment=self.environment, used=self.used)


def _must_pass(supervisor, role, program, arguments=(), *, data=b"", checker, cancellation_fd=None):
    row = supervisor.attempt(role, supervisor.program(program), arguments, input_bytes=data,
                             artifact_stream="stdout", output_checker=checker, cancellation_fd=cancellation_fd)
    if row["status"] != "LITERAL_OBSERVED_PASS":
        from ..errors import AppError
        error = AppError("PIPELINE_EXECUTION", "native " + role + " stage failed; no mathematical result")
        error.native_failure = {"stage": role, "program": program, "observation": row,
            "stderr_tail": supervisor.last_outputs.get("stderr", b"")[-4096:].decode("utf-8", errors="replace")}
        raise error
    return supervisor.last_outputs["stdout"]


def _run_stages(profile_id, request, provision, limits, cancellation_fd, *, delegation=None):
    installed, runtime, manifest = prepare_provision(provision)
    original = strict_loads(request, max_bytes=MAX_REQUEST_BYTES)
    if type(original) is dict and set(original) == {"request", "prepared", "installation_sha256"}:
        require(original["installation_sha256"] == installed["inventory_sha256"],
                "PIPELINE_PROVISION", "request installation identity differs from measured bytes")
    value = parse_request(profile_id, request)
    canonical_request = canonical_bytes(value)
    asset = lambda name: "/" + provision.assets[name]
    source = "E1" if profile_id == "encabulator-v2-i64" else "E2"
    result = proof = goal = candidate = reference = policy = b""; used = {}; native = False
    with RuntimeSupervisorCandidate(delegation or provision.delegation, provision.runtime_parent,
            closure=provision.runtime, worker_uid=provision.worker_uid, worker_gid=provision.worker_gid,
            limits=limits) as supervisor:
        if profile_id == "encabulator-v2-exp":
            _validate_exp_driver(provision, runtime, manifest)
            lower, upper, terms, _ = exponential.parse_request(value)
            supervisor.receiver_step("producer", lambda: canonical_request)
            words = (str(lower.numerator), str(lower.denominator), str(upper.numerator), str(upper.denominator), str(terms))
            observed = {}
            def exp_check(raw):
                try: elements = raw.decode("ascii").split()
                except UnicodeError: return False
                if len(elements) != 2: return False
                observed["candidate"] = canonical_bytes(elements)
                check_pipeline_candidate(profile_id, canonical_request, observed["candidate"])
                return True
            native_bytes = _must_pass(supervisor, "provider", "exp_driver", data=" ".join(words).encode("ascii"), checker=exp_check, cancellation_fd=cancellation_fd)
            candidate = observed["candidate"]
            supervisor.receiver_step("native_verifier", lambda: canonical_bytes({"status": "NOT_APPLICABLE_NATIVE_NUMERIC", "proof_claimed": False}))
            reference = supervisor.receiver_step("independent_checker", lambda: check_pipeline_candidate(profile_id, canonical_request, candidate))
            result = supervisor.receiver_step("finalize", lambda: candidate)
            goal = canonical_request; proof = native_bytes; mode = "native_numeric"
        elif value.get("operation") == "matrix_product":
            mapped = arithmetic.prepare_request(value)
            supervisor.receiver_step("producer", lambda: canonical_bytes(mapped))
            words = [value["profile"], *map(str, mapped["shape"])] + [item for matrix in (value["left"], value["right"]) for row in matrix for item in row]
            observed = {}
            def matrix_check(raw):
                try: elements = raw.decode("ascii").split()
                except UnicodeError: return False
                rows, _, columns = mapped["shape"]
                if len(elements) != rows * columns: return False
                observed["candidate"] = canonical_bytes({"matrix": [elements[i * columns:(i + 1) * columns] for i in range(rows)]})
                check_pipeline_candidate(profile_id, canonical_request, observed["candidate"])
                return True
            native_bytes = _must_pass(supervisor, "provider", "matrix_driver", data=" ".join(words).encode("ascii"), checker=matrix_check, cancellation_fd=cancellation_fd)
            candidate = observed["candidate"]
            supervisor.receiver_step("native_verifier", lambda: canonical_bytes({"status": "NOT_APPLICABLE_NATIVE_NUMERIC", "proof_claimed": False}))
            reference = supervisor.receiver_step("independent_checker", lambda: check_pipeline_candidate(profile_id, canonical_request, candidate))
            result = supervisor.receiver_step("finalize", lambda: candidate)
            goal = canonical_request; proof = native_bytes; mode = "native_numeric"
        else:
            kind = value.get("kind", "closed")
            mapped = None
            if value.get("operation") in ("linear_program", "signed_gram"):
                mapped = arithmetic.prepare_request(value)
                data = mapped["problem"] if value["operation"] == "linear_program" else mapped["native_request"]
                paths = supervisor.input_files({"request.json": _native(data)})
                operation = "linear-program" if value["operation"] == "linear_program" else "signed-gram"
                proof = _must_pass(supervisor, "producer", "node", ("--max-old-space-size=128", asset("planner"), "plan", operation, paths["request.json"]),
                                   checker=lambda raw: type(_load(raw)) is dict, cancellation_fd=cancellation_fd)
                if value["operation"] == "linear_program":
                    steps = _load(proof).get("steps")
                    require(type(steps) is list and [row.get("rule") for row in steps] == ["linearProgramProblem", "linearProgramCertificate"],
                            "PIPELINE_RESULT", "planner returned unselected LP proof rules")
                    candidate = canonical_bytes({"mapped": mapped, "witness": steps[1]["witness"]})
                    checked = _load(check_pipeline_candidate(profile_id, canonical_request, candidate))
                    goal = _native(checked["result"]["goal"])
                else:
                    candidate = canonical_bytes({key: mapped[key] for key in ("goal", "selected_labels", "mask", "norm")})
                    goal = _native(mapped["goal"])
            else:
                proof, goal = _native(value["proof"]), _native(value["goal"])
                supervisor.receiver_step("producer", lambda: proof)
                candidate = canonical_bytes({"goal": value["goal"], "proof": value["proof"], "kind": kind})
            policy = _must_pass(supervisor, "provider", "rust_verifier", (("policy" if kind == "closed" else "conditional-policy"),),
                                checker=lambda raw: sha256(raw).hexdigest() == POLICY_PINS[kind], cancellation_fd=cancellation_fd)
            if kind == "conditional":
                # The declared antecedents are allowed as assumptions, never
                # discharged or presented as established mathematical facts.
                selected_policy = _load(policy)
                antecedents = _load(goal).get("antecedents")
                require(type(antecedents) is list and 0 < len(antecedents) <= 64,
                        "PIPELINE_REQUEST", "conditional goal needs its explicit bounded premise inventory")
                selected_policy["allowedAssumptions"] = antecedents
                policy = _native(selected_policy)
            paths = supervisor.input_files({"proof.json": proof, "goal.json": goal, "policy.json": policy})
            args = ("verify" if kind == "closed" else "verify-conditional",
                    paths["proof.json"], paths["goal.json"], paths["policy.json"])
            result = _must_pass(supervisor, "native_verifier", "rust_verifier", args,
                                checker=lambda raw: check_native_receipt(kind, proof, goal, policy, raw), cancellation_fd=cancellation_fd)
            paths = supervisor.input_files({"proof.json": proof, "goal.json": goal, "policy.json": policy, "receipt.json": result})
            if kind == "closed":
                args = ("-EsB", asset("reference_closed"), paths["proof.json"], paths["goal.json"])
                checker = lambda raw: canonical_bytes(_load(raw)) == canonical_bytes(_load(goal))
            else:
                args = ("-EsB", asset("reference_conditional"), paths["proof.json"], paths["goal.json"], paths["policy.json"], "--native-receipt", paths["receipt.json"])
                checker = lambda raw: bool(check_conditional_reference(proof, goal, policy, result, raw))
            reference = _must_pass(supervisor, "independent_checker", "python", args, checker=checker, cancellation_fd=cancellation_fd)
            if mapped is not None: check_pipeline_candidate(profile_id, canonical_request, candidate)
            if kind == "conditional":
                indices = _load(result).get("usedAntecedentIndices")
                antecedents = _load(goal).get("antecedents")
                require(type(indices) is list and indices and len(indices) == len(set(indices)) and type(antecedents) is list
                        and all(type(index) is int and 0 <= index < len(antecedents) for index in indices),
                        "PIPELINE_RESULT", "conditional receipt lacks exact used antecedents")
                used = {"antecedent_" + str(index): _native(antecedents[index]) for index in indices}
            supervisor.receiver_step("finalize", lambda: result)
            mode = "native_conditional" if kind == "conditional" else "native_closed"
            native = True
        accounting = supervisor.domain.ledger.seal_observations()
        log = canonical_bytes({"stages": supervisor.results, "accounting": accounting,
                               "literal_request_sha256": sha256(request).hexdigest(),
                               "mathematical_request_sha256": sha256(canonical_request).hexdigest(),
                               "native_proof_observed": native, "kernel_qualification": False})
        environment = {"repository": SOURCES[source]["repository"], "commit": SOURCES[source]["commit"], "tree": SOURCES[source]["tree"],
            "toolchain": runtime["toolchain"], "closure_sha256": runtime["closure_sha256"],
            "executable_sha256": runtime["files"][runtime["programs"]["exp_driver" if profile_id == "encabulator-v2-exp" else "matrix_driver" if mode == "native_numeric" else "rust_verifier"]]["sha256"],
            "verifier_sha256": runtime["files"][runtime["programs"]["rust_verifier"]]["sha256"],
            "rule_registry_sha256": REGISTRY["conditional" if mode == "native_conditional" else "closed"],
            "resource_profile_sha256": sha256(canonical_bytes({"limits": accounting["limits"], "runtime": runtime["manifest_sha256"], "native_policy_sha256": sha256(policy).hexdigest()})).hexdigest()}
        reference_execution = {"mode": "IN_PROCESS_EXACT_RECEIVER" if mode == "native_numeric" else "SEPARATE_REFERENCE_PROGRAM",
            "result_sha256": sha256(reference).hexdigest(), "closure_sha256": runtime["closure_sha256"],
            "executable_sha256": runtime["files"][runtime["programs"]["python"]]["sha256"] if native else None,
            "script_path": provision.assets["reference_conditional" if mode == "native_conditional" else "reference_closed"] if native else None,
            "script_sha256": runtime["files"][provision.assets["reference_conditional" if mode == "native_conditional" else "reference_closed"]]["sha256"] if native else None}
    return PipelineRun(profile_id, request, candidate, mode, goal, goal, result, proof, log, environment, used, accounting,
                       reference, policy, reference_execution)


def observe_registered_pipeline(profile_id, request, provision, limits=None, cancellation_fd=None, *, publication=None):
    """Explicit local candidate execution; production admission is unchanged.

    Kernel prerequisites are checked before any provider starts. This API never
    accepts an environment variable or receipt flag as containment evidence.
    """
    require(limits is None or type(limits) is AggregateLimits, "AGGREGATE_LIMITS", "typed aggregate limits required")
    require(type(profile_id) is str and profile_id in PROFILES and type(request) is bytes
            and 0 < len(request) <= MAX_REQUEST_BYTES, "PIPELINE_REQUEST", "bounded registered request required")
    require(type(provision) is PipelineProvision, "PIPELINE_PROVISION", "receiver-selected provision required")
    limits = limits or AggregateLimits()
    from .whole_run_candidate_v2 import run_contained
    byte_fields = ("request", "candidate", "goal", "subject", "result", "evidence", "log", "reference", "native_policy")
    def execute(delegation):
        run = _run_stages(profile_id, request, provision, limits, None, delegation=delegation)
        envelope = {"profile_id": run.profile_id, "mode": run.mode, "environment": run.environment,
                    "accounting": run.accounting, "reference_execution": run.reference_execution,
                    "used": {name: base64.b64encode(raw).decode("ascii") for name, raw in run.used.items()},
                    **{name: base64.b64encode(getattr(run, name)).decode("ascii") for name in byte_fields}}
        raw = canonical_bytes(envelope)
        require(run.accounting["output_bytes"] + len(raw) <= limits.output_bytes,
                "AGGREGATE_EXHAUSTED", "stage streams plus final envelope exceed one output budget")
        return raw
    def decode_result(raw, enclosing):
        # Only the retained pipe from our stopped, attached receiver child feeds
        # this fixed decoder. Materialization remains inside final host resource
        # accounting and precedes any externally visible publication.
        value = strict_loads(raw, max_bytes=limits.output_bytes)
        fields = {name: base64.b64decode(value[name], validate=True) for name in byte_fields}
        used = {name: base64.b64decode(data, validate=True) for name, data in value["used"].items()}
        accounting = {"stages": value["accounting"], "enclosing": enclosing,
                      "combined_output_bytes": value["accounting"]["output_bytes"] + enclosing["output_bytes"],
                      "aggregate_enforcement_qualified": False, "release_authorized": False}
        return PipelineRun(value["profile_id"], fields["request"], fields["candidate"], value["mode"],
            fields["goal"], fields["subject"], fields["result"], fields["evidence"], fields["log"],
            value["environment"], used, accounting, fields["reference"], fields["native_policy"], value["reference_execution"])
    decoded, _ = run_contained(execute, delegation=provision.delegation, limits=limits,
                              cancellation_fd=cancellation_fd, publication=publication,
                              receiver_decode=decode_result)
    return decoded
