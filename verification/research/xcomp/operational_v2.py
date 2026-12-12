"""Receiver-owned operational adapters for the frozen XCOMP portfolio.

Plans select fixed local adapters and provisioned files. They cannot supply
commands, import Python plugins, deserialize Observation objects, mark a kernel
backend admitted, or turn a detached receipt into an execution event. Every
BoundEvidence returned below is constructed in the process which invokes and
checks a fresh registered execution. Preparation is a separate, nonqualifying
discovery pass; its policies must be frozen before the accepting replay.
"""
from __future__ import annotations

from dataclasses import dataclass
from contextlib import contextmanager
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import sys

from . import qualify_v2 as q

FORMAT = "Permansson.XComp.OperationalPlan.v2"
MAX_PLAN_BYTES = 16 * 1024 * 1024
MAX_INPUT_BYTES = 4 * 1024 * 1024

# These are complete selected receiving modules, not caller-chosen declarations.
# A scope observation proves the generic correspondence API at these bytes. It
# never claims that a supplied empirical model was identified or calibrated.
RECEIVING_SCOPES = {
    "count-law-v2": ("PermanssonResearch.Compatibility.FiniteLawCorrespondenceV2",),
    "history-v2": ("PermanssonResearch.Compatibility.HistoryLawCorrespondenceV2",),
    "identification-v2": ("PermanssonResearch.Compatibility.FFBBPIdentification",),
    "lp-v2": ("PermanssonResearch.ApplicationBridge.LinearProgramReceipt",),
    "exp-v2": ("PermanssonResearch.Compatibility.ExternalExpEnclosure",),
    "ct-interval-v2": ("PermanssonResearch.ContinuousTime.FullDomainIntervalPortV2",),
}
NATIVE_PROFILES = {
    "arithmetic-i64": "encabulator-v2-i64",
    "arithmetic-i128": "encabulator-v2-i128",
    "arithmetic-i128-to-i64": "encabulator-v2-i128-to-i64",
    "arithmetic-metered": "encabulator-v2-metered",
    "lp-v2": "encabulator-v2-linear-program",
    "conditional-v2": "encabulator-v2-native-conditional",
    "exp-v2": "encabulator-v2-exp",
}


def _exact(value, fields, label):
    q.require(type(value) is dict and set(value) == set(fields), "unexpected " + label + " fields")
    return value


def _hash_file(path):
    with Path(path).open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def _ordinary(path, *, directory=False):
    path = Path(os.path.abspath(path))
    q.require(path == path.resolve(strict=True), "linked operator input path")
    q.require(path.is_dir() if directory else path.is_file(), "missing ordinary operator input")
    return path


def _blob(spec, base):
    _exact(spec, {"path", "sha256"}, "pinned input")
    q.require(type(spec["path"]) is str and type(spec["sha256"]) is str
              and re.fullmatch(r"[0-9a-f]{64}", spec["sha256"]), "invalid pinned input")
    path = _ordinary(base / spec["path"])
    q.require(path.stat().st_size <= MAX_INPUT_BYTES, "operator input exceeds byte limit")
    raw = path.read_bytes()
    q.require(q.digest(raw) == spec["sha256"], "operator input bytes differ from selected digest")
    return str(path), raw


def _binary(spec, base):
    _exact(spec, {"path", "sha256"}, "runtime executable")
    q.require(type(spec["path"]) is str and type(spec["sha256"]) is str
              and re.fullmatch(r"[0-9a-f]{64}", spec["sha256"]), "invalid runtime executable pin")
    path = _ordinary(base / spec["path"])
    q.require(os.access(path, os.X_OK) and _hash_file(path) == spec["sha256"],
              "runtime executable differs from selected digest")
    return str(path), spec["sha256"]


@dataclass(frozen=True)
class OperationalPlan:
    """Receiver-held immutable bytes; this is not an execution observation."""
    payload: bytes
    jobs: tuple[tuple[str, bytes], ...]
    inputs: tuple[tuple[str, str, bytes], ...]

    def data(self):
        return json.loads(self.payload)

    def job_map(self):
        return {key: json.loads(raw) for key, raw in self.jobs}

    def input_map(self):
        return {key: (Path(path), raw) for key, path, raw in self.inputs}


def load_plan(path, *, selected, catalog):
    """Validate operator configuration and freeze every supplied byte in memory."""
    path = _ordinary(path)
    q.require(path.stat().st_size <= MAX_PLAN_BYTES, "operational plan exceeds byte limit")
    value = q._read_json(path)
    _exact(value, {"format", "jobs"}, "operational plan")
    q.require(value["format"] == FORMAT and type(value["jobs"]) is dict,
              "unsupported operational plan")
    rows = {r["id"]: r for r in catalog["matrix"]["tuples"]}
    allowed = {identifier + ":" + role for identifier in selected
               for role in rows[identifier]["evidence_roles"]}
    q.require(set(value["jobs"]) <= allowed, "operational job is outside selected evidence roles")
    jobs, inputs = [], []
    for key, original in sorted(value["jobs"].items()):
        job = dict(original) if type(original) is dict else original
        q.require(type(job) is dict and type(job.get("adapter")) is str, "invalid operational job")
        identifier, role = key.split(":", 1)
        adapter = job["adapter"]
        fields = {
            "receiving_scope": {"adapter", "compiler"},
            "receiving_subject": {"adapter", "compiler", "descriptor"},
            "source_replay": {"adapter", "toolchain", "node"},
            "native_pipeline": {"adapter", "provision", "request"},
            "independent_native": {"adapter", "native_role"},
            "receiver_candidate": {"adapter", "request"},
        }
        q.require(adapter in fields, "unregistered execution adapter")
        _exact(job, fields[adapter], "execution adapter")
        if adapter in {"receiving_scope", "receiving_subject"}:
            q.require(role == "receiving" and identifier in RECEIVING_SCOPES,
                      "receiving adapter cannot satisfy this role")
        elif adapter == "source_replay":
            q.require((identifier == "opica-historical" and role in {"native", "legacy_consumer"}) or
                      (identifier in {*NATIVE_PROFILES} - {"lp-v2", "exp-v2"} and role == "legacy_consumer"),
                      "historical replay cannot satisfy this tuple role")
            job["toolchain"] = str(_ordinary(path.parent / job["toolchain"], directory=True))
            if job["node"] is not None:
                job["node"], job["node_sha256"] = _binary(job["node"], path.parent)
        elif adapter == "native_pipeline":
            q.require(role == "native" and identifier in NATIVE_PROFILES,
                      "native adapter cannot satisfy this tuple role")
        elif adapter == "independent_native":
            q.require(role == "independent" and identifier in NATIVE_PROFILES and
                      job["native_role"] == identifier + ":native" and
                      job["native_role"] in value["jobs"] and
                      type(value["jobs"][job["native_role"]]) is dict and
                      value["jobs"][job["native_role"]].get("adapter") == "native_pipeline",
                      "independent checker requires its same-attempt native producer")
        elif adapter == "receiver_candidate":
            q.require(identifier == "ct-interval-v2" and role == "independent",
                      "local candidate cannot replace a foreign native execution")
        if "compiler" in job:
            job["compiler"], job["compiler_sha256"] = _binary(job["compiler"], path.parent)
        for field in ("descriptor", "provision", "request"):
            if field in job:
                location, raw = _blob(job[field], path.parent)
                inputs.append((key + ":" + field, location, raw))
                job[field] = location
        jobs.append((key, q.encoded(job)))
    return OperationalPlan(q.encoded(value), tuple(jobs), tuple(inputs))


def input_inventory(plan):
    q.require(type(plan) is OperationalPlan, "receiver-owned operational plan required")
    return {key: {"path": path, "sha256": q.digest(raw), "bytes": len(raw)}
            for key, path, raw in plan.inputs}


def plan_binding(plan):
    return {"plan_sha256": q.digest(plan.payload), "resolved_jobs_sha256": q.digest(plan.job_map()),
            "inputs": input_inventory(plan)}


@contextmanager
def controls_environment(frozen, plan):
    """Use the explicitly pinned receiving compiler for mandatory Lean controls.

    This scope is used by the single-threaded operator CLI. It does not install
    tools or provide an admission flag, and restores the caller's environment.
    """
    tests = q._required_tests(frozen.data())
    if not any(row["kind"] == "receiving_lean" for row in tests.values()):
        yield
        return
    choices = {(row["compiler"], row["compiler_sha256"]) for row in plan.job_map().values()
               if "compiler" in row}
    q.require(len(choices) == 1, "mandatory Lean controls require one explicit pinned receiving compiler")
    compiler, pin = choices.pop()
    q.require(_hash_file(compiler) == pin, "control compiler changed after selection")
    from verification.research import unified_integration_qualification as kernel
    data = frozen.data()
    runtime = kernel.runtime_context(compiler, data["source"]["commit"], data["source"]["tree"])
    env = kernel.runtime_environment(runtime)
    env.update(PERMANSSON_PAPER_LEAN=compiler, PERMANSSON_X1_LEAN=compiler, PERMANSSON_LEAN=compiler)
    before = dict(os.environ)
    try:
        for key in ("LD_PRELOAD", "LD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES", "PYTHONPATH", "LEAN_SRC_PATH"):
            os.environ.pop(key, None)
        os.environ.update(env)
        yield
    finally:
        os.environ.clear()
        os.environ.update(before)


def check_inputs(plan):
    for key, path, raw in plan.inputs:
        actual = _ordinary(path)
        q.require(actual.stat().st_size == len(raw) and actual.read_bytes() == raw,
                  "provisioned input changed after selection: " + key)
    for key, job in plan.job_map().items():
        for runtime in ("compiler", "node"):
            if job.get(runtime) is not None:
                path = _ordinary(job[runtime])
                q.require(_hash_file(path) == job[runtime + "_sha256"],
                          "runtime changed after selection: " + key)


def _environment(pin, *, toolchain, closure, executable, verifier, registry, resources):
    return {**{k: pin[k] for k in ("repository", "commit", "tree")},
            "toolchain": toolchain, "closure_sha256": closure,
            "executable_sha256": executable, "verifier_sha256": verifier,
            "rule_registry_sha256": registry, "resource_profile_sha256": resources}


def _policy(key, observation):
    """Prepare a future replay policy; this function confers no qualification."""
    value = {"format": q.authority.POLICY, "mode": observation.mode,
             "capability": "xcomp.operational.v2/" + key,
             "goal_sha256": q.digest(observation.goal), "subject_sha256": q.digest(observation.subject),
             "result_sha256": q.digest(observation.result), "environment": observation.environment,
             "antecedents": {k: q.digest(v) for k, v in observation.used.items()}}
    if observation.mode in q.authority.LEAN_MODES:
        value["expected_lean"] = {k: observation.lean[k] for k in ("declaration", "elaborated_type", "universes")}
        value["allowed_axioms"] = sorted(q.authority.FOUNDATIONS[observation.environment["repository"]])
    return q.authority.validate_policy(value)


def _scope_observation(frozen, key, job, folder):
    """Freshly compile all selected generic correspondence modules and audit them."""
    from verification.research import unified_integration_qualification as kernel
    from permansson_app.proof import receiving_execution_v2 as receiving
    from .closure_audit_v2 import loaded_closure
    data = frozen.data()
    identifier = key.split(":", 1)[0]
    modules = list(RECEIVING_SCOPES[identifier])
    runtime = kernel.runtime_context(job["compiler"], data["source"]["commit"], data["source"]["tree"])
    observed = kernel.replay_compiled_scope(modules, runtime, folder / "kernel")
    names = [row["theorem"] for row in observed["records"]]
    q.require(names and len(set(names)) == len(names) and
              all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name) for name in names),
              "invalid complete receiving theorem inventory")
    # Re-observe universe *names* as a JSON list (the historical exporter keeps
    # its original printable universe representation). No policy supplies them.
    source = "import Lean\n" + "\n".join("import " + module for module in modules)
    source += '\nopen Lean Elab Command\nrun_cmd do\n'
    source += '  for declaration in #[' + ", ".join(json.dumps(name) for name in names) + '] do\n'
    source += '''    let nm := declaration.toName
    let info ← getConstInfo nm
    unless info.isTheorem do throwError "selected export is not a theorem"
    let ax ← collectAxioms nm
    IO.println ("XCOMP_OPERATIONAL_TYPE " ++ (Json.mkObj [
      ("declaration", toJson declaration), ("elaborated_type", toJson (reprStr info.type)),
      ("universes", toJson (info.levelParams.map Name.toString)),
      ("axioms", toJson (ax.map Name.toString))]).compress)
  let env ← getEnv
  IO.println ("XCOMP_SCOPE_MODULES " ++ (toJson (env.header.moduleNames.map Name.toString)).compress)
'''
    audit = folder / "ScopeAudit.lean"
    audit.write_text(source)
    roots = {k: Path(v) for k, v in runtime["roots"].items()}
    roots["fresh"] = (folder / "kernel/objects").resolve()
    env = kernel.runtime_environment(runtime, roots=roots)
    command = receiving._command(Path(job["compiler"]), ["--trust=1", "-j1", "-M4500", str(audit)],
                                 frozen.root, env, folder / "scope-audit.log")
    q.require(command["exit_code"] == 0, "receiving scope audit did not succeed")
    log = (folder / "scope-audit.log").read_bytes()
    records = [json.loads(line.split(" ", 1)[1]) for line in log.decode().splitlines()
               if line.startswith("XCOMP_OPERATIONAL_TYPE ")]
    q.require([r["declaration"] for r in records] == names, "receiving theorem inventory changed")
    for row in records:
        _exact(row, {"declaration", "elaborated_type", "universes", "axioms"}, "observed theorem")
        q.require(set(row["axioms"]) <= q.authority.FOUNDATIONS[q.authority.RECEIVER], "receiving axiom exceeds policy")
        row["axioms"] = sorted(row["axioms"])
    imported = [json.loads(line.split(" ", 1)[1]) for line in log.decode().splitlines()
                if line.startswith("XCOMP_SCOPE_MODULES ")]
    q.require(len(imported) == 1, "missing actual scope compiler module inventory")
    loaded_closure(imported[0], roots, ("PermanssonLean.", "PermanssonResearch."),
                   runtime["compiler_banner"], expected=observed["closure"], include_ir_signatures=True)
    q.require(kernel.runtime_context(job["compiler"], data["source"]["commit"], data["source"]["tree"]) == runtime,
              "receiving runtime changed during execution")
    pin = data["source"]
    goal = q.encoded({"format": "Permansson.XComp.GenericCorrespondenceGoal.v2", "tuple": identifier, "modules": modules})
    subject = q.encoded({"scope": "COMPLETE_GENERIC_CORRESPONDENCE_API", "modules": {
        module: _hash_file(frozen.root / (module.replace(".", "/") + ".lean")) for module in modules}})
    evidence = q.encoded({"scope": "FRESH_GENERIC_SOURCE_AND_COMPLETE_COMPILED_CLOSURE",
                          "compiled_closure_sha256": observed["closure_sha256"],
                          "declarations": records, "source_compilations": observed["fresh_source_compilations"]})
    environment = _environment(pin, toolchain=runtime["toolchain"], closure=observed["closure_sha256"],
        executable=_hash_file(job["compiler"]), verifier=_hash_file(Path(__file__)),
        registry=q.digest({"modules": modules, "source": subject.decode()}),
        resources=q.digest({"enforcement": receiving.ENFORCEMENT, "aggregate": False}))
    return q.authority.Observation(mode="receiving_lean", goal=goal, subject=subject,
        result=q.encoded(records), evidence=evidence, log=log, succeeded=True,
        environment=environment, used={}, lean=records[0]), None


def _opica_exports(log, expected):
    """Match the receiver's fresh compiler rows to the same three native exports."""
    from .closure_audit_v2 import exact_exports
    rows = [json.loads(line.removeprefix("XCOMP_OPICA ")) for line in log.splitlines()
            if line.startswith("XCOMP_OPICA ")]
    exact_exports(rows, expected)
    for row in rows:
        _exact(row, {"declaration", "type", "proof", "axioms", "universes"}, "OPICA export")
        names = row["universes"]
        q.require(type(names) is list and all(type(n) is str and n for n in names)
                  and len(names) == len(set(names)), "invalid OPICA universe parameters")
    return rows


def _opica_probe(native, prefix, source, closure, folder):
    """The immutable OPICA audit omits universe names. Observe them in its own world."""
    from . import replay_v2 as replay
    from .closure_audit_v2 import loaded_closure
    matrix, scenarios = replay.policies()
    profile, reference = matrix["profiles"]["opica"], scenarios["opica"]
    legacy = replay.legacy
    legacy.toolchain(prefix, profile)
    packages = legacy.package_paths(source, profile["lock_sha256"])
    roots = {"fresh": native / "verify/objects", **packages, "sysroot": prefix / "lib/lean"}
    folder.mkdir()
    env = legacy.environment(prefix, folder, roots)
    probe = folder / "UniverseAudit.lean"
    # Preserve the selected consumer's imports exactly. Recheck even the proof
    # value before associating any universe context with a historical row.
    probe.write_text("""import PermanssonResearch.ReverseSolver.ComputableFiniteMonitor
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  for declaration in #""" + json.dumps(reference["selected_apis"]) + """ do
    let name := declaration.toName
    let info ← getConstInfo name
    unless info.isTheorem do throwError "expected OPICA theorem"
    let some proof := info.value? (allowOpaque := true) | throwError "missing OPICA proof"
    let axioms ← collectAxioms name
    IO.println ("XCOMP_OPICA " ++ (Json.mkObj [
      ("declaration", toJson declaration), ("type", toJson (reprStr info.type)),
      ("proof", toJson (reprStr proof)), ("universes", toJson (info.levelParams.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString))]).compress)
  let env ← getEnv
  IO.println ("XCOMP_MODULES " ++ (toJson (env.header.moduleNames.map Name.toString)).compress)
""", encoding="utf-8")
    log = legacy.invoke([prefix / "bin/lean", "--trust=1", "-j1", "-M4500", probe],
                        folder, env, folder, "opica-universes").read_text(encoding="utf-8")
    rows = _opica_exports(log, reference["exports"])
    loaded_closure(legacy.modules(log), roots, ("PermanssonLean.", "PermanssonResearch."),
                   reference["compiler"], expected=closure["imports"])
    legacy.toolchain(prefix, profile)
    q.require(legacy.package_paths(source, profile["lock_sha256"]) == packages,
              "OPICA package roots changed during the universe audit")
    return rows


def _replay_evidence(folder, observed):
    """Keep the full object inventory detached and bind its exact persisted bytes."""
    path = folder / "replay/result.v2.json"
    raw = q.encoded(observed) + b"\n"
    q.require(_ordinary(path).read_bytes() == raw, "detached replay result differs from the live observation")
    files = {"replay/result.v2.json": q.digest(raw)}
    if observed["operation"] == "opica":
        for name in ("UniverseAudit.lean", "opica-universes.command.json",
                     "opica-universes.stdout", "opica-universes.stderr"):
            files["audit/" + name] = _hash_file(_ordinary(folder / "audit" / name))
    return q.encoded({"format": "Permansson.XComp.SourceReplayEvidence.v2", "files": files})


def _source_observation(frozen, key, job, folder):
    from . import replay_v2 as replay
    data = frozen.data(); identifier, role = key.split(":", 1)
    operation = "opica" if identifier == "opica-historical" else "signed-gram"
    source_role, host_role = ("ZP", "Z") if operation == "opica" else ("ZE", "E2")
    roots = data["provider_sources"]
    q.require(source_role in roots and host_role in roots, "historical source and consumer roots are not provisioned")
    inputs = {"source": Path(roots[source_role]["root"]), "host": Path(roots[host_role]["root"]),
              "toolchain": Path(job["toolchain"])}
    observed = replay.replay(operation, inputs, folder / "replay", receiver_commit=data["source"]["commit"],
                             receiver_tree=data["source"]["tree"], node=job["node"])
    native = folder / "replay/native"
    payload = q._read_json(native / "result.json")
    raw_records = (_opica_probe(native, inputs["toolchain"], inputs["source"],
                                observed["native"]["closure"], folder / "audit")
                   if operation == "opica" else payload["evidence"]["exports"])
    records = []
    for row in raw_records:
        records.append({"declaration": row.get("declaration", row.get("name")),
                        "elaborated_type": row.get("type", row.get("type_expression")),
                        "universes": row.get("universes"), "axioms": sorted(row["axioms"])})
    q.require(records and all(type(r["universes"]) is list and type(r["elaborated_type"]) is str for r in records),
              "historical exporter omitted exact type or universe context")
    expected_role = next(r for r in data["catalog"]["matrix"]["tuples"] if r["id"] == identifier)["evidence_roles"][role]
    pin = data["catalog"]["matrix"]["selected_sources"][expected_role["source_role"]]
    _, policies = replay.policies()
    reference = policies[operation]
    environment = _environment(pin, toolchain=payload["compiler"],
        closure=observed["native"]["closure"]["imports_sha256"],
        executable=_hash_file(Path(job["toolchain"]) / "bin/lean"),
        verifier=q.digest({"replay": _hash_file(Path(replay.__file__)), "adapter": _hash_file(Path(__file__))}),
        registry=q.digest(reference),
        resources=q.digest({"scope": "LOCAL_FIXED_HISTORICAL_REPLAY", "aggregate": False}))
    goal = q.encoded({"operation": operation, "scope": reference["scope"], "selected_exports": reference["exports"]})
    subject = q.encoded({"source": data["catalog"]["matrix"]["selected_sources"][source_role],
                         "consumer": data["catalog"]["matrix"]["selected_sources"][host_role]})
    logs = [(p.relative_to(native).as_posix(), p.read_bytes().decode("utf-8", "replace"))
            for p in sorted(native.glob("*.stdout"))]
    return q.authority.Observation(mode="source_lean", goal=goal, subject=subject,
        result=q.encoded(records), evidence=_replay_evidence(folder, observed), log=q.encoded(logs), succeeded=True,
        environment=environment, used={}, lean=records[0]), None


def _native_observation(frozen, key, job, folder, plan):
    from permansson_app.federation.registered_pipeline_v2 import load_provision, observe_registered_pipeline
    identifier = key.split(":", 1)[0]
    inputs = plan.input_map()
    provision = load_provision(Path(job["provision"]), q.digest(inputs[key + ":provision"][1]))
    request = inputs[key + ":request"][1]
    run = observe_registered_pipeline(NATIVE_PROFILES[identifier], request, provision)
    observation = run.observation()
    q.require(type(observation) is q.authority.Observation, "native runner did not return a live observation")
    return observation, run


def _instance_evidence(folder, observed):
    """Bind the complete literal observation without truncating large import maps."""
    path = folder / "instance-evidence.json"
    raw = q.encoded(observed) + b"\n"
    with path.open("xb") as stream:
        stream.write(raw)
    q.require(_ordinary(path).read_bytes() == raw, "detached instance evidence differs from the live observation")
    return q.encoded({"format": "Permansson.XComp.InstanceEvidence.v2", "files": {path.name: q.digest(raw)}})


def _subject_observation(frozen, key, job, folder, plan):
    from permansson_app.proof import receiving_execution_v2 as receiving
    from permansson_app.proof.subject_binding_v2 import subject
    data = frozen.data(); inputs = plan.input_map()
    from permansson_app.strict_json import strict_loads
    descriptor = strict_loads(inputs[key + ":descriptor"][1], max_bytes=MAX_INPUT_BYTES)
    selected = subject(descriptor)
    report = receiving.run_local(descriptor, frozen.root, job["compiler"], folder / "receiving",
        head=data["source"]["commit"], tree=data["source"]["tree"],
        compiler_sha256=job["compiler_sha256"])
    # The local instance runner reports direct imported objects only. It is an
    # observed instance, but cannot silently replace the complete closure role.
    from verification.research import unified_integration_qualification as kernel
    runtime = kernel.runtime_context(job["compiler"], data["source"]["commit"], data["source"]["tree"])
    modules = list(RECEIVING_SCOPES[key.split(":", 1)[0]])
    compiled = kernel.replay_compiled_scope(modules, runtime, folder / "closure")
    # Inventory the *actual instance's* full loaded closure. A generic module's
    # closure is not interchangeable with the closure of this emitted source.
    from .closure_audit_v2 import loaded_closure
    from permansson_app.proof.subject_binding_v2 import records as subject_records
    roots = {k: Path(v) for k, v in runtime["roots"].items()}
    roots["fresh"] = (folder / "closure/objects").resolve()
    env = kernel.runtime_environment(runtime, roots=roots)
    audit = folder / "InstanceClosure.lean"
    audit.write_bytes(selected.audit + ('\nrun_cmd do\n  let env ← getEnv\n'
        '  IO.println ("XCOMP_INSTANCE_MODULES " ++ (toJson (env.header.moduleNames.map Name.toString)).compress)\n').encode())
    prior = None
    for phase in ("discovery", "observed"):
        log_path = folder / ("instance-closure-" + phase + ".log")
        command = receiving._command(Path(job["compiler"]), ["--trust=1", "-j1", "-M4500", str(audit)],
                                     frozen.root, env, log_path)
        q.require(command["exit_code"] == 0, "instance closure replay failed")
        log = log_path.read_bytes()
        names = [json.loads(line.split(" ", 1)[1]) for line in log.decode().splitlines()
                 if line.startswith("XCOMP_INSTANCE_MODULES ")]
        q.require(len(names) == 1 and set(modules) <= set(names[0]),
                  "receiving instance omits selected correspondence modules")
        closure = loaded_closure(names[0], roots, ("PermanssonLean.", "PermanssonResearch."),
                                 runtime["compiler_banner"], expected=prior, include_ir_signatures=True)
        actual = subject_records(log, selected)
        q.require(q.encoded(actual) == q.encoded(report["declarations"]),
                  "instance declarations changed during full closure replay")
        prior = closure["imports"]
    bundle = folder / "receiving/bundle"
    source = report["source"]
    environment = _environment(data["source"], toolchain=source["toolchain"], closure=closure["imports_sha256"],
        executable=source["compiler_executable_sha256"], verifier=_hash_file(Path(receiving.__file__)),
        registry=q.digest({"profile": selected.profile, "modules": RECEIVING_SCOPES[key.split(":", 1)[0]]}),
        resources=q.digest({"enforcement": receiving.ENFORCEMENT, "aggregate": False}))
    return q.authority.Observation(mode="receiving_lean", goal=selected.source, subject=selected.descriptor,
        result=q.encoded(report["declarations"]), evidence=_instance_evidence(folder, {"instance": report, "closure": closure,
              "fresh_source_compilations": compiled["fresh_source_compilations"]}),
        log=(bundle / "audit.log").read_bytes(), succeeded=True, environment=environment,
        used={}, lean=report["declarations"][0]), None


def _checker_entry(path):
    """Fixed subprocess entry point; no plan field is Python code or argv."""
    from permansson_app.single_worker import single_worker
    from permansson_app.strict_json import strict_loads
    import base64
    single_worker()
    data = strict_loads(Path(path).read_bytes(), max_bytes=MAX_PLAN_BYTES)
    _exact(data, {"profile", "request", "candidate"}, "independent check input")
    q.require(data["profile"] in set(NATIVE_PROFILES.values()), "unknown independent native profile")
    request = base64.b64decode(data["request"], validate=True)
    candidate = base64.b64decode(data["candidate"], validate=True)
    q.require(len(request) <= MAX_INPUT_BYTES and len(candidate) <= MAX_INPUT_BYTES,
              "independent checker input exceeds byte limit")
    from permansson_app.federation.registered_pipeline_v2 import check_pipeline_candidate
    checked = check_pipeline_candidate(data["profile"], request, candidate)
    result = checked if type(checked) is bytes else q.encoded(checked)
    q.require(0 < len(result) <= MAX_INPUT_BYTES, "independent checker result exceeds byte limit")
    sys.stdout.buffer.write(result)


def _independent_observation(frozen, key, job, folder, native_runs):
    import base64
    from permansson_app.single_worker import bounded_worker
    from permansson_app.budget import limits_from_env
    native_key = job["native_role"]
    q.require(native_key in native_runs, "same-attempt native execution did not succeed")
    native = native_runs[native_key]
    from permansson_app.federation.registered_pipeline_v2 import PipelineRun
    q.require(type(native) is PipelineRun, "independent check requires an actual registered pipeline run")
    identifier = key.split(":", 1)[0]
    if identifier == "conditional-v2":
        return _conditional_reference_observation(frozen, key, native), None
    q.require(type(native.candidate) is bytes and type(native.request) is bytes,
              "native execution did not retain original input and mathematical candidate")
    payload = {"profile": NATIVE_PROFILES[identifier],
               "request": base64.b64encode(native.request).decode("ascii"),
               "candidate": base64.b64encode(native.candidate).decode("ascii")}
    request = folder / "checker-input.json"; request.write_bytes(q.encoded(payload))
    # Parent-death protection is installed before importing the checked module.
    launcher = ("import os,sys,ctypes;libc=ctypes.CDLL(None);"
        "os._exit(125) if libc.prctl(1,9,0,0,0) or os.getppid()!=int(sys.argv[3]) else None;"
        "sys.path.insert(0,sys.argv[1]);"
        "from verification.research.xcomp.operational_v2 import _checker_entry;_checker_entry(sys.argv[2])")
    command = [sys.executable, "-I", "-S", "-B", "-c", launcher, str(frozen.root), str(request), str(os.getpid())]
    limits = limits_from_env()
    result_path = folder / "checker-result.json"
    with result_path.open("xb+") as stream:
        code, metrics = bounded_worker(command, limits, stream)
    q.require(code == 0, "independent receiver checker failed")
    result = result_path.read_bytes()
    q.require(0 < len(result) <= MAX_INPUT_BYTES, "independent result byte limit exceeded")
    source = frozen.data()["source"]
    environment = _environment(source, toolchain="CPython " + sys.version.split()[0],
        closure=source["working_bytes_sha256"], executable=_hash_file(Path(sys.executable).resolve()),
        verifier=_hash_file(Path(__file__)), registry=q.digest(NATIVE_PROFILES),
        resources=q.digest({"limits": vars(limits), "enforcement": "single_worker_no_fork"}))
    evidence = q.encoded({"request_sha256": q.digest(native.request), "candidate_sha256": q.digest(native.candidate),
                         "native_role": native_key, "fresh_independent_checker": True, "metrics": metrics})
    return q.authority.Observation(mode="native_numeric", goal=native.goal, subject=native.subject,
        result=result, evidence=evidence, log=q.encoded({"exit": code, "metrics": metrics}), succeeded=True,
        environment=environment, used={}), None


def _conditional_reference_observation(frozen, key, native):
    """Bind the actual separate reference program retained by the same run.

    The E2 reference program remains identified as E2 source. The receiving
    adapter checks its exact report against the same observed native proof,
    goal, policy and used premises; it does not rerun an ad hoc local surrogate
    or claim that this receipt comparison proved an unconditional theorem.
    """
    from permansson_app.federation.registered_pipeline_v2 import check_conditional_reference
    q.require(native.mode == "native_conditional" and type(native.reference_execution) is dict,
              "conditional role lacks its actual separate reference execution")
    execution = native.reference_execution
    q.require(execution.get("mode") == "SEPARATE_REFERENCE_PROGRAM" and
              execution.get("result_sha256") == q.digest(native.reference), "conditional reference bytes were not observed")
    result = check_conditional_reference(native.evidence, native.goal, native.native_policy,
                                         native.result, native.reference)
    source = frozen.data()["source"]
    closure = {"receiver_source_sha256": source["working_bytes_sha256"],
               "reference_runtime_sha256": execution["closure_sha256"],
               "reference_script_sha256": execution["script_sha256"]}
    environment = _environment(source, toolchain=native.environment["toolchain"], closure=q.digest(closure),
        executable=execution["executable_sha256"], verifier=execution["script_sha256"],
        registry=native.environment["rule_registry_sha256"], resources=native.environment["resource_profile_sha256"])
    evidence = q.encoded({"scope": "ACTUAL_SEPARATE_CONDITIONAL_REFERENCE_WITH_RECEIVER_BINDING",
                         "native_role": key.split(":", 1)[0] + ":native",
                         "reference_source": {k: native.environment[k] for k in ("repository", "commit", "tree")},
                         "reference_execution": execution, "receiver_closure": closure,
                         "receiver_binder_sha256": _hash_file(Path(__file__)),
                         "conditional_mode_preserved": True, "premise_discharge_claimed": False})
    return q.authority.Observation(mode="native_numeric", goal=native.goal, subject=native.subject,
        result=result, evidence=evidence, log=native.log, succeeded=True, environment=environment, used={})


def _candidate_observation(frozen, key, job, folder, plan):
    from permansson_app.successor_candidate_v2 import run
    inputs = plan.input_map(); raw = inputs[key + ":request"][1]
    from permansson_app.strict_json import strict_loads
    request = strict_loads(raw, max_bytes=MAX_INPUT_BYTES)
    q.require(request.get("profile") in {"ct_uniformization", "r7_clock_margin"}
              and request.get("mode") == "interval_numeric", "interval tuple requires its numeric CT request")
    path = folder / "request.json"; path.write_bytes(raw)
    output = folder / "candidate-result.json"
    observed = run(path, output)
    result = output.read_bytes()
    source = frozen.data()["source"]
    environment = _environment(source, toolchain="CPython " + sys.version.split()[0],
        closure=source["working_bytes_sha256"], executable=_hash_file(Path(sys.executable).resolve()),
        verifier=_hash_file(frozen.root / "apps/permansson/application-successor/src/permansson_app/successor_candidate_v2.py"),
        registry=_hash_file(frozen.root / "apps/permansson/application-successor/src/permansson_app/candidate_registry_v2.py"),
        resources=q.digest({"limits": observed["configured_limits"], "enforcement": observed["enforcement"]}))
    return q.authority.Observation(mode="native_numeric", goal=raw,
        subject=q.encoded({"profile": request["profile"], "subject": request["subject"]}),
        result=result, evidence=q.encoded(observed), log=q.encoded(observed), succeeded=True,
        environment=environment, used={}), None


def execute_plan(frozen, plan, output, *, prepare=False):
    """Execute configured jobs and return only live, bound receiver observations.

    A failed or unavailable adapter remains a recorded failed job. Independent
    jobs cannot consume a previous run's candidate. All output stays detached
    from the source; reports carry no release or independent-review decision.
    """
    q.require(type(frozen) is q.FrozenSelection and type(plan) is OperationalPlan,
              "frozen receiver and operational plan required")
    output = Path(output).absolute()
    q.require(not output.exists() and not output.is_relative_to(frozen.root), "new detached execution directory required")
    output.mkdir(parents=True)
    check_inputs(plan)
    data = frozen.data(); jobs = plan.job_map()
    q.require(data.get("execution_plan") == plan_binding(plan), "execution plan differs from pre-run selection")
    q.require(q.source_snapshot(frozen.root) == data["source"] and not q.provider_sources_unchanged(data),
              "source changed before operational execution")
    evidence, prepared, observations, native_runs = {}, {}, {}, {}
    order = sorted(jobs, key=lambda key: (jobs[key]["adapter"] == "independent_native", key))
    for key in order:
        job = jobs[key]; folder = output / key.replace(":", "--"); folder.mkdir()
        try:
            check_inputs(plan)
            q.require(not q.provider_sources_unchanged(data), "provider source changed before execution")
            if job["adapter"] == "receiving_scope":
                observation, native = _scope_observation(frozen, key, job, folder)
            elif job["adapter"] == "source_replay":
                observation, native = _source_observation(frozen, key, job, folder)
            elif job["adapter"] == "native_pipeline":
                observation, native = _native_observation(frozen, key, job, folder, plan)
            elif job["adapter"] == "receiving_subject":
                observation, native = _subject_observation(frozen, key, job, folder, plan)
            elif job["adapter"] == "independent_native":
                observation, native = _independent_observation(frozen, key, job, folder, native_runs)
            else:
                observation, native = _candidate_observation(frozen, key, job, folder, plan)
            q.require(type(observation) is q.authority.Observation, "adapter returned no live observation")
            check_inputs(plan)
            q.require(q.source_snapshot(frozen.root) == data["source"] and not q.provider_sources_unchanged(data),
                      "source changed during operational execution")
            policy = _policy(key, observation) if prepare else data["policies"][key]
            identifier, role = key.split(":", 1)
            row = next(r for r in data["catalog"]["matrix"]["tuples"] if r["id"] == identifier)
            q._role_policy(row["evidence_roles"][role], policy,
                           data["catalog"]["matrix"]["selected_sources"], data["source"])
            receipt = q.authority.observed_receipt(policy, observation)
            if not prepare:
                bound = q.BoundEvidence(frozen.identity, key, policy, observation, receipt)
                q.bind_evidence(frozen, identifier, role, bound)
            for name, raw in (("goal.bin", observation.goal), ("subject.bin", observation.subject),
                              ("result.bin", observation.result), ("evidence.json", observation.evidence)):
                (folder / name).write_bytes(raw)
            if native is not None:
                (folder / "native-candidate.bin").write_bytes(native.candidate)
                if native.reference:
                    (folder / "native-reference.json").write_bytes(native.reference)
                if native.native_policy:
                    (folder / "native-policy.json").write_bytes(native.native_policy)
            (folder / "observation.log").write_bytes(observation.log)
            outcome = {"status": "PREPARATION_ONLY" if prepare else "OBSERVATION_BOUND",
                "adapter": job["adapter"], "receipt_sha256": q.digest(q.encoded(receipt)),
                "policy_sha256": q.digest(policy), "mode": observation.mode}
            # Keep failed writes out of qualification, policy preparation and
            # downstream native consumers. Publish the receipt last.
            pending = folder / "receipt.pending"
            pending.write_bytes(q.encoded(receipt) + b"\n")
            pending.rename(folder / "receipt.json")
            observations[key] = outcome
            if not prepare:
                evidence[key] = bound
            prepared[key] = policy
            if native is not None:
                native_runs[key] = native
        except Exception as error:
            observations[key] = {"status": "EXECUTION_FAILED", "adapter": job["adapter"],
                                 "error_type": type(error).__name__, "reason": str(error)}
            (folder / "failure.json").write_bytes(q.encoded(observations[key]) + b"\n")
    report = {"format": "Permansson.XComp.OperationalExecution.v2", "selection_sha256": frozen.identity,
              "plan_sha256": q.digest(plan.payload), "inputs": input_inventory(plan),
              "jobs": observations, "preparation_only": prepare,
              "release_authorized": False, "independent_acceptance": False,
              "hosted_run_authenticated": False}
    (output / "execution.json").write_bytes(q.encoded(report) + b"\n")
    if prepare:
        (output / "prepared_policies.json").write_bytes(q.encoded(prepared) + b"\n")
    return evidence, report
