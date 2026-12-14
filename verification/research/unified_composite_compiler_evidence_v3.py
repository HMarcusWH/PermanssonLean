"""Detached compiler evidence for the additive composite qualification v3.

This verifies retained observations; it does not run Lean, reconstruct a lost
process, or replace a v2 verdict.  The compiler predicates from the v2
historical intake are retained and extended with the actual retained probe
logs, compile logs and source inventory.  Inputs are receiver-pinned bytes.
"""
from __future__ import annotations

from hashlib import sha256
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat

SHA = re.compile(r"[0-9a-f]{64}\Z")
OID = re.compile(r"[0-9a-f]{40}\Z")
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z")
OBJECT_SUFFIXES = {".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"}
SCOPE = "ADDED_OR_MODIFIED_MODULES_FRESHLY_COMPILED; OTHER_IMPORTS_PINNED_PRECOMPILED_DEPENDENCIES"
FORMAT = "Permansson.DetachedCompilerEvidence.v3"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False,
                      separators=(",", ":"), allow_nan=False).encode()


def digest(raw):
    return sha256(raw).hexdigest()


def parse(raw):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, "duplicate JSON key: " + key)
            value[key] = item
        return value
    def constant(value):
        raise ValueError("nonfinite JSON value: " + value)
    def finite_float(value):
        parsed = float(value)
        need(math.isfinite(parsed), "nonfinite JSON number: " + value)
        return parsed
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant, parse_float=finite_float)


def valid(value, pattern=SHA):
    return type(value) is str and pattern.fullmatch(value) is not None


def relative_name(name):
    need(type(name) is str and name and "\\" not in name and ":" not in name,
         "invalid evidence path")
    path = PurePosixPath(name)
    need(not path.is_absolute() and path.as_posix() == name
         and all(part not in ("", ".", "..") for part in name.split("/")),
         "evidence path escapes its root")
    return path


def read_regular(path, *, limit=128_000_000, allow_empty=False):
    path = Path(path).absolute()
    need(path.resolve(strict=True) == path, "linked evidence path")
    before = path.stat()
    need(stat.S_ISREG(before.st_mode) and (allow_empty or before.st_size > 0)
         and before.st_size <= limit, "ordinary bounded evidence file required")
    with path.open("rb") as handle:
        raw = handle.read(limit + 1)
    after = path.stat()
    stamp = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns)
    need(stamp(before) == stamp(after) and len(raw) == before.st_size,
         "evidence changed while being read")
    return raw


class EvidenceBundle:
    """A receiver-selected manifest, never a caller's unpinned PASS flag."""

    def __init__(self, root, manifest_sha256, manifest_name="MANIFEST.json"):
        self.root = Path(root).absolute()
        need(self.root == self.root.resolve(strict=True), "linked bundle root")
        relative_name(manifest_name)
        raw = read_regular(self.root / manifest_name)
        need(valid(manifest_sha256) and digest(raw) == manifest_sha256,
             "receiver manifest digest differs")
        self.manifest_sha256 = manifest_sha256
        self.manifest = parse(raw)
        need(type(self.manifest) is dict and type(self.manifest.get("files")) is dict
             and bool(self.manifest["files"]), "invalid evidence manifest")
        self.files = self.manifest["files"]
        self.read_pins = {manifest_name: manifest_sha256}
        for name, row in self.files.items():
            relative_name(name)
            need(type(row) is dict and set(row) == {"sha256", "bytes"}
                 and valid(row["sha256"]) and type(row["bytes"]) is int
                 and 0 <= row["bytes"] <= 128_000_000, "invalid manifest member")

    def read(self, name, pin=None, limit=128_000_000):
        relative_name(name)
        need(name in self.files, "required evidence is not receiver-pinned: " + name)
        row = self.files[name]
        need(pin is None or valid(pin) and pin == row["sha256"],
             "record and receiver manifest disagree: " + name)
        raw = read_regular(self.root / name, limit=limit, allow_empty=row["bytes"] == 0)
        need(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
             "evidence bytes differ: " + name)
        self.read_pins[name] = row["sha256"]
        return raw

    def json(self, name, pin=None, limit=128_000_000):
        return parse(self.read(name, pin, limit))


def _repository_api(q=None):
    if q is None:
        from verification.research import unified_integration_qualification as q
    return q


def verify_original_source(bundle, qualification_sha256, source, q=None):
    """Bind a genuine original report without imposing a new v2 verdict."""
    q = _repository_api(q)
    need(type(source) is dict and set(source) == {"commit", "tree"}
         and all(valid(v, OID) for v in source.values()), "invalid source identity")
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    run = bundle.json("run/qualification.json", qualification_sha256)
    need(run.get("format") == q.REPORT and run.get("source") == source
         and run.get("phase") in ("all", "lean", "tests")
         and run.get("authority") == q.AUTHORITY and run.get("release_complete") is False,
         "not an original v2 observation of the selected source")
    original = q.completion(run["observations"], run["external_gates"])
    need(run.get("local_complete") is original["local_complete"],
         "original v2 completion flag differs from its observations")
    frozen = q.verify_freeze(bundle.json("freeze/freeze.json", run["freeze_sha256"]), check_source=False)
    policy_raw = (q.AREA / "qualification_scope.v2.json").read_bytes()
    policy = parse(policy_raw)
    need(frozen["source"] == source and frozen["scope_sha256"] == digest(policy_raw)
         and frozen["test_methods"] == policy["test_methods"]
         and frozen["new_theorem_modules"] == policy["new_theorem_modules"]
         and frozen["sources"] == q.source_inventory(q.ROOT, source["commit"]),
         "source bytes or frozen selection differs")
    need(type(frozen.get("runtime")) is dict and frozen["runtime"].get("format") ==
         "Permansson.UnifiedReceivingRuntime.v2", "missing original runtime binding")
    return q, run, frozen, policy


def verify_detached_compiler(bundle, qualification_sha256, source, q=None):
    """Reconcile original successful build/kernel portions of a blocked run.

    The original method failure/timeout and false local_complete are preserved.
    No synthetic run/qualification.json or control_execution.v2.json is made.
    """
    q, run, frozen, policy = verify_original_source(bundle, qualification_sha256, source, q)
    need(run["phase"] in ("all", "lean"), "report did not execute the compiler phase")
    results = run["observations"]
    need(set(q.TARGETS) | {"kernel_types"} <= set(results), "missing compiler observations")
    for name in q.TARGETS:
        obs = results[name]
        need(obs.get("status") == "PASS" and type(obs.get("exit_code")) is int
             and obs["exit_code"] == 0, "missing successful build: " + name)
        bundle.read("run/" + name + ".log", obs["log_sha256"])
        need(obs.get("argv") == [frozen["runtime"]["lake"], "--no-cache", "--rehash",
                                   "--reconfigure", "build", name], "build command differs")
    modules = policy["new_theorem_modules"]
    kernel = results["kernel_types"]
    need(kernel.get("status") == "PASS" and type(kernel.get("declarations")) is int
         and kernel["declarations"] > 0 and type(kernel.get("import_trust_level")) is int
         and kernel["import_trust_level"] == 1 and type(frozen["import_trust_level"]) is int
         and frozen["import_trust_level"] == 1,
         "missing successful kernel observation")
    need(kernel.get("source_correspondence_scope") == frozen.get("source_correspondence_scope") == SCOPE,
         "source correspondence scope was expanded")
    rows = bundle.json("run/kernel_records.json", kernel["records_sha256"])
    precheck = bundle.json("freeze/kernel.precheck.json", frozen["kernel_precheck_sha256"])
    fingerprints = q.observed_kernel(modules, rows)
    need(fingerprints == kernel["fingerprints"] == frozen["kernel_fingerprints"]
         and fingerprints == q.observed_kernel(modules, precheck)
         and len(rows) == kernel["declarations"], "kernel declaration/type/axiom evidence differs")
    closure = frozen["compiled_closure"]
    closure_pin = digest(q.canonical(closure))
    need(type(closure) is dict and bool(closure)
         and closure_pin == frozen["compiled_closure_sha256"] == kernel["compiled_closure_sha256"],
         "compiled closure digest differs")
    need(bundle.json("run/kernel.replay/compiled_closure.json") == closure,
         "replay closure differs from frozen imports")
    need(set(kernel["fresh_source_compilations"]) == set(modules)
         and set(frozen["fresh_source_compilations"]) == set(modules),
         "fresh source compilation inventory differs")
    roots = frozen["runtime"]["roots"]
    for name, obj in closure.items():
        need(valid(name, MODULE) and type(obj) is dict and set(obj) == {"root", "path", "files"}
             and obj["root"] in roots and obj["path"] == name.replace(".", "/")
             and type(obj["files"]) is dict and ".olean" in obj["files"]
             and set(obj["files"]) <= OBJECT_SUFFIXES
             and all(valid(pin) for pin in obj["files"].values()), "invalid imported object identity")
    for module in modules:
        obj = closure[module]
        source_pin = q.digest(q.ROOT / (module.replace(".", "/") + ".lean"))
        for phase, commands in (("run/kernel.replay", kernel["fresh_source_compilations"]),
                                ("freeze/kernel.precheck", frozen["fresh_source_compilations"])):
            build = commands[module]
            need(type(build.get("exit_code")) is int and build["exit_code"] == 0
                 and obj["root"] == "fresh" and build["object_sha256"] == obj["files"][".olean"]
                 and build["source_sha256"] == source_pin and valid(build.get("argv_sha256")),
                 "fresh compilation differs: " + module)
            bundle.read(phase + "/" + module + ".compile.log", build["log_sha256"])
    api = q.historical_kernel_api()
    probe_groups = [modules] if len(modules) <= 16 else [modules[i:i+8] for i in range(0, len(modules), 8)]
    header = "import Lean\n" + "".join("import " + name + "\n" for name in modules)
    suffix = ('\nrun_cmd do\n  let env ← getEnv\n  IO.println ("' + q.IMPORT_PREFIX +
              '" ++ (toJson (env.header.moduleNames.map Name.toString)).compress)\n')
    for prefix, expected_rows in (("run/kernel.replay", rows), ("freeze/kernel.precheck", precheck)):
        need(bundle.read(prefix + "/version.log").decode("utf-8").strip() == frozen["runtime"]["compiler_banner"]
             and bundle.json(prefix + "/kernel_records.json") == expected_rows,
             "retained actual compiler version or internal kernel records differ")
        before_names = None
        for phase in ("discovery", "observed"):
            emitted = []
            for index, owners in enumerate(probe_groups):
                tag = "" if len(probe_groups) == 1 else f"_{index:02d}"
                owners_header = "import Lean\n" + "".join("import " + n + "\n" for n in owners)
                original_probe = api.probe(owners)
                need(original_probe.startswith(owners_header), "historical exporter header differs")
                expected_probe = (header + original_probe[len(owners_header):] + suffix).encode()
                need(bundle.read(prefix + "/KernelInventory" + tag + ".lean") == expected_probe,
                     "retained kernel probe differs from unchanged exporter")
                raw = bundle.read(prefix + "/" + phase + ".kernel" + tag + ".log")
                lines = raw.decode("utf-8").splitlines()
                names = [parse(line[len(q.IMPORT_PREFIX):]) for line in lines if line.startswith(q.IMPORT_PREFIX)]
                part = [parse(line[len(api.PREFIX):]) for line in lines if line.startswith(api.PREFIX)]
                need(len(names) == 1 and type(names[0]) is list
                     and len(names[0]) == len(set(names[0])) and set(names[0]) == set(closure),
                     "retained actual imported-module inventory differs")
                need(before_names is None or names[0] == before_names, "import order changed between probes")
                before_names = names[0]
                q.observed_kernel(owners, part)
                emitted.extend(part)
            need(emitted == expected_rows, "raw compiler log and retained declaration record differ")
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    return {
        "format": FORMAT, "status": "DETACHED_ORIGINAL_COMPILER_EVIDENCE_RECONCILED",
        "source": source, "manifest_sha256": bundle.manifest_sha256,
        "qualification_sha256": qualification_sha256, "freeze_sha256": run["freeze_sha256"],
        "runtime_sha256": digest(q.canonical(frozen["runtime"])),
        "original_runtime": frozen["runtime"], "declarations": len(rows),
        "fresh_modules": modules, "compiled_imports": len(closure), "compiled_closure_sha256": closure_pin,
        "import_trust_level": 1, "source_correspondence_scope": SCOPE,
        "retained_probe_passes": 4, "retained_successful_root_builds": list(q.TARGETS),
        "verified_input_sha256": dict(bundle.read_pins),
        "original_v2_verdict": {k: run[k] for k in ("format", "phase", "status", "local_complete", "release_complete")},
        "original_v2_observation_status": {k: v["status"] for k, v in results.items()},
        "compiler_executed_by_this_receiver": False, "process_cleanup_reconstructed": False,
        "local_provenance": "RECEIVER_PINNED_DETACHED_BYTES_NOT_HOSTED_ATTESTATION",
        "full_source_qualification_complete": False, "release_complete": False,
        "independent_acceptance": False, "production_qualified": False,
        "publication_authorized": False, "release_authorized": False,
    }


def verify_frozen_precheck(bundle, freeze_sha256, source, q=None):
    """Verify a new origin's actual freeze probes without inventing a run report.

    The producer is the unchanged q.freeze entry.  These are pre-execution
    observations, not a substitute for the separately verified complete root
    builds.  Each accepted method origin keeps its own full runtime identity.
    """
    q = _repository_api(q)
    frozen = q.verify_freeze(bundle.json("freeze.json", freeze_sha256), check_source=False)
    policy_raw = (q.AREA / "qualification_scope.v2.json").read_bytes()
    policy = parse(policy_raw)
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    need(frozen["source"] == source and frozen["scope_sha256"] == digest(policy_raw)
         and frozen["test_methods"] == policy["test_methods"]
         and frozen["new_theorem_modules"] == policy["new_theorem_modules"]
         and frozen["sources"] == q.source_inventory(q.ROOT, source["commit"]),
         "new frozen origin changes source or mandatory scope")
    runtime = frozen["runtime"]
    profile = parse((q.ROOT / "research/post_v201/compatibility/toolchain_matrix.v1.json").read_bytes())["profiles"]["opica"]
    need(runtime.get("format") == "Permansson.UnifiedReceivingRuntime.v2"
         and runtime["toolchain"] == profile["toolchain"]
         and runtime["binaries"] == profile["linux_x86_64_binaries"]
         and runtime["compiler_banner"] == profile["linux_x86_64_version"]
         and type(frozen["import_trust_level"]) is int and frozen["import_trust_level"] == 1
         and frozen["source_correspondence_scope"] == SCOPE,
         "frozen origin changes compiler or source correspondence policy")
    modules = frozen["new_theorem_modules"]
    records = bundle.json("kernel.precheck.json", frozen["kernel_precheck_sha256"])
    need(q.observed_kernel(modules, records) == frozen["kernel_fingerprints"],
         "new frozen actual types or transitive axioms differ")
    closure = frozen["compiled_closure"]
    need(digest(q.canonical(closure)) == frozen["compiled_closure_sha256"]
         and bundle.json("kernel.precheck/compiled_closure.json") == closure
         and set(frozen["fresh_source_compilations"]) == set(modules),
         "new frozen imported closure or fresh compilation inventory differs")
    for name, obj in closure.items():
        need(valid(name, MODULE) and type(obj) is dict and set(obj) == {"root", "path", "files"}
             and obj["root"] in runtime["roots"] and obj["path"] == name.replace(".", "/")
             and type(obj["files"]) is dict and ".olean" in obj["files"]
             and set(obj["files"]) <= OBJECT_SUFFIXES
             and all(valid(pin) for pin in obj["files"].values()), "invalid frozen imported object identity")
    for name, build in frozen["fresh_source_compilations"].items():
        obj = closure[name]
        need(type(build["exit_code"]) is int and build["exit_code"] == 0
             and obj["root"] == "fresh" and build["object_sha256"] == obj["files"][".olean"]
             and build["source_sha256"] == q.digest(q.ROOT / (name.replace(".", "/") + ".lean"))
             and valid(build["argv_sha256"]), "new frozen source compilation differs")
        bundle.read("kernel.precheck/" + name + ".compile.log", build["log_sha256"])
    api = q.historical_kernel_api()
    groups = [modules] if len(modules) <= 16 else [modules[i:i+8] for i in range(0, len(modules), 8)]
    header = "import Lean\n" + "".join("import " + name + "\n" for name in modules)
    suffix = ('\nrun_cmd do\n  let env ← getEnv\n  IO.println ("' + q.IMPORT_PREFIX +
              '" ++ (toJson (env.header.moduleNames.map Name.toString)).compress)\n')
    previous_names = None
    need(bundle.read("kernel.precheck/version.log").decode("utf-8").strip() == runtime["compiler_banner"]
         and bundle.json("kernel.precheck/kernel_records.json") == records,
         "new frozen actual compiler version or internal records differ")
    for phase in ("discovery", "observed"):
        emitted = []
        for index, owners in enumerate(groups):
            tag = "" if len(groups) == 1 else f"_{index:02d}"
            owners_header = "import Lean\n" + "".join("import " + n + "\n" for n in owners)
            probe = api.probe(owners)
            need(probe.startswith(owners_header), "historical exporter header differs")
            expected = (header + probe[len(owners_header):] + suffix).encode()
            need(bundle.read("kernel.precheck/KernelInventory" + tag + ".lean") == expected,
                 "new frozen probe source differs from unchanged exporter")
            lines = bundle.read("kernel.precheck/" + phase + ".kernel" + tag + ".log").decode("utf-8").splitlines()
            imports = [parse(line[len(q.IMPORT_PREFIX):]) for line in lines if line.startswith(q.IMPORT_PREFIX)]
            part = [parse(line[len(api.PREFIX):]) for line in lines if line.startswith(api.PREFIX)]
            need(len(imports) == 1 and type(imports[0]) is list
                 and len(imports[0]) == len(set(imports[0])) and set(imports[0]) == set(closure)
                 and (previous_names is None or imports[0] == previous_names), "new frozen import observation differs")
            previous_names = imports[0]
            q.observed_kernel(owners, part)
            emitted.extend(part)
        need(emitted == records, "new frozen raw compiler records differ")
    return frozen, {"format": "Permansson.FrozenOriginPrecheckEvidence.v3",
        "source": source, "freeze_sha256": freeze_sha256, "manifest_sha256": bundle.manifest_sha256,
        "runtime_sha256": digest(q.canonical(runtime)), "scope_sha256": frozen["scope_sha256"],
        "test_methods_sha256": digest(q.canonical(frozen["test_methods"])),
        "compiled_closure_sha256": frozen["compiled_closure_sha256"],
        "kernel_fingerprints": frozen["kernel_fingerprints"],
        "actual_declarations": len(records), "actual_imports": len(closure),
        "verified_input_sha256": dict(bundle.read_pins),
        "root_builds": "REQUIRES_SEPARATE_SAME_SOURCE_COMPLETE_COMPILER_EVIDENCE",
        "compiler_executed_by_this_receiver": False, "full_source_qualification_complete": False}
