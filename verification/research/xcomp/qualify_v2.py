"""Freeze, execute and stage the exact XCOMP candidate portfolio.

This operator runner records local observations. It has no provider-wire path
for constructing trusted ``Observation`` objects, no review/release switch and
no backend-admission switch. Unit controls and a receipt-shaped dictionary do
not establish native execution or a receiving Lean theorem. The optional
in-memory evidence API reuses the installed authority_v2 binding contract.
"""
from __future__ import annotations

import argparse
import ast
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import dataclass
from hashlib import sha256
import io
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import unittest
import uuid

ROOT = Path(__file__).resolve().parents[3]
APP = ROOT / "apps/permansson/application-successor"
for _path in (ROOT, APP / "src"):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

from permansson_app.federation import authority_v2 as authority
from permansson_app.federation.platform_contract_v2 import inspect_platform

DIRECTORY = ROOT / "research/post_v201/compatibility"
CATALOG_FILES = ("acceptance_matrix.v2.json", "fixture_manifest.v2.json",
                 "release_compatibility.v2.json")
EXPECTED_SLICES = tuple(f"XC-T{i:02}" for i in range(1, 11))
STAGES = tuple(f"S{i}" for i in range(7))
MODES = {"python-controls", "candidate"}
# Pin the reviewed assignment of all 73 controls and their reverse-consumer
# requirements, including the additional signed-Gram method. A catalogue change
# needs a matching review of the method map, independent of JSON order or prose.
CONTROL_MAP_SHA256 = "138700e255d8baa66e296c37f28db6426b88bef5d9be147e244d4c330fcfd786"

# Receiver-owned minimum execution contracts. A modified JSON catalogue cannot
# erase a native/Lean role, turn off containment, or relabel source use.
TUPLE_CONTRACTS = {
    "opica-historical": ("XC-T01", "source_lean", False, {"native": ("source_lean", "ZP", "S2"), "legacy_consumer": ("source_lean", "Z", "S3")}),
    "wire-v2": ("XC-T02", "data_only", False, {}),
    "count-law-v2": ("XC-T03", "receiving_lean", False, {"receiving": ("receiving_lean", "RECEIVER", "S3")}),
    "history-v2": ("XC-T04", "receiving_lean", False, {"receiving": ("receiving_lean", "RECEIVER", "S3")}),
    "identification-v2": ("XC-T05", "receiving_lean", False, {"receiving": ("receiving_lean", "RECEIVER", "S3")}),
    "lp-v2": ("XC-T06", "receiving_lean", True, {"native": ("native_closed", "E2", "S2"), "independent": ("native_numeric", "RECEIVER", "S3"), "receiving": ("receiving_lean", "RECEIVER", "S3")}),
    "conditional-v2": ("XC-T08", "native_conditional", True, {"native": ("native_conditional", "E2", "S2"), "independent": ("native_numeric", "RECEIVER", "S3"), "legacy_consumer": ("source_lean", "ZE", "S3")}),
    "exp-v2": ("XC-T09", "receiving_lean", True, {"native": ("native_numeric", "E2", "S2"), "independent": ("native_numeric", "RECEIVER", "S3"), "receiving": ("receiving_lean", "RECEIVER", "S3")}),
    "ct-interval-v2": ("XC-T10", "receiving_lean", True, {"receiving": ("receiving_lean", "RECEIVER", "S3"), "independent": ("native_numeric", "RECEIVER", "S3")}),
}
for _profile in ("i64", "i128", "i128-to-i64", "metered"):
    TUPLE_CONTRACTS["arithmetic-" + _profile] = (
        "XC-T07", "native_numeric", True,
        {"native": ("native_numeric", "E1" if _profile == "i64" else "E2", "S2"),
         "independent": ("native_numeric", "RECEIVER", "S3"), "legacy_consumer": ("source_lean", "ZE", "S3")})


def require(condition, message):
    if not condition:
        raise ValueError("XCOMP_V2: " + message)


def encoded(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False,
                      separators=(",", ":"), allow_nan=False).encode()


def digest(value):
    return sha256(value if type(value) is bytes else encoded(value)).hexdigest()


def _read_json(path):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "duplicate JSON key")
            out[key] = value
        return out
    return json.loads(path.read_bytes(), object_pairs_hook=pairs)


def _git(root, *args):
    # Do not let GIT_DIR, an inherited alternate object database or injected
    # command-line configuration turn a local source check into another repo.
    result = subprocess.run(["/usr/bin/git", "--no-replace-objects", "-c", "core.fsmonitor=false",
                            "-c", "core.hooksPath=" + os.devnull, "-c", "protocol.allow=never",
                            "-c", "gc.auto=0", "-C", str(root), *args], check=True,
                            capture_output=True, timeout=30,
                            env={"PATH": os.defpath, "LANG": "C.UTF-8", "GIT_NO_LAZY_FETCH": "1",
                                 "GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0",
                                 "GIT_OPTIONAL_LOCKS": "0", "GIT_CONFIG_NOSYSTEM": "1",
                                 "GIT_CONFIG_GLOBAL": os.devnull})
    return result.stdout


def _source_config(root):
    # Status can invoke clean filters even though it looks read-only. Check
    # the receiver/operator's local config before querying working-tree state.
    raw = _git(root, "config", "--local", "--no-includes", "--null", "--list")
    keys = [row.split(b"\n", 1)[0].lower() for row in raw.split(b"\0") if row]
    require(not any(key in {b"include.path", b"core.fsmonitor"} or key.startswith(b"includeif.")
                    or (key.startswith(b"filter.") and key.endswith((b".clean", b".smudge", b".process")))
                    for key in keys), "executable or included Git configuration is outside source freeze")


def _plain(root, relative):
    require(type(relative) is str and relative and "\\" not in relative,
            "noncanonical repository path")
    parts = relative.split("/")
    require(all(p not in ("", ".", "..") for p in parts) and not relative.startswith("/"),
            "noncanonical repository path")
    path = root
    for part in parts:
        path /= part
        require(not path.is_symlink(), "symbolic link in executable control path")
    require(path.is_file(), "missing ordinary source file: " + relative)
    return path


def _method_exists(root, path, test_id):
    module, cls, method = test_id.split(".")
    require(Path(path).stem == module and method.startswith("test_"), "wrong control method path")
    tree = ast.parse(_plain(root, path).read_text())
    require(any(isinstance(c, ast.ClassDef) and c.name == cls and
                any(isinstance(f, ast.FunctionDef) and f.name == method for f in c.body)
                for c in tree.body), "mandatory test method missing: " + test_id)


def load_catalog(root=ROOT):
    """Validate the immutable minimum controls against the original workorders."""
    root = Path(root).resolve()
    directory = root / "research/post_v201/compatibility"
    matrix, fixtures, release = [_read_json(directory / name) for name in CATALOG_FILES]
    require(matrix["format"] == "Permansson.XComp.AcceptanceMatrix.v2" and
            fixtures["format"] == "Permansson.XComp.FixtureManifest.v2" and
            release["format"] == "Permansson.XComp.ReleaseCompatibility.v2", "catalog format")
    require(matrix["active"] is False and release["active"] is False and
            release["release_authorized"] is False and not release["admitted_tuples"] and
            release["production_registry_changes"] is False, "candidate cannot admit itself")
    original = _read_json(root / "research/post_v201/unified_integration/workorders.v2.json")
    slices = original["xcomp_original_qualification_slices"]
    require(tuple(s["id"] for s in slices) == EXPECTED_SLICES, "all ten original slices required")
    require(matrix["stage_order"] == original["xcomp_qualification_stage_order"] and
            tuple(s["id"] for s in matrix["stage_order"]) == STAGES, "stages changed")
    rows = matrix["tuples"]
    ids = [r["id"] for r in rows]
    require(len(ids) == len(set(ids)) == 13 and release["tuple_ids"] == ids,
            "exact thirteen selected tuples required")
    require(set(ids) == set(TUPLE_CONTRACTS), "selected tuple identity changed")
    require({r["slice"] for r in rows} == set(EXPECTED_SLICES) and
            release["planned_slice_ids"] == list(EXPECTED_SLICES), "slice removed")
    controls = {c["id"]: c for c in fixtures["controls"]}
    require(len(controls) == len(fixtures["controls"]), "duplicate control id")
    for control in controls.values():
        require(control["kind"] in ("python", "receiving_lean"), "unknown control execution kind")
        _method_exists(root, control["path"], control["test_id"])
    for row in rows:
        sid, mode, aggregate, minimum_roles = TUPLE_CONTRACTS[row["id"]]
        require(row["slice"] == sid and row["mode"] == mode and
                row["aggregate_runtime_required"] is aggregate, "tuple mode or containment obligation changed")
        require({name: (role["mode"], role["source_role"], role["stage"])
                 for name, role in row["evidence_roles"].items()} == minimum_roles,
                "native, independent or receiving evidence role removed or changed")
        references_only = sid in ("XC-T03", "XC-T04", "XC-T05")
        require((row["source_use"] == "INDEPENDENT_RECEIVING_MATHEMATICS_SOURCE_REFERENCES_ONLY") is references_only,
                "native source execution relabelled reference-only")
        spec = next(s for s in slices if s["id"] == row["slice"])
        require(row["depends_on_slices"] == spec["depends_on_slices"], "slice dependency changed")
        require(set(spec["minimum_planned_controls"]) <= set(row["mandatory_controls"]),
                "an original mandatory control was removed")
        selected = {c for c in controls if c.startswith(row["slice"] + ":")}
        require(set(row["mandatory_controls"]) == selected and
                len(row["mandatory_controls"]) == len(selected), "mandatory inventory narrowed")
        require(row["release_authorized"] is False and row["source_redistribution_selected"] is False,
                "unreviewed activation or source redistribution")
        for role in row["source_roles"]:
            pin = matrix["selected_sources"][role]
            require(re.fullmatch(r"[0-9a-f]{40}", pin["commit"]) and
                    re.fullmatch(r"[0-9a-f]{40}", pin["tree"]), "invalid exact source pin")
        for role in row["evidence_roles"].values():
            require(role["mode"] in authority.EXECUTION_MODES and role["stage"] in ("S2", "S3") and
                    role["source_role"] in {"RECEIVER", *row["source_roles"]}, "invalid evidence role")
    # Historical roles are checked against the unchanged source census, not main.
    historical = _read_json(directory / "source_inventory.v1.json")["snapshots"]
    for role in ("Z", "ZP", "ZE", "ZG", "E1", "E2", "F"):
        require(matrix["selected_sources"][role] ==
                {k: historical[role][k] for k in ("repository", "commit", "tree")},
                "historical source role repinned: " + role)
    for consumer in fixtures["reverse_consumers"]:
        require(set(consumer["slices"]) <= set(EXPECTED_SLICES), "unknown reverse consumer slice")
        require(set(consumer.get("required_control_ids", [])) <= set(controls), "reverse control missing")
        for name in consumer.get("required_test_ids", []):
            _method_exists(root, "verification/research/" + name.split(".")[0] + ".py", name)
    require({c["id"] for c in fixtures["reverse_consumers"]} ==
            {"zeta-opica-legacy", "zeta-signed-gram-legacy"}, "historical reverse consumer removed")
    # _required_tests deduplicates methods shared by several tuples. Check the
    # mapping before that step so aliasing or dropping a method cannot go unseen.
    assignments = {
        "controls": sorted((c["id"], c["test_id"], c["path"], c["kind"]) for c in controls.values()),
        "reverse": sorted((c["id"], sorted(c.get("required_control_ids", [])),
                           sorted(c.get("required_test_ids", []))) for c in fixtures["reverse_consumers"]),
    }
    require(digest(assignments) == CONTROL_MAP_SHA256, "mandatory control assignment changed")
    for consumer in fixtures["reverse_consumers"]:
        require(consumer["native_evidence_role"] == "legacy_consumer", "reverse execution obligation changed")
        require(consumer["slices"] == (["XC-T01"] if consumer["id"] == "zeta-opica-legacy" else ["XC-T07", "XC-T08"]),
                "historical reverse scope narrowed")
        # A replay requires both the historical source and its host, even
        # when the numeric producer is a different generation (E1 i64).
        roles = {"ZP", "Z"} if consumer["id"] == "zeta-opica-legacy" else {"ZE", "E2"}
        keys = {"source:" + role for role in roles}
        require(keys <= set(consumer["dependency_keys"]), "reverse replay source dependency removed")
        for row in rows:
            if row["slice"] in consumer["slices"]:
                require(roles <= set(row["source_roles"]) and keys <= set(row["dependency_keys"]),
                        "reverse replay source or invalidation dependency missing: " + row["id"])
    _closure(rows, ids)  # also rejects cycles
    return {"matrix": matrix, "fixtures": fixtures, "release": release}


def _closure(rows, selected):
    by_id = {r["id"]: r for r in rows}
    require(set(selected) <= set(by_id) and len(selected) == len(set(selected)) and selected,
            "unknown, duplicate or empty tuple selection")
    done, visiting = set(), set()
    def visit(identifier):
        require(identifier not in visiting, "tuple dependency cycle")
        if identifier in done:
            return
        visiting.add(identifier)
        for dependency in by_id[identifier]["depends_on_slices"]:
            targets = [r["id"] for r in rows if r["slice"] == dependency]
            require(targets, "unknown dependent slice")
            for target in targets:
                visit(target)
        visiting.remove(identifier)
        done.add(identifier)
    for identifier in selected:
        visit(identifier)
    return [r["id"] for r in rows if r["id"] in done]


def source_snapshot(root=ROOT):
    """Bind actual working bytes, index and locks, including untracked source."""
    root = Path(root).resolve()
    _source_config(root)
    head = _git(root, "rev-parse", "HEAD").decode().strip()
    tree = _git(root, "rev-parse", "HEAD^{tree}").decode().strip()
    status = _git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    flags = _git(root, "ls-files", "-v", "-z").split(b"\0")
    hidden = [line[2:].decode() for line in flags if line and
              (line[:1] == b"S" or line[:1].islower())]
    names = set(_git(root, "ls-files", "-z", "--cached", "--others", "--exclude-standard").split(b"\0"))
    contents = []
    for name in sorted(names - {b""}):
        path = root / os.fsdecode(name)
        if path.is_symlink():
            contents.append([os.fsdecode(name), "symlink", digest(os.fsencode(os.readlink(path)))])
        elif path.is_file():
            contents.append([os.fsdecode(name), "file", digest(path.read_bytes())])
        else:
            contents.append([os.fsdecode(name), "missing", None])
    locks = {}
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.lean",
                 "apps/permansson/application-successor/pyproject.toml"):
        path = root / name
        if path.is_file():
            locks[name] = digest(path.read_bytes())
    return {"repository": authority.RECEIVER, "commit": head, "tree": tree,
            "working_bytes_sha256": digest(contents), "index_sha256": digest(_git(root, "ls-files", "--stage", "-z")),
            "status_sha256": digest(status), "clean": not status and not hidden,
            "hidden_index_paths": hidden, "locks": locks}


@dataclass(frozen=True)
class FrozenSelection:
    """Receiver-owned pre-run selection; serialized reports cannot recreate it."""
    payload: bytes
    root: Path

    @property
    def identity(self):
        return digest(self.payload)

    def data(self):
        return json.loads(self.payload)


@dataclass(frozen=True)
class BoundEvidence:
    """Only a trusted receiver execution path may supply the observation."""
    selection_sha256: str
    role_key: str
    policy: dict
    observation: authority.Observation
    receipt: dict


@dataclass(frozen=True)
class ControlRun:
    selection_sha256: str
    records: tuple[dict, ...]
    log: bytes
    source_unchanged: bool


def provider_snapshot(location, pin):
    """Observe an exact clean checkout, not merely an available commit object.

    The selected commit and tree authenticate source content. This does not
    authenticate an account, confer redistribution rights or admit execution.
    The full blob comparison also rejects clean-looking index/filter tricks.
    """
    from verification.research.unified_integration_qualification import source_inventory
    root = Path(location).resolve(strict=True)
    require(root.is_dir(), "provider source root is unavailable")
    _source_config(root)
    require(_git(root, "rev-parse", "HEAD").decode().strip() == pin["commit"] and
            _git(root, "rev-parse", "HEAD^{tree}").decode().strip() == pin["tree"],
            "provider checkout differs from selected commit/tree")
    require(not _git(root, "status", "--porcelain=v1", "--untracked-files=all"),
            "provider checkout is not clean")
    require(all(line.startswith(b"H ") for line in _git(root, "ls-files", "-v", "-z").split(b"\0") if line),
            "provider checkout has hidden index entries")
    inventory = source_inventory(root, pin["commit"])
    return {**pin, "root": str(root), "status": "EXACT_GIT_COMMIT_TREE_OBSERVED",
            "tracked_source_sha256": digest(inventory)}


def provider_sources_unchanged(data):
    """Re-observe supplied sources before consuming any execution evidence."""
    from verification.integrity.reports import HardeningError
    changed = []
    for role, expected in data["provider_sources"].items():
        try:
            current = provider_snapshot(expected["root"], data["catalog"]["matrix"]["selected_sources"][role])
            if current != expected:
                changed.append(role)
        except (ValueError, KeyError, OSError, subprocess.SubprocessError, HardeningError):
            changed.append(role)
    return changed


def freeze(root=ROOT, *, tuples=None, mode="python-controls", policies=None, provider_roots=None,
           execution_plan=None):
    root = Path(root).resolve()
    require(mode in MODES, "unknown execution mode")
    catalog = load_catalog(root)
    selected = _closure(catalog["matrix"]["tuples"], tuples or catalog["release"]["tuple_ids"])
    source = source_snapshot(root)
    require(not source["hidden_index_paths"], "hidden index flags prevent a source freeze")
    committed_source_sha256 = None
    if mode == "candidate":
        require(source["clean"], "candidate execution requires an exact clean committed receiver")
        from verification.research.unified_integration_qualification import source_inventory
        committed_source_sha256 = digest(source_inventory(root, source["commit"]))
    policies = {} if policies is None else policies
    require(type(policies) is dict, "receiver policies must be a role inventory")
    rows = {r["id"]: r for r in catalog["matrix"]["tuples"]}
    allowed = {identifier + ":" + role for identifier in selected for role in rows[identifier]["evidence_roles"]}
    require(set(policies) <= allowed, "policy for an unselected evidence role")
    checked = {key: authority.validate_policy(value) for key, value in policies.items()}
    for key, policy in checked.items():
        identifier, role = key.split(":", 1)
        _role_policy(rows[identifier]["evidence_roles"][role], policy,
                     catalog["matrix"]["selected_sources"], source)
    observations = {}
    provider_roots = provider_roots or {}
    require(set(provider_roots) <= set(catalog["matrix"]["selected_sources"]), "unknown provider source role")
    for role, location in provider_roots.items():
        pin = catalog["matrix"]["selected_sources"][role]
        observations[role] = provider_snapshot(location, pin)
    payload = {"format": "Permansson.XComp.FrozenSelection.v2", "attempt_id": uuid.uuid4().hex,
               "mode": mode, "selected_tuples": selected, "source": source,
               "catalog": catalog, "policies": checked, "provider_sources": observations,
               "canonical_receiver_source_sha256": committed_source_sha256,
               "platform": {"system": platform.system(), "architecture": platform.machine(),
                            "implementation": platform.python_implementation(),
                            "python": f"{sys.version_info.major}.{sys.version_info.minor}"}}
    if execution_plan is not None:
        require(type(execution_plan) is dict and
                set(execution_plan) == {"plan_sha256", "resolved_jobs_sha256", "inputs"},
                "invalid frozen execution plan binding")
        payload["execution_plan"] = execution_plan
    from .backend_review_v2 import snapshot
    payload["candidate_backend_review"] = snapshot(payload)
    return FrozenSelection(encoded(payload), root)


def _role_policy(role, policy, sources, receiver):
    require(policy["mode"] == role["mode"], "numeric/native evidence cannot satisfy a different mode")
    pin = receiver if role["source_role"] == "RECEIVER" else sources[role["source_role"]]
    require(all(policy["environment"][key] == pin[key] for key in ("repository", "commit", "tree")),
            "evidence source/receiver pin differs from the selected exact tuple")


def bind_evidence(frozen, identifier, role_name, evidence):
    require(type(frozen) is FrozenSelection and type(evidence) is BoundEvidence,
            "trusted frozen selection and in-memory evidence required")
    require(evidence.selection_sha256 == frozen.identity, "stale evidence from another frozen selection")
    data = frozen.data()
    require(identifier in data["selected_tuples"], "unselected evidence tuple")
    row = next(r for r in data["catalog"]["matrix"]["tuples"] if r["id"] == identifier)
    require(role_name in row["evidence_roles"], "unknown evidence role")
    key = identifier + ":" + role_name
    require(evidence.role_key == key, "evidence belongs to another tuple role")
    require(key in data["policies"] and encoded(evidence.policy) == encoded(data["policies"][key]),
            "expected goal, semantic/native result, premise, source or policy changed after freeze")
    _role_policy(row["evidence_roles"][role_name], evidence.policy,
                 data["catalog"]["matrix"]["selected_sources"], data["source"])
    return authority.bind_receipt(evidence.policy, evidence.observation, evidence.receipt)


def _required_tests(data):
    rows = [r for r in data["catalog"]["matrix"]["tuples"] if r["id"] in data["selected_tuples"]]
    mandatory = {c for row in rows for c in row["mandatory_controls"]}
    tests = {}
    for control in data["catalog"]["fixtures"]["controls"]:
        if control["id"] in mandatory:
            tests[control["test_id"]] = {key: control[key] for key in ("path", "kind")}
    slices = {r["slice"] for r in rows}
    for consumer in data["catalog"]["fixtures"]["reverse_consumers"]:
        if slices.intersection(consumer["slices"]):
            for name in consumer.get("required_test_ids", []):
                tests[name] = {"path": "verification/research/" + name.split(".")[0] + ".py", "kind": "python"}
    return dict(sorted(tests.items()))


class _Result(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.outcomes = {}

    def addSuccess(self, test):
        super().addSuccess(test)
        self.outcomes.setdefault(test.id(), "PASS")

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self.outcomes[test.id()] = "FAIL"

    def addError(self, test, err):
        super().addError(test, err)
        self.outcomes[test.id()] = "ERROR"

    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self.outcomes[test.id()] = "SKIP"

    def addExpectedFailure(self, test, err):
        super().addExpectedFailure(test, err)
        self.outcomes[test.id()] = "EXPECTED_FAILURE"

    def addUnexpectedSuccess(self, test):
        super().addUnexpectedSuccess(test)
        self.outcomes[test.id()] = "UNEXPECTED_SUCCESS"

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        if err is not None:
            self.outcomes[test.id()] = "FAIL"


def _load_exact_control(name):
    """Refuse unittest's synthetic _FailedTest and any substituted test ID."""
    loader = unittest.TestLoader()
    loaded = loader.loadTestsFromName(name)
    require(not loader.errors, "mandatory control load failed: " + name + "\n" + "\n".join(loader.errors))
    def flatten(suite):
        for item in suite:
            if isinstance(item, unittest.TestSuite):
                yield from flatten(item)
            else:
                yield item
    methods = list(flatten(loaded))
    require(len(methods) == 1 and isinstance(methods[0], unittest.TestCase)
            and type(methods[0]).__name__ != "_FailedTest" and methods[0].id() == name,
            "mandatory method not uniquely discovered: " + name)
    return methods[0]


def execute_controls(frozen):
    """Run every frozen method once; skips and unexpected successes cannot pass."""
    require(type(frozen) is FrozenSelection, "pre-run freeze required")
    data = frozen.data()
    require(source_snapshot(frozen.root) == data["source"], "source changed before controls started")
    tests = _required_tests(data)
    for path in (frozen.root, frozen.root / "verification/research",
                 frozen.root / "apps/permansson/application-successor/tests",
                 frozen.root / "apps/permansson/application-successor/src"):
        if str(path) not in sys.path:
            sys.path.insert(0, str(path))
    suite, omitted = unittest.TestSuite(), []
    log = io.StringIO()
    with redirect_stdout(log), redirect_stderr(log):
        for name, spec in tests.items():
            _method_exists(frozen.root, spec["path"], name)
            if data["mode"] == "python-controls" and spec["kind"] == "receiving_lean":
                omitted.append({"test_id": name, "status": "NOT_EXECUTED", "reason": "LEAN_NOT_SELECTED_IN_CONTROLS_MODE"})
                continue
            module_name = name.split(".")[0]
            expected_path = _plain(frozen.root, spec["path"]).resolve()
            if module_name in sys.modules:
                actual_path = getattr(sys.modules[module_name], "__file__", None)
            else:
                module_spec = importlib.util.find_spec(module_name)
                actual_path = module_spec.origin if module_spec is not None else None
            require(actual_path is not None and Path(actual_path).resolve() == expected_path,
                    "shadow or ambient control module: " + module_name)
            suite.addTest(_load_exact_control(name))
        result = unittest.TextTestRunner(stream=log, verbosity=2, resultclass=_Result).run(suite)
    records = [{"test_id": name, "status": result.outcomes.get(name, "MISSING")}
               for name in tests if name not in {r["test_id"] for r in omitted}] + omitted
    require(set(result.outcomes) <= set(tests), "discovered methods differ from frozen test inventory")
    return ControlRun(frozen.identity, tuple(sorted(records, key=lambda x: x["test_id"])),
                      log.getvalue().encode(), source_snapshot(frozen.root) == data["source"])


def invalidate(catalog, changed_keys):
    """Invalidate direct, transitive and reverse consumers; unknown impact is broad."""
    require(type(changed_keys) in (list, tuple, set) and
            all(type(k) is str for k in changed_keys), "invalid changed identity list")
    rows = catalog["matrix"]["tuples"]
    consumers = catalog["fixtures"]["reverse_consumers"]
    known = {key for row in rows for key in row["dependency_keys"]} | {
        key for consumer in consumers for key in consumer["dependency_keys"]}
    unknown = set(changed_keys) - known
    affected = {r["id"] for r in rows if unknown or set(changed_keys).intersection(r["dependency_keys"])}
    while True:
        slices = {r["slice"] for r in rows if r["id"] in affected}
        expanded = affected | {r["id"] for r in rows if slices.intersection(r["depends_on_slices"])}
        if expanded == affected:
            break
        affected = expanded
    reverse = [c["id"] for c in consumers if unknown or slices.intersection(c["slices"]) or
               set(changed_keys).intersection(c["dependency_keys"])]
    return {"changed_keys": sorted(set(changed_keys)), "unknown_keys": sorted(unknown),
            "invalidated_tuples": [r["id"] for r in rows if r["id"] in affected],
            "required_reverse_consumers": reverse, "reusable_previous_success": False if affected else None}


def qualify(frozen, controls, *, evidence=None):
    """Stage exact observations; reports never mint activation or release authority."""
    require(type(frozen) is FrozenSelection and type(controls) is ControlRun,
            "actual frozen selection and control-run object required")
    require(controls.selection_sha256 == frozen.identity, "stale control run belongs to another frozen tuple")
    data = frozen.data()
    expected = _required_tests(data)
    require(len(controls.records) == len(expected) and
            {r["test_id"] for r in controls.records} == set(expected), "missing or duplicate mandatory control result")
    require(all(set(r) <= {"test_id", "status", "reason"} and r["status"] in
                {"PASS", "FAIL", "ERROR", "SKIP", "EXPECTED_FAILURE", "UNEXPECTED_SUCCESS", "MISSING", "NOT_EXECUTED"}
                for r in controls.records), "invalid control result")
    evidence = {} if evidence is None else evidence
    require(type(evidence) is dict and set(evidence) <= set(data["policies"]), "unfrozen evidence role")
    rows = [r for r in data["catalog"]["matrix"]["tuples"] if r["id"] in data["selected_tuples"]]
    methods = {c["id"]: c["test_id"] for c in data["catalog"]["fixtures"]["controls"]}
    outcomes = {r["test_id"]: r["status"] for r in controls.records}
    actual_platform = inspect_platform()
    from .backend_review_v2 import APPROVED, recheck
    reviewed_backend = recheck(data)
    unchanged = controls.source_unchanged and source_snapshot(frozen.root) == data["source"]
    changed_providers = provider_sources_unchanged(data)
    results = {}
    # Topological order, independent of display order.
    pending = rows.copy()
    while pending:
        ready = [row for row in pending if all(all(r["id"] in results for r in rows if r["slice"] == dep)
                                             for dep in row["depends_on_slices"])]
        require(ready, "dependency cycle in frozen catalogue")
        for row in ready:
            identifier = row["id"]
            blockers = {stage: [] for stage in STAGES}
            if data["mode"] != "candidate": blockers["S0"].append("CONTROLS_ONLY_NOT_CANDIDATE_QUALIFICATION")
            if not data["source"]["clean"]: blockers["S0"].append("RECEIVER_NOT_COMMITTED_CLEAN_SOURCE")
            if not unchanged: blockers["S0"].append("SOURCE_OR_POLICY_CHANGED_DURING_RUN")
            if data["platform"] not in data["catalog"]["matrix"]["platforms"]:
                blockers["S0"].append("PLATFORM_OUTSIDE_SELECTED_TUPLE")
            if row["source_use"] != "INDEPENDENT_RECEIVING_MATHEMATICS_SOURCE_REFERENCES_ONLY":
                for role in row["source_roles"]:
                    if role not in data["provider_sources"]:
                        blockers["S0"].append("EXACT_PROVIDER_SOURCE_NOT_OBSERVED:" + role)
                    elif role in changed_providers:
                        blockers["S0"].append("PROVIDER_SOURCE_CHANGED_DURING_RUN:" + role)
            for name in row["mandatory_controls"]:
                method = methods[name]
                if outcomes[method] != "PASS":
                    blockers["S2"].append("CONTROL_" + outcomes[method] + ":" + name)
            role_results = {}
            for name, role in row["evidence_roles"].items():
                key = identifier + ":" + name
                if key not in data["policies"]:
                    blockers["S1"].append("EXPECTED_GOAL_POLICY_NOT_FROZEN:" + name)
                if key not in evidence:
                    blockers[role["stage"]].append("EXECUTION_EVIDENCE_NOT_OBSERVED:" + name)
                    role_results[name] = {"status": "NOT_OBSERVED", "mode": role["mode"]}
                else:
                    try:
                        receipt = bind_evidence(frozen, identifier, name, evidence[key])
                    except (ValueError, TypeError, KeyError) as error:
                        blockers[role["stage"]].append("EVIDENCE_REJECTED:" + name)
                        role_results[name] = {"status": "REJECTED", "reason": str(error)}
                    except Exception as error:
                        # AppError is kept as a failed binding, never a successful stage.
                        from permansson_app.errors import AppError
                        if not isinstance(error, AppError): raise
                        blockers[role["stage"]].append("EVIDENCE_REJECTED:" + name)
                        role_results[name] = {"status": "REJECTED", "reason": str(error)}
                    else:
                        role_results[name] = {"status": "OBSERVATION_BOUND", "receipt": receipt}
            if row["aggregate_runtime_required"] and not (
                    reviewed_backend["status"] == APPROVED and identifier in reviewed_backend["tuples"]):
                blockers["S2"].append("AGGREGATE_KERNEL_BACKEND_NOT_QUALIFIED")
            for dependency in row["depends_on_slices"]:
                for upstream in rows:
                    if upstream["slice"] == dependency and results[upstream["id"]]["stages"]["S3"]["status"] != "PASS":
                        blockers["S3"].append("UPSTREAM_S3_NOT_QUALIFIED:" + upstream["id"])
            for consumer in data["catalog"]["fixtures"]["reverse_consumers"]:
                if row["slice"] in consumer["slices"]:
                    for method in consumer.get("required_test_ids", []):
                        if outcomes[method] != "PASS": blockers["S3"].append("REVERSE_CONTROL_NOT_PASSED:" + method)
                    native = identifier + ":" + consumer["native_evidence_role"]
                    if native not in evidence or role_results.get(consumer["native_evidence_role"], {}).get("status") != "OBSERVATION_BOUND":
                        blockers["S3"].append("REVERSE_NATIVE_REPLAY_NOT_OBSERVED:" + consumer["id"])
            blockers["S4"].append("SEPARATE_SCOPE_REVIEW_AND_ACTIVATION_DECISION_REQUIRED")
            blockers["S5"].append("GENUINE_MERGED_SOURCE_AND_INSTALLED_ARTIFACT_REPLAY_REQUIRED")
            blockers["S6"].append("SEPARATE_EXACT_SCOPE_RELEASE_DECISION_REQUIRED")
            stages = {}
            for i, stage in enumerate(STAGES):
                if i and stages[STAGES[i - 1]]["status"] != "PASS":
                    blockers[stage].append("PREREQUISITE_NOT_QUALIFIED:" + STAGES[i - 1])
                stages[stage] = {"status": "BLOCKED" if blockers[stage] else "PASS", "blockers": blockers[stage]}
            results[identifier] = {"slice": row["slice"], "mode": row["mode"], "stages": stages,
                                   "evidence_roles": role_results, "candidate_S3_qualified": stages["S3"]["status"] == "PASS",
                                   "release_authorized": False}
            pending.remove(row)
    selected_passed = (bool(results) and set(results) == set(data["selected_tuples"])
                       and all(r["candidate_S3_qualified"] for r in results.values()))
    return {"format": "Permansson.XComp.QualificationReport.v2", "selection_sha256": frozen.identity,
            "attempt_id": data["attempt_id"], "receiver": data["source"], "source_unchanged": unchanged,
            "selected_tuples": data["selected_tuples"], "mode": data["mode"],
            "control_results": list(controls.records), "control_log_sha256": digest(controls.log),
            "platform": actual_platform, "tuples": results,
            "candidate_backend_review": reviewed_backend,
            "changed_provider_sources": changed_providers,
            "selected_candidate_S3_qualified": selected_passed,
            "portfolio_candidate_S3_qualified": selected_passed and set(results) == set(TUPLE_CONTRACTS),
            "hosted_run_authenticated": False, "independent_acceptance": False, "release_authorized": False,
            "production_registry_changed": False}


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mode", choices=sorted(MODES), default="python-controls")
    cli.add_argument("--tuple", action="append", dest="tuples")
    cli.add_argument("--provider-root", action="append", default=[], metavar="ROLE=PATH",
                     help="explicit already provisioned exact clean provider checkout")
    cli.add_argument("--policies", type=Path, help="receiver-owned expected role policy JSON; not an observation file")
    cli.add_argument("--execution-plan", type=Path, help="fixed registered operational adapters and pinned local inputs")
    cli.add_argument("--prepare-policies", action="store_true",
                     help="perform a nonqualifying discovery pass; accepting replay is a subsequent invocation")
    cli.add_argument("--invalidate", action="append", default=[], metavar="DEPENDENCY_KEY",
                     help="also report exact forward/reverse invalidation for changed identities")
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args(argv)
    output = args.output.absolute()
    require(not output.exists() and not output.is_symlink() and not output.resolve().is_relative_to(ROOT.resolve()),
            "fresh evidence directory outside receiver source required")
    roots = {}
    for item in args.provider_root:
        require("=" in item, "provider root must have ROLE=PATH form")
        role, location = item.split("=", 1)
        require(role and location and role not in roots, "duplicate or empty provider root")
        roots[role] = Path(location)
        require(not output.resolve().is_relative_to(roots[role].resolve()), "evidence must be outside provider source")
    policies = None if args.policies is None else _read_json(args.policies)
    plan = binding = None
    if args.execution_plan is not None:
        from .operational_v2 import load_plan, plan_binding
        catalog = load_catalog()
        selected = _closure(catalog["matrix"]["tuples"], args.tuples or catalog["release"]["tuple_ids"])
        plan = load_plan(args.execution_plan, selected=selected, catalog=catalog)
        binding = plan_binding(plan)
    require(not args.prepare_policies or (plan is not None and args.policies is None),
            "policy discovery requires an execution plan and no accepting policies")
    require(plan is None or args.mode == "candidate", "operational execution requires clean candidate mode")
    if plan is not None and not args.prepare_policies:
        require(type(policies) is dict and set(plan.job_map()) <= set(policies),
                "every accepting job needs an independently frozen expected policy")
    frozen = freeze(tuples=args.tuples, mode=args.mode, policies=policies, provider_roots=roots,
                    execution_plan=binding)
    output.mkdir(parents=True)
    (output / "selection.json").write_bytes(frozen.payload + b"\n")
    evidence, operational = {}, None
    if args.prepare_policies:
        from .operational_v2 import execute_plan
        _, operational = execute_plan(frozen, plan, output / "preparation", prepare=True)
        print(json.dumps({"preparation": str(output / "preparation/execution.json"),
                          "policies": str(output / "preparation/prepared_policies.json"),
                          "candidate_qualified": False, "release_authorized": False}, sort_keys=True))
        return 0 if all(row["status"] == "PREPARATION_ONLY" for row in operational["jobs"].values()) else 2
    if plan is not None:
        from .operational_v2 import controls_environment
        with controls_environment(frozen, plan):
            run = execute_controls(frozen)
    else:
        run = execute_controls(frozen)
    (output / "controls.log").write_bytes(run.log)
    if plan is not None:
        from .operational_v2 import execute_plan
        evidence, operational = execute_plan(frozen, plan, output / "execution")
    report = qualify(frozen, run, evidence=evidence)
    if operational is not None:
        report["operational_execution"] = operational
    if args.invalidate:
        report["invalidation"] = invalidate(frozen.data()["catalog"], args.invalidate)
    (output / "report.json").write_bytes(encoded(report) + b"\n")
    print(json.dumps({"report": str(output / "report.json"), "tuples": len(report["tuples"]),
                      "controls_passed": sum(r["status"] == "PASS" for r in run.records),
                      "controls_not_passed": sum(r["status"] != "PASS" for r in run.records),
                      "selected_candidate_S3_qualified": report["selected_candidate_S3_qualified"],
                      "portfolio_candidate_S3_qualified": report["portfolio_candidate_S3_qualified"],
                      "release_authorized": False}, sort_keys=True))
    # A candidate run with green unit controls and missing native/Lean/runtime
    # evidence must be nonzero. Controls-only remains an explicitly narrower CLI.
    succeeded = (report["selected_candidate_S3_qualified"] if args.mode == "candidate" else
                 all(r["status"] == "PASS" for r in run.records))
    return 0 if succeeded else 2


if __name__ == "__main__":
    # Under python -m this file is executed as __main__. The adapter imports
    # the package module and requires that exact FrozenSelection class.
    # Construct and consume both the selection and evidence in that module.
    from verification.research.xcomp import qualify_v2 as driver
    raise SystemExit(driver.main())
