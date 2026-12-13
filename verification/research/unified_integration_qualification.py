"""Freeze and execute the enlarged integration scope against exact Git objects.

Receipts live outside the checkout. A test run is an observation at its source,
not an independent mathematical decision, publication or production release.
The default execution records both Lean builds, kernel types and complete
application/research method inventories; missing external gates remain blocked.
"""
from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
AREA = ROOT / "research/post_v201/unified_integration"
BASE = "5d15113348be61000e2bf764a3eaf1fd88c10099"
AREAS = {"research": "verification/research", "application": "apps/permansson/application-successor/tests"}
TARGETS = ("PermanssonLean", "PermanssonResearch")
FORMAT = "Permansson.UnifiedQualificationFreeze.v2"
REPORT = "Permansson.UnifiedQualificationExecution.v2"
AUTHORITY = {"independent_acceptance": False, "release_authorized": False,
             "production_qualified": False, "publication_authorized": False}
EXTERNAL_GATES = ("historical_pr154", "historical_pr155", "installed_artifacts",
                  "interoperability", "aggregate_containment", "historical_case_review",
                  "hosted_required_checks", "merged_main_replay")
IMPORT_PREFIX = "UNIFIED_LOADED_MODULES "


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def digest(path):
    with Path(path).open("rb") as stream:
        from hashlib import file_digest
        return file_digest(stream, "sha256").hexdigest()


def exact_methods(expected, actual):
    require(type(expected) is list and type(actual) is list and expected and actual,
            "nonempty exact method inventories are required")
    require(all(type(x) is str and ".test_" in x for x in expected + actual), "invalid test identity")
    require(len(expected) == len(set(expected)) and len(actual) == len(set(actual))
            and set(expected) == set(actual), "missing, duplicated or substituted test method")


def historical_kernel_api():
    """Use the original exporter unchanged, including its transitive axiom check."""
    path = str(ROOT / "verification/research")
    inserted = path not in sys.path
    if inserted: sys.path.insert(0, path)
    try:
        from verification.research import next_integration_qualification
        return next_integration_qualification
    finally:
        if inserted: sys.path.remove(path)


def observed_kernel(modules, records):
    require(type(records) is list and bool(records) and bool(modules),
            "actual nonempty kernel declaration records are required")
    require(type(modules) is list and len(modules) == len(set(modules)) and
            all(type(m) is str and re.fullmatch(r"PermanssonResearch(?:\.[A-Za-z_][A-Za-z0-9_]*)+", m)
                for m in modules), "exact valid kernel module inventory required")
    for row in records:
        require(type(row) is dict and set(row) == {"module", "theorem", "universes", "type", "axioms"}
                and all(type(row[k]) is str and bool(row[k]) for k in ("module", "theorem", "universes", "type"))
                and type(row["axioms"]) is list and all(type(a) is str for a in row["axioms"])
                and len(row["axioms"]) == len(set(row["axioms"])), "invalid elaborated kernel record")
    api = historical_kernel_api()
    checked = api.check_records(records, modules)
    return api.type_digests(checked)


def completion(observations, external):
    """A complete local run alone never discharges a missing external gate."""
    expected = {*TARGETS, "kernel_types", *AREAS}
    local = set(observations) == expected and all(v.get("status") == "PASS" for v in observations.values())
    # External evidence is evaluated by its receiving verifier, not by accepting
    # a caller's PASS string or a provider's JSON authority flags here.
    require(set(external) == set(EXTERNAL_GATES), "external gate was removed")
    return {"local_complete": local, "release_complete": False, "authority": dict(AUTHORITY)}


def observed_methods(frozen, result):
    require(type(result) is dict and set(result) == {"format", "discovered", "outcomes", "errors"}
            and result["format"] == "Permansson.UnifiedTestMethods.v2", "invalid test execution record")
    exact_methods(frozen, result["discovered"])
    require(type(result["outcomes"]) is dict and type(result["errors"]) is list and
            set(result["outcomes"]) == set(frozen), "test result omits a required method or has invalid fields")
    require(not result["errors"] and all(result["outcomes"][m] == "PASS" for m in frozen),
            "required method failed, skipped or was not executed")


def _git(repo, *args):
    from verification.integrity.git_objects import GitRepo
    objects = GitRepo(repo)
    try:
        return objects.run(*args)
    finally:
        objects.close()


def source_inventory(root, head):
    """Check every tracked blob against its canonical object identity.

    Git status alone can hide changed bytes through index flags or filters.
    The receiving inventory cannot be supplied by a caller or narrowed to a
    convenient extension list. Runtime inputs and policy files are included.
    """
    from verification.integrity.git_objects import GitRepo
    root = Path(root).resolve()
    repo = GitRepo(root)
    try:
        entries = repo.tree(head)
        out = {}
        for raw, entry in sorted(entries.items()):
            path = raw.decode("utf-8")
            require(path and not path.startswith("/") and "\\" not in path and ":" not in path
                    and all(part not in ("", ".", "..") for part in path.split("/")), "invalid tracked source path")
            require(entry.object_type == "blob" and entry.mode in ("100644", "100755", "120000"),
                    "submodule source is outside the selected qualification contract")
            actual = root
            parts = path.split("/")
            for index, part in enumerate(parts):
                actual /= part
                if index + 1 < len(parts):
                    require(not actual.is_symlink(), "linked source ancestry: " + path)
            if entry.mode == "120000":
                require(actual.is_symlink(), "tracked symbolic link changed type: " + path)
                target = actual.resolve(strict=True)
                require(target.is_relative_to(root) and target.is_file() and
                        os.fsencode(target.relative_to(root)) in entries and
                        entries[os.fsencode(target.relative_to(root))].mode in ("100644", "100755"),
                        "symbolic source link escapes the same pinned tracked source tree: " + path)
                content = os.fsencode(os.readlink(actual))
            else:
                require(not actual.is_symlink() and actual.is_file(), "tracked source is not an ordinary file: " + path)
                content = actual.read_bytes()
            oid = sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
            require(oid == entry.oid, "working source differs from canonical Git blob: " + path)
            if entry.mode != "120000":
                require(bool(actual.stat().st_mode & 0o111) == (entry.mode == "100755"),
                        "working source mode differs: " + path)
            out[path] = sha256(content).hexdigest()
        require(bool(out), "empty source inventory")
        return out
    finally:
        repo.close()


def receiving_api():
    app = str(ROOT / "apps/permansson/application-successor/src")
    if app not in sys.path: sys.path.insert(0, app)
    from permansson_app.proof import receiving_execution_v2
    return receiving_execution_v2


def python_runtime_identity():
    """Keep the launch path: resolving a venv symlink loses its environment."""
    launcher = Path(sys.executable).absolute()
    binary = launcher.resolve(strict=True)
    require(binary.is_file() and os.access(launcher, os.X_OK), "Python launcher is unavailable")
    prefix, base_prefix = Path(sys.prefix).absolute(), Path(sys.base_prefix).absolute()
    configuration = prefix / "pyvenv.cfg"
    require(prefix == base_prefix or configuration.is_file(), "virtual-environment configuration missing")
    return {"python": str(launcher), "python_binary": str(binary), "python_sha256": digest(binary),
            "python_prefix": str(prefix), "python_base_prefix": str(base_prefix),
            "python_venv_config_sha256": digest(configuration) if configuration.is_file() else None,
            "python_version": sys.version}


def observe_python_runtime(runtime):
    """Observe the actual child launcher using the execution environment."""
    program = ("import json; from verification.research.unified_integration_qualification "
               "import python_runtime_identity; print(json.dumps(python_runtime_identity(), sort_keys=True))")
    raw = subprocess.check_output([runtime["python"], "-B", "-c", program], cwd=ROOT,
                                  env=runtime_environment(runtime), timeout=30)
    return json.loads(raw)


def runtime_context(compiler, head, tree):
    """Select explicit installed tools and pinned dependency roots, allowing
    provisioned package/build symlinks only through their recorded resolution.
    """
    from verification.research.xcomp import provider_replay
    compiler = Path(compiler).resolve(strict=True)
    require(compiler.name == "lean" and compiler.is_file() and os.access(compiler, os.X_OK),
            "an explicit executable Lean compiler is required")
    prefix = compiler.parent.parent
    matrix = json.loads((ROOT / "research/post_v201/compatibility/toolchain_matrix.v1.json").read_bytes())
    profile = matrix["profiles"]["opica"]
    require(profile["toolchain"] == "leanprover/lean4:v4.34.0", "receiver compiler selection changed")
    provider_replay.toolchain(prefix, profile)
    api = receiving_api()
    manifest, dependencies, paths = api._source_snapshot(ROOT, head, tree)
    lock = json.loads(manifest)
    packages = {}
    for package in lock["packages"]:
        root = (ROOT / ".lake/packages" / package["name"]).resolve(strict=True)
        flags = _git(root, "ls-files", "-v", "-z").split(b"\0")
        require(all(row.startswith(b"H ") for row in flags if row), "hidden dependency source entries")
        packages[package["name"]] = {"resolved_source": str(root), "revision": package["rev"],
                                    "tracked_sources_sha256": sha256(canonical(source_inventory(root, package["rev"]))).hexdigest()}
    roots = {"fresh": str(paths[0]), **{p["name"]: str(path) for p, path in zip(lock["packages"], paths[1:], strict=True)},
             "sysroot": str((prefix / "lib/lean").resolve(strict=True))}
    require(len(set(roots.values())) == len(roots), "overlapping compiled-object root aliases")
    python = python_runtime_identity()
    context = {"format": "Permansson.UnifiedReceivingRuntime.v2", "compiler": str(compiler),
            "lake": str(prefix / "bin/lake"), "toolchain": profile["toolchain"],
            "compiler_banner": profile["linux_x86_64_version"],
            "binaries": profile["linux_x86_64_binaries"], **python,
            "manifest_sha256": sha256(manifest).hexdigest(), "dependencies_sha256": sha256(dependencies).hexdigest(),
            "packages": packages, "roots": roots}
    require(observe_python_runtime(context) == python, "child Python launcher or environment differs from selected runtime")
    return context


def runtime_environment(runtime, *, roots=None):
    # No inherited LEAN_PATH, LEAN_SYSROOT, loader injection or Python path.
    prefix = Path(runtime["compiler"]).parent.parent
    selected = runtime["roots"] if roots is None else roots
    return {"PATH": os.pathsep.join([str(prefix / "bin"), str(Path(runtime["python"]).parent), "/usr/bin", "/bin"]),
            "LEAN_SYSROOT": str(prefix), "LEAN_PATH": os.pathsep.join(str(p) for role, p in selected.items() if role != "sysroot"),
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1",
            "PYTHONDONTWRITEBYTECODE": "1", "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
            "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull}


def changed_theorem_modules(head):
    from verification.integrity.git_objects import GitRepo
    repo = GitRepo(ROOT)
    try:
        before, current = repo.tree(BASE), repo.tree(head)
        prior_modules = {p for p in before if p.startswith(b"PermanssonResearch/") and p.endswith(b".lean")}
        require(prior_modules <= set(current), "baseline research module removed from qualification scope")
        return sorted(path.decode()[:-5].replace("/", ".") for path, entry in current.items()
                      if path.startswith(b"PermanssonResearch/") and path.endswith(b".lean")
                      and (path not in before or before[path].oid != entry.oid))
    finally:
        repo.close()


def selected_build_order(modules, local_imports):
    """Order selected modules through all local imports, including prebuilt bridges."""
    selected = set(modules)
    remaining = set(selected)
    dependencies = {}
    while remaining:
        module = remaining.pop()
        dependencies[module] = set(local_imports(module))
        remaining.update(dependencies[module] - dependencies.keys())
    completed, order = set(), []
    while len(completed) < len(dependencies):
        ready = sorted(m for m in dependencies.keys() - completed if dependencies[m] <= completed)
        require(ready, "cyclic local source dependency")
        order.extend(m for m in ready if m in selected)
        completed.update(ready)
    return order


def _kernel_probes(api, modules, output):
    """Keep the original single probe for the 16-module freeze and smaller runs.

    The 137-owner inventory prints *every* theorem, including generated ones.
    Bound each process as before. Partition the owner list before execution,
    never the import environment, and never retry a failed compiler process.
    """
    batch_size, max_batches = 8, 32
    require(0 < len(modules) <= batch_size * max_batches and len(modules) == len(set(modules)),
            "invalid or excessive kernel owner list")
    groups = ([modules] if len(modules) <= 16 else
              [modules[i:i + batch_size] for i in range(0, len(modules), batch_size)])

    def header(owners):
        return "import Lean\n" + "".join("import " + name + "\n" for name in owners)

    suffix = ('\nrun_cmd do\n  let env ← getEnv\n  IO.println ("' + IMPORT_PREFIX +
              '" ++ (toJson (env.header.moduleNames.map Name.toString)).compress)\n')
    probes = []
    for index, owners in enumerate(groups):
        # Reuse the unchanged historical command and declaration filtering.
        text = api.probe(owners)
        require(text.startswith(header(owners)), "unexpected historical probe header")
        source = header(modules) + text[len(header(owners)):] + suffix
        tag = "" if len(groups) == 1 else f"_{index:02d}"
        path = output / ("KernelInventory" + tag + ".lean")
        path.write_bytes(source.encode())
        probes.append((owners, path, sha256(source.encode()).hexdigest()))
    return probes


def _observe_kernel_probes(api, binding, compiler, env, modules, probes, phase):
    """Observe identical full imports and exact disjoint owner coverage per pass."""
    require([m for owners, _, _ in probes for m in owners] == modules,
            "kernel probe owners differ from selection")
    names, records, batches = None, [], []
    for index, (owners, source, pin) in enumerate(probes):
        tag = "" if len(probes) == 1 else f"_{index:02d}"
        log = source.parent / (phase + ".kernel" + tag + ".log")
        require(digest(source) == pin, "kernel probe source changed")
        command = binding._command(compiler, ["--trust=1", "-j1", "-M4500", str(source)], ROOT, env, log)
        require(command["exit_code"] == 0, "explicit compiler kernel inventory failed: " + log.name)
        raw = log.read_bytes()
        require(digest(source) == pin and sha256(raw).hexdigest() == command["log_sha256"],
                "kernel probe source or log changed")
        lines = raw.decode("utf-8").splitlines()
        loaded = [json.loads(line[len(IMPORT_PREFIX):]) for line in lines if line.startswith(IMPORT_PREFIX)]
        require(len(loaded) == 1 and type(loaded[0]) is list and set(modules) <= set(loaded[0]),
                "one full compiler module inventory is required")
        require(names is None or names == loaded[0], "compiler imports differ across kernel probes")
        names = loaded[0]
        part = [json.loads(line[len(api.PREFIX):]) for line in lines if line.startswith(api.PREFIX)]
        if len(probes) > 1:
            observed_kernel(owners, part)  # Reject missing or foreign records within a part.
        records.extend(part)
        batches.append({"owners": owners, "source": source.name, "source_sha256": pin,
                        "log": log.name, "command": command, "record_count": len(part)})
    evidence = {"command": batches[0]["command"]} if len(probes) == 1 else {"batches": batches}
    return names, records, evidence


def replay_compiled_scope(modules, runtime, output, *, expected_types=None, expected_closure=None):
    """Recompile changed modules, then observe full compiler-loaded closure.

    The historical export source/checker is reused unchanged. The discovery
    probe cannot itself supply acceptance: a second real probe runs after every
    loaded object byte has been frozen and rechecks the same closure afterwards.
    """
    from verification.research.xcomp.closure_audit_v2 import loaded_closure
    api, binding = historical_kernel_api(), receiving_api()
    output = Path(output); output.mkdir()
    objects = output / "objects"; objects.mkdir()
    original = Path(runtime["roots"]["fresh"])
    selected = set(modules)
    # Independent copies prevent a later cache write from mutating this run's
    # own objects. This does not claim their source was rebuilt in this stage.
    for source in original.rglob("*"):
        if source.is_file() and source.name.endswith((".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")):
            relative = source.relative_to(original)
            name = relative.as_posix().split(".olean", 1)[0].removesuffix(".ir.sig").removesuffix(".ir").replace("/", ".")
            if name in selected: continue
            require(not source.is_symlink() and source.resolve().is_relative_to(original), "object escapes explicit build root")
            target = objects / relative; target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
    roots = {role: Path(path) for role, path in runtime["roots"].items()}
    roots["fresh"] = objects.resolve()
    env = runtime_environment(runtime, roots=roots)
    base_env = runtime_environment(runtime)
    # Ask the compiler for actual direct dependencies. Source parsing does not
    # establish import scope and is not used as an authority-bearing closure.
    def local_imports(module):
        source = ROOT / (module.replace(".", "/") + ".lean")
        log = output / (module + ".deps.log")
        result = binding._command(Path(runtime["compiler"]), ["--deps", str(source)], ROOT, base_env, log, timeout=60)
        require(result["exit_code"] == 0, "compiler could not inventory direct dependencies: " + module)
        direct = []
        for line in log.read_text().splitlines():
            path = Path(line).resolve(strict=True)
            require(path.suffix == ".olean", "invalid actual compiler dependency")
            matches = [(role, path.relative_to(Path(root))) for role, root in runtime["roots"].items()
                       if path.is_relative_to(Path(root))]
            require(len(matches) == 1, "ambient or ambiguous direct dependency")
            if matches[0][0] == "fresh":
                direct.append(matches[0][1].with_suffix("").as_posix().replace("/", "."))
        return direct

    commands = {}
    for module in selected_build_order(modules, local_imports):
        relative = Path(*module.split("."))
        target = (objects / relative).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        source = (ROOT / relative).with_suffix(".lean")
        result = binding._command(Path(runtime["compiler"]), ["--trust=1", "-j1", "-M4500", "-R", str(ROOT),
                                  "-o", str(target), str(source)], ROOT, env, output / (module + ".compile.log"))
        require(result["exit_code"] == 0 and target.is_file(), "fresh selected-source compilation failed: " + module)
        commands[module] = {**result, "source_sha256": digest(source), "object_sha256": digest(target)}
    probes = _kernel_probes(api, modules, output)
    version = output / "version.log"
    version_result = binding._command(Path(runtime["compiler"]), ["--version"], ROOT, env, version, timeout=30)
    require(version_result["exit_code"] == 0 and version.read_text().strip() == runtime["compiler_banner"],
            "actual compiler version differs from pinned build")
    observations = []
    prior = None
    for phase in ("discovery", "observed"):
        names, records, evidence = _observe_kernel_probes(
            api, binding, Path(runtime["compiler"]), env, modules, probes, phase)
        closure = loaded_closure(names, roots, ("PermanssonLean.", "PermanssonResearch."),
                                 runtime["compiler_banner"], expected=prior, include_ir_signatures=True)
        fingerprints = observed_kernel(modules, records)
        if expected_types is not None: require(fingerprints == expected_types, "actual kernel fingerprints changed")
        if phase == "discovery":
            prior = closure["imports"]
            if expected_closure is not None:
                require(prior == expected_closure, "replayed object bytes differ from the frozen closure")
        else:
            require(names == observations[0]["modules"] and fingerprints == observations[0]["fingerprints"],
                    "compiler import inventory or types changed between probes")
        observations.append({"modules": names, "fingerprints": fingerprints, **evidence})
    # The observed-phase loaded_closure above already rehashes every imported
    # object after the accepting probe. A third identical hash pass adds no
    # additional execution evidence.
    (output / "kernel_records.json").write_bytes(canonical(records) + b"\n")
    (output / "compiled_closure.json").write_bytes(canonical(closure["imports"]) + b"\n")
    return {"records": records, "fingerprints": fingerprints, "closure": closure["imports"],
            "closure_sha256": closure["imports_sha256"], "fresh_source_compilations": commands,
            **({"probe_source_sha256": probes[0][2]} if len(probes) == 1 else
               {"probe_source_hashes": {path.name: pin for _, path, pin in probes}}),
            "observations": observations,
            "import_trust_level": 1,
            "source_correspondence_scope": "ADDED_OR_MODIFIED_MODULES_FRESHLY_COMPILED; OTHER_IMPORTS_PINNED_PRECOMPILED_DEPENDENCIES",
            "aggregate_enforcement_qualified": False}


def clean_source(repo, head, tree):
    require(all(type(x) is str and re.fullmatch("[0-9a-f]{40}", x) for x in (head, tree)), "full Git identities required")
    require(_git(repo, "rev-parse", "HEAD").decode().strip() == head
            and _git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == tree, "source head or tree differs")
    require(not _git(repo, "status", "--porcelain", "--untracked-files=all").strip(), "source must be clean")
    require(all(line.startswith(b"H ") for line in _git(repo, "ls-files", "-v", "-z").split(b"\0") if line),
            "hidden qualification source entries")
    _git(repo, "merge-base", "--is-ancestor", BASE, head)
    source_inventory(repo, head)
    return {"commit": head, "tree": tree}


def _flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from _flatten(item)
        else:
            yield item


def suite(area):
    require(area in AREAS, "unknown required test area")
    path = ROOT / AREAS[area]
    loader = unittest.TestLoader()
    tests = list(_flatten(loader.discover(str(path), pattern="test_*.py", top_level_dir=str(path))))
    require(not loader.errors and not any(type(t).__name__ == "_FailedTest" for t in tests),
            "test discovery has an import or discovery failure")
    ids = sorted(t.id() for t in tests)
    exact_methods(ids, ids)
    return tests, ids


def _suite_worker(area, output, execute):
    tests, ids = suite(area)
    if not execute:
        Path(output).write_bytes(canonical({"area": area, "methods": ids}) + b"\n")
        return 0
    outcomes, errors = {}, []
    class Recorder(unittest.TextTestResult):
        def addSuccess(self, test):
            super().addSuccess(test); outcomes.setdefault(test.id(), "PASS")
        def addFailure(self, test, err):
            super().addFailure(test, err); outcomes[test.id()] = "FAIL"
        def addError(self, test, err):
            super().addError(test, err); outcomes[test.id()] = "ERROR"
        def addSkip(self, test, reason):
            super().addSkip(test, reason); outcomes[test.id()] = "SKIPPED"
        def addExpectedFailure(self, test, err):
            super().addExpectedFailure(test, err); outcomes[test.id()] = "EXPECTED_FAILURE"
        def addUnexpectedSuccess(self, test):
            super().addUnexpectedSuccess(test); outcomes[test.id()] = "UNEXPECTED_SUCCESS"
        def addSubTest(self, test, subtest, err):
            super().addSubTest(test, subtest, err)
            if err is not None: outcomes[test.id()] = "FAIL"
    result = unittest.TextTestRunner(verbosity=2, resultclass=Recorder).run(unittest.TestSuite(tests))
    errors = [{"method": t.id(), "traceback": trace} for t, trace in result.errors + result.failures]
    record = {"format": "Permansson.UnifiedTestMethods.v2", "discovered": ids,
              "outcomes": outcomes, "errors": errors}
    Path(output).write_bytes(canonical(record) + b"\n")
    return 0 if all(outcomes.get(i) == "PASS" for i in ids) else 1


def external_output(path, repo=ROOT):
    path = Path(path).absolute()
    require(not path.exists() and not path.resolve().is_relative_to(Path(repo).resolve()),
            "qualification output must be new and outside source")
    path.parent.mkdir(parents=True, exist_ok=True)
    return path


def freeze(head, tree, output, *, compiler):
    from verification.integrity.git_objects import GitRepo
    from verification.research.unified_source_census import verify_protection, verify_root_imports
    source = clean_source(ROOT, head, tree)
    runtime = runtime_context(compiler, head, tree)
    output = external_output(output)
    output.mkdir()
    repo = GitRepo(ROOT)
    try:
        baseline = json.loads((AREA / "baseline.v2.json").read_bytes())
        verify_protection(repo, head, baseline)
        module_count = verify_root_imports(repo, head)
    finally:
        repo.close()
    modules = changed_theorem_modules(head)
    sources = source_inventory(ROOT, head)
    methods = {}
    for area in AREAS:
        record = output / (area + ".discovery.json")
        subprocess.run([runtime["python"], "-B", "-m", __spec__.name, "_suite", "--area", area,
                        "--output", str(record)], cwd=ROOT, check=True, timeout=300, env=runtime_environment(runtime))
        methods[area] = json.loads(record.read_bytes())["methods"]
    scope_bytes = (AREA / "qualification_scope.v2.json").read_bytes()
    policy = json.loads(scope_bytes)
    require(policy["lean_targets"] == list(TARGETS) and policy["external_gates"] == list(EXTERNAL_GATES),
            "selected gate policy differs")
    require(sorted(modules) == policy["new_theorem_modules"], "selected theorem modules differ")
    require(set(policy["test_methods"]) == set(AREAS), "selected test area missing")
    for area in AREAS: exact_methods(policy["test_methods"][area], methods[area])
    from verification.research.unified_scope_catalog_v2 import selected_controls
    selected_controls(policy)
    # This precheck really imports compiled declarations. A source-token hash or
    # a guessed theorem signature cannot supply the frozen expected fingerprint.
    kernel = replay_compiled_scope(sorted(modules), runtime, output / "kernel.precheck")
    kernel_records, fingerprints = kernel["records"], kernel["fingerprints"]
    (output / "kernel.precheck.json").write_bytes(canonical(kernel_records) + b"\n")
    result = {"format": FORMAT, "source": source, "scope_sha256": sha256(scope_bytes).hexdigest(),
              "sources": sources, "lean_targets": list(TARGETS), "research_modules": module_count,
              "new_theorem_modules": sorted(modules), "test_methods": methods,
              "kernel_fingerprints": fingerprints,
              "kernel_precheck_sha256": digest(output / "kernel.precheck.json"),
              "runtime": runtime, "compiled_closure": kernel["closure"],
              "compiled_closure_sha256": kernel["closure_sha256"],
              "fresh_source_compilations": kernel["fresh_source_compilations"],
              "import_trust_level": kernel["import_trust_level"],
              "source_correspondence_scope": kernel["source_correspondence_scope"],
              "external_gates": list(EXTERNAL_GATES), "authority": AUTHORITY,
              "status": "FROZEN_BEFORE_EXECUTION"}
    require(clean_source(ROOT, head, tree) == source, "source changed during freezing")
    require(runtime_context(compiler, head, tree) == runtime, "runtime or dependency source changed during freezing")
    (output / "freeze.json").write_bytes(canonical(result) + b"\n")
    return result


def verify_freeze(value, *, check_source=True):
    require(value.get("format") == FORMAT and value.get("status") == "FROZEN_BEFORE_EXECUTION"
            and value.get("authority") == AUTHORITY and value.get("lean_targets") == list(TARGETS)
            and value.get("external_gates") == list(EXTERNAL_GATES), "scope or authority differs from frozen contract")
    require(set(value["test_methods"]) == set(AREAS), "required test area was removed")
    for ids in value["test_methods"].values(): exact_methods(ids, ids)
    require(type(value.get("kernel_fingerprints")) is dict and
            set(value["kernel_fingerprints"]) == set(value["new_theorem_modules"]) and
            all(type(v.get("declarations")) is int and v["declarations"] > 0 and
                re.fullmatch("[0-9a-f]{64}", v.get("sha256", ""))
                for v in value["kernel_fingerprints"].values()),
            "compiled theorem fingerprint inventory missing")
    if check_source:
        clean_source(ROOT, value["source"]["commit"], value["source"]["tree"])
        require(type(value.get("runtime")) is dict and type(value.get("compiled_closure")) is dict and
                bool(value["compiled_closure"]) and type(value.get("fresh_source_compilations")) is dict and
                set(value["fresh_source_compilations"]) == set(value["new_theorem_modules"]) and value.get("import_trust_level") == 1,
                "actual compiler, full object closure or fresh source replay inventory missing")
        require(sha256(canonical(value["compiled_closure"])).hexdigest() == value["compiled_closure_sha256"],
                "compiled import closure digest differs")
        require(runtime_context(value["runtime"]["compiler"], value["source"]["commit"], value["source"]["tree"]) == value["runtime"],
                "compiler, toolchain libraries, dependency source or runtime roots changed")
        require(digest(AREA / "qualification_scope.v2.json") == value["scope_sha256"], "qualification policy changed")
        policy = json.loads((AREA / "qualification_scope.v2.json").read_bytes())
        from verification.research.unified_scope_catalog_v2 import selected_controls
        selected_controls(policy)
        for area in AREAS: exact_methods(policy["test_methods"][area], value["test_methods"][area])
        require(policy["new_theorem_modules"] == value["new_theorem_modules"], "theorem module was removed")
        require(changed_theorem_modules(value["source"]["commit"]) == value["new_theorem_modules"],
                "added or modified theorem source was omitted")
        require(value["sources"] == source_inventory(ROOT, value["source"]["commit"]),
                "complete source inventory changed or was narrowed after the qualification freeze")
    return value


def _command(argv, folder, label, timeout=7200, *, env):
    log = folder / (label + ".log")
    started = time.monotonic()
    with log.open("xb") as stream:
        process = subprocess.Popen(argv, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                   stdin=subprocess.DEVNULL, env=env, start_new_session=True, close_fds=True)
        try:
            code = process.wait(timeout=timeout)
            status = "PASS" if code == 0 else "FAILED"
        except subprocess.TimeoutExpired:
            code, status = None, "TIMEOUT"
        finally:
            # Operator process-group cleanup is narrower than the unadmitted
            # aggregate provider backend. A Lake timeout must not leave its
            # ordinary Lean children running after the failed observation.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
    return {"argv": argv, "exit_code": code, "status": status,
            "wall_seconds": time.monotonic() - started, "log_sha256": digest(log),
            "enforcement": "OPERATOR_PROCESS_GROUP_CLEANUP_NOT_AGGREGATE_CONTAINMENT"}


def execute(frozen, output, phase="all"):
    value = verify_freeze(json.loads(Path(frozen).read_bytes()))
    require(phase in ("all", "tests", "lean"), "unknown execution phase")
    output = external_output(output); output.mkdir()
    observations = {}
    runtime = value["runtime"]
    env = runtime_environment(runtime)
    if phase in ("all", "lean"):
        for target in TARGETS:
            observations[target] = _command([runtime["lake"], "--no-cache", "--rehash", "--reconfigure", "build", target], output, target, env=env)
        if all(observations[t]["status"] == "PASS" for t in TARGETS):
            try:
                kernel = replay_compiled_scope(value["new_theorem_modules"], runtime, output / "kernel.replay",
                                               expected_types=value["kernel_fingerprints"], expected_closure=value["compiled_closure"])
                records = kernel["records"]
                (output / "kernel_records.json").write_bytes(canonical(records) + b"\n")
                observations["kernel_types"] = {"status": "PASS", "declarations": len(records),
                    "records_sha256": digest(output / "kernel_records.json"), "fingerprints": kernel["fingerprints"],
                    "compiled_closure_sha256": kernel["closure_sha256"],
                    "fresh_source_compilations": kernel["fresh_source_compilations"],
                    "import_trust_level": kernel["import_trust_level"],
                    "source_correspondence_scope": kernel["source_correspondence_scope"]}
            except Exception as exc:
                observations["kernel_types"] = {"status": "FAILED_OR_BLOCKED", "reason": str(exc)}
    if phase in ("all", "tests"):
        for area in AREAS:
            dest = output / (area + ".execution.json")
            command = [runtime["python"], "-B", "-m", __spec__.name, "_suite", "--execute", "--area", area, "--output", str(dest)]
            observed = _command(command, output, area, env=env)
            if dest.is_file():
                record = json.loads(dest.read_bytes())
                try:
                    observed_methods(value["test_methods"][area], record)
                except ValueError as exc:
                    observed["status"], observed["reason"] = "FAILED_OR_BLOCKED", str(exc)
                observed["record_sha256"] = digest(dest)
                observed["method_count"] = len(record["discovered"])
            else:
                observed["status"], observed["reason"] = "FAILED_OR_BLOCKED", "actual per-method execution record missing"
            observations[area] = observed
    verify_freeze(value)
    external = {g: {"status": "REQUIRES_SEPARATE_SOURCE_BOUND_EXECUTION"} for g in EXTERNAL_GATES}
    result = {"format": REPORT, "source": value["source"], "freeze_sha256": digest(frozen),
              "phase": phase, "observations": observations,
              **completion(observations, external), "external_gates": external,
              "status": "LOCAL_OBSERVATIONS_EXTERNAL_GATES_OUTSTANDING", "authority": AUTHORITY}
    if phase in ("all", "tests") and all(observations[a]["status"] == "PASS" for a in AREAS):
        from verification.research.unified_scope_catalog_v2 import control_execution
        records = {}
        for area in AREAS:
            raw = (output / (area + ".execution.json")).read_bytes()
            require(sha256(raw).hexdigest() == observations[area]["record_sha256"],
                    "method record changed before control reconciliation")
            records[area] = json.loads(raw)
        raw = (AREA / "qualification_scope.v2.json").read_bytes()
        require(sha256(raw).hexdigest() == value["scope_sha256"], "scope changed before reconciliation")
        report = control_execution(value["source"], json.loads(raw), records)
        report["execution_sha256"] = {a: observations[a]["record_sha256"] for a in AREAS}
        report["freeze_sha256"] = result["freeze_sha256"]
        path = output / "control_execution.v2.json"
        path.write_bytes(canonical(report) + b"\n")
        result["control_execution_sha256"] = digest(path)
    (output / "qualification.json").write_bytes(canonical(result) + b"\n")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    p = sub.add_parser("freeze"); p.add_argument("--head", required=True); p.add_argument("--tree", required=True); p.add_argument("--output", type=Path, required=True); p.add_argument("--compiler", type=Path, required=True)
    p = sub.add_parser("run"); p.add_argument("--frozen", type=Path, required=True); p.add_argument("--output", type=Path, required=True); p.add_argument("--phase", choices=("all", "tests", "lean"), default="all")
    p = sub.add_parser("_suite"); p.add_argument("--area", choices=tuple(AREAS), required=True); p.add_argument("--output", type=Path, required=True); p.add_argument("--execute", action="store_true")
    args = parser.parse_args(argv)
    if args.action == "_suite": return _suite_worker(args.area, args.output, args.execute)
    result = freeze(args.head, args.tree, args.output, compiler=args.compiler) if args.action == "freeze" else execute(args.frozen, args.output, args.phase)
    print(json.dumps({"status": result["status"], "source": result["source"]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
