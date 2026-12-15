#!/usr/bin/env python3
"""Qualify the final native application on one actual Linux interpreter.

Each invocation checks the repeated build, rebuilds its normalized sdist twice,
and runs both installed routes. The two platform reports are joined by
native_release_gate.py. Source-only tests must pass on the same clean source;
installed tests have a closed, named list of allowable source-only skips.

No Lean execution, independent review, aggregate containment or scientific
acceptance is inferred from this software qualification. The old v2 candidate
qualifier and the 0.2.0 numeric release gate remain separate historical routes.
"""
from __future__ import annotations

import argparse
import email
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_installed_package import APP_REL, check_builds, project, source_identity
from verification.research.successor_release_candidate import extract_sdist, wheel_payload
from verification.research.unified_installed_qualification import (
    SOURCE_ONLY_METHODS, run_bounded, verify_cases, verify_literal_replay,
)

POLICY_REL = "verification/application_successor/native_release_policy.v2.json"
FORMAT = "Permansson.App.NativeInstalledQualification.v1"
PLATFORMS = ("linux-x86_64-cpython-3.12", "linux-x86_64-cpython-3.13")
ROUTES = ("builder_wheel", "normalized_sdist_wheel")
DATA = "src/permansson_app/data"
REGISTRY = "successor_candidate_registry.v2.json"
EXAMPLES = "successor_candidate_examples.v2.json"
CLAIMS = {
    "lean_status": "NOT_EXECUTED", "independent_security_review": False,
    "scientific_claims_verified": False, "empirical_identification": "NOT_IDENTIFIED",
    "independent_mathematical_acceptance": "NOT_ASSESSED",
    "aggregate_containment_qualified": False, "external_process_provider_admission": False,
}


class QualificationError(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise QualificationError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate JSON field: " + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique)


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def load_policy(repo):
    policy = read(repo / POLICY_REL)
    expected_fields = {"format", "scope", "package", "version", "release_authority", "activation",
                       "platforms", "distribution_routes", "native_profiles", "native_case_ids",
                       "legacy_exact_profile_ids", "source_only_installed_skips", "application_method_inventory",
                       "runtime_requirements", "claims", "limitations", "historical_release",
                       "research_operations", "research_methods"}
    need(set(policy) == expected_fields and policy["format"] == "Permansson.App.NativeReleasePolicy.v2",
         "native release policy has a different shape or format")
    need(policy["scope"] == "successor-native.v2" and
         policy["release_authority"] == {"kind": "OWNER_ENGINEERING_POLICY", "owner": "HMarcusWH",
                                          "independent_security_review": False},
         "native release authority or scope differs")
    need(policy["platforms"] == list(PLATFORMS) and policy["distribution_routes"] == list(ROUTES),
         "native release must name both actual interpreters and both distribution routes")
    need(policy["claims"] == CLAIMS and policy["source_only_installed_skips"] == sorted(SOURCE_ONLY_METHODS),
         "native release claims or source-only skip contract changed")
    app = repo / APP_REL
    metadata = project(app)
    need(policy["package"] == metadata["name"] and policy["version"] == metadata["version"] == "0.4.0",
         "policy and final application version disagree")
    registry, examples = read(app / DATA / REGISTRY), read(app / DATA / EXAMPLES)
    verify_cases(examples, registry)
    pairs = {(name, mode) for name, row in registry["profiles"].items() for mode in row["modes"]}
    need(policy["native_profiles"] == registry["profiles"] and len(registry["profiles"]) == 20 and len(pairs) == 30,
         "policy omits or changes a native profile/mode tuple")
    need(policy["native_case_ids"] == sorted(examples["cases"]) and len(examples["cases"]) == 47,
         "policy omits or changes a literal example")
    legacy = read(app / DATA / "capabilities.json")["exact_profiles"]
    need(policy["legacy_exact_profile_ids"] == sorted(legacy) and len(legacy) == 26,
         "policy changes the compatible 26-profile interface")
    need(policy["application_method_inventory"] ==
         "research/post_v201/unified_integration/qualification_scope.v2.json", "unknown method inventory")
    ops = policy["research_operations"]
    need(type(ops) is dict and len(ops) == 44, "research catalogue must have 44 operations")
    for name, row in ops.items():
        need(re.fullmatch(r"[a-z][a-z0-9_]{0,62}", name)
             and set(row) == {"family", "paper", "purpose", "request", "receipt"}
             and all(re.fullmatch("[a-f0-9]{64}", row[k]) for k in ("request", "receipt")),
             "invalid pinned research operation")
    need({r["family"] for r in ops.values()} ==
         {"regimes", "survival", "observation", "games", "transport", "control", "multiagent", "projection"},
         "research family missing")
    need(type(policy["research_methods"]) is list and policy["research_methods"]
         and all(m.startswith("test_research_") for m in policy["research_methods"]),
         "research test inventory missing")
    return policy



def verify_payload(wheel, app, version):
    """Verify all package bytes and controlled metadata without extra dependencies."""
    payload = wheel_payload(wheel)
    expected = {p.relative_to(app / "src").as_posix(): digest(p)
                for p in (app / "src/permansson_app").rglob("*") if p.is_file()}
    actual = {name: pin for name, pin in payload.items() if name.startswith("permansson_app/")}
    need(actual == expected, "wheel payload differs from application source/resources")
    need(all(name.startswith("permansson_app/") or ".dist-info/" in name for name in payload),
         "wheel contains an unexpected extra package")
    metadata_names = [name for name in payload if name.endswith(".dist-info/METADATA")]
    need(len(metadata_names) == 1, "wheel must contain exactly one distribution metadata record")
    with zipfile.ZipFile(wheel) as archive:
        metadata = email.message_from_bytes(archive.read(metadata_names[0]))
    declared = project(app)
    need(metadata["Version"] == version == declared["version"] and metadata["Name"] == declared["name"] and
         {part.strip() for part in metadata["Requires-Python"].split(",")} ==
         {part.strip() for part in declared["requires-python"].split(",")}, "wheel metadata differs from release source")
    return payload


def methods(repo, policy):
    selected = read(repo / policy["application_method_inventory"])["test_methods"]["application"]
    selected = selected + policy["research_methods"]
    need(type(selected) is list and selected and all(type(m) is str for m in selected)
         and len(selected) == len(set(selected)), "application method inventory is not exact")
    return set(selected)


def environment(repo, wheelhouse=None):
    env = {k: v for k, v in os.environ.items()
           if k not in {"PYTHONPATH", "PYTHONHOME", "VIRTUAL_ENV", "PYTHONSTARTUP"}
           and not k.startswith("PIP_")}
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", PERMANSSON_SOURCE_ROOT=str(repo),
               PIP_DISABLE_PIP_VERSION_CHECK="1", PIP_NO_INPUT="1", PIP_CONFIG_FILE=os.devnull)
    if wheelhouse is not None:
        env.update(PIP_NO_INDEX="1", PIP_FIND_LINKS=str(wheelhouse))
    return env


def probe_python(python, cwd, env):
    code = ("import json,platform,sys; print(json.dumps({'platform':platform.system().lower()+'-'+"
            "platform.machine()+'-'+sys.implementation.name+'-'+str(sys.version_info.major)+'.'+"
            "str(sys.version_info.minor),'version':platform.python_version(),'executable':sys.executable}))")
    return json.loads(run_bounded([python, "-I", "-c", code], cwd=cwd, env=env))


def fresh_environment(python, folder, app, env):
    run_bounded([python, "-I", "-m", "venv", folder], cwd=folder.parent, env=env, timeout=300)
    vpy = folder / "bin/python"
    for lock in ("requirements-test.lock", "requirements-build.lock"):
        run_bounded([vpy, "-I", "-m", "pip", "install", "--only-binary=:all:", "--require-hashes",
                     "-r", app / lock], cwd=folder.parent, env=env, timeout=600)
    run_bounded([vpy, "-I", "-m", "pip", "check"], cwd=folder.parent, env=env)
    return vpy


SUITE_RUNNER = r'''
import json,sys,unittest
from pathlib import Path
tests,out,source,prefix=sys.argv[1:]
if source != '-': sys.path.insert(0,source)
import permansson_app
def flatten(suite):
    for item in suite:
        if isinstance(item,unittest.TestSuite): yield from flatten(item)
        else: yield item
loader=unittest.TestLoader(); suite=loader.discover(tests,top_level_dir=tests)
ids=[t.id() for t in flatten(suite)]
assert len(ids)==len(set(ids))
outcomes={}
class Recorder(unittest.TextTestResult):
    def addSuccess(self,test): super().addSuccess(test); outcomes[test.id()]='PASS'
    def addFailure(self,test,err): super().addFailure(test,err); outcomes[test.id()]='FAIL'
    def addError(self,test,err): super().addError(test,err); outcomes[test.id()]='ERROR'
    def addSkip(self,test,reason): super().addSkip(test,reason); outcomes[test.id()]='SKIPPED'
    def addExpectedFailure(self,test,err): super().addExpectedFailure(test,err); outcomes[test.id()]='FAIL'
    def addUnexpectedSuccess(self,test): super().addUnexpectedSuccess(test); outcomes[test.id()]='FAIL'
    def addSubTest(self,test,subtest,err):
        super().addSubTest(test,subtest,err)
        if err is not None: outcomes[test.id()]='FAIL'
result=unittest.TextTestRunner(stream=sys.stderr,resultclass=Recorder,verbosity=0).run(suite)
origins={n:str(Path(m.__file__).resolve()) for n,m in list(sys.modules.items())
         if (n=='permansson_app' or n.startswith('permansson_app.')) and getattr(m,'__file__',None)}
data={'discovered':sorted(ids),'ran':result.testsRun,'loader_errors':[str(e)[:400] for e in loader.errors],
      'outcomes':outcomes,'package_origins':origins,'expected_prefix':str(Path(prefix).resolve())}
Path(out).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
assert not loader.errors and result.testsRun==len(ids) and set(outcomes)==set(ids) and result.wasSuccessful()
assert origins and all(Path(p).is_relative_to(Path(prefix).resolve()) for p in origins.values())
'''


def run_suite(python, app, destination, repo, env, *, prefix=None):
    destination.mkdir(parents=True)
    runner = destination / "suite_runner.py"
    runner.write_text(SUITE_RUNNER, encoding="utf-8")
    run_bounded([python, "-I", "-B", runner, app / "tests", destination / "suite.json",
                 "-" if prefix else app / "src", prefix or app / "src"], cwd=destination, env=env,
                timeout=3600, log=destination / "suite.log")
    return read(destination / "suite.json")


def validate_suite(record, expected, *, installed):
    need(type(record) is dict and set(record) ==
         {"discovered", "ran", "loader_errors", "outcomes", "package_origins", "expected_prefix"},
         "suite record has unknown or missing fields")
    need(record["discovered"] == sorted(expected) and record["loader_errors"] == [] and
         type(record["ran"]) is int and record["ran"] == len(expected) and
         set(record["outcomes"]) == expected, "suite does not cover the exact selected method set")
    allowed = SOURCE_ONLY_METHODS if installed else set()
    need(all(status == "PASS" or (status == "SKIPPED" and name in allowed)
             for name, status in record["outcomes"].items()), "unqualified, skipped or failing application method")
    prefix = Path(record["expected_prefix"])
    origins = record["package_origins"]
    need(prefix.is_absolute() and type(origins) is dict and "permansson_app" in origins and
         all(Path(path).is_absolute() and Path(path).is_relative_to(prefix) for path in origins.values()),
         "application modules did not all import from the selected source or installed environment")
    return {"methods": len(expected), "passed": sum(s == "PASS" for s in record["outcomes"].values()),
            "source_only_skips": sorted(n for n, s in record["outcomes"].items() if s == "SKIPPED")}


def installed_identity(python, app, venv, cwd, env, policy):
    code = '''import json,sys
from pathlib import Path
from hashlib import sha256
from importlib.metadata import version
from permansson_app.candidate_registry_v2 import registry
import permansson_app
root=Path(permansson_app.__file__).resolve().parent
print(json.dumps({'location':str(root/'__init__.py'),'prefix':sys.prefix,
 'version':version('permansson-application-successor-recovery'),'module_version':permansson_app.__version__,
 'registry':registry(),'resources':{p.relative_to(root).as_posix():sha256(p.read_bytes()).hexdigest()
 for p in (root/'data').rglob('*') if p.is_file()}}))'''
    identity = json.loads(run_bounded([python, "-I", "-c", code], cwd=cwd, env=env))
    validate_identity(identity, app, policy)
    need(Path(identity["prefix"]).resolve() == venv.resolve(), "installed interpreter escaped its environment")
    return identity


def validate_identity(identity, app, policy):
    need(type(identity) is dict and set(identity) ==
         {"location", "prefix", "version", "module_version", "registry", "resources"},
         "installed identity has unknown or missing fields")
    need(identity["version"] == identity["module_version"] == policy["version"],
         "installed distribution version differs from the release")
    prefix = Path(identity["prefix"])
    location = Path(identity["location"])
    need(prefix.is_absolute() and len(prefix.parts) >= 3 and ".." not in prefix.parts and
         location.is_absolute() and ".." not in location.parts and location.is_relative_to(prefix)
         and not location.is_relative_to(app), "package import fell back to the checkout")
    suffix = location.relative_to(prefix).parts
    need(len(suffix) == 5 and suffix[0] == "lib" and suffix[1] in {"python3.12", "python3.13"} and
         suffix[2:] == ("site-packages", "permansson_app", "__init__.py"),
         "package is outside the installed environment's site-packages")
    need(identity["registry"] == read(app / DATA / REGISTRY), "installed native registry differs")
    resources = {p.relative_to(app / "src/permansson_app").as_posix(): digest(p)
                 for p in (app / DATA).rglob("*") if p.is_file()}
    need(identity["resources"] == resources, "installed package resources differ from the source")


def case_replays(python, examples, output, env):
    output.mkdir()
    for name, request in examples["cases"].items():
        req, receipt, checked = (output / (name + suffix) for suffix in (".request", ".receipt", ".checked"))
        req.write_bytes(canonical(request) + b"\n")
        command = [Path(python).parent / "permansson-native", req]
        run_bounded([*command, receipt], cwd=output, env=env)
        run_bounded([*command, checked, "--verify", receipt], cwd=output, env=env)
        value = read(receipt)
        if "generated_source" in value:
            (output / (name + ".lean")).write_text(value["generated_source"], encoding="utf-8")
    return validate_cases(output, examples)


def validate_cases(folder, examples):
    observed, expected_files = {}, set()
    for name, expected in examples["cases"].items():
        req, receipt, checked = (folder / (name + suffix) for suffix in (".request", ".receipt", ".checked"))
        expected_files.update(p.name for p in (req, receipt, checked))
        need(req.read_bytes() == canonical(expected) + b"\n", "literal request differs: " + name)
        observed[name] = verify_literal_replay(req.read_bytes(), receipt.read_bytes(), checked.read_bytes())
        value = read(receipt)
        if "generated_source" in value:
            path = folder / (name + ".lean")
            expected_files.add(path.name)
            need(path.read_bytes() == value["generated_source"].encode(), "generated source differs: " + name)
    need({p.name for p in folder.iterdir()} == expected_files and
         all(p.is_file() and not p.is_symlink() for p in folder.iterdir()), "case file inventory differs")
    return observed


def validate_research(folder, policy):
    """Match literal requests, receipts and separate worker replays on every route."""
    expected = policy["research_operations"]
    names = {name + suffix for name in expected for suffix in (".request", ".receipt", ".checked")}
    need({p.name for p in folder.iterdir()} == names and
         all(p.is_file() and not p.is_symlink() for p in folder.iterdir()),
         "research case inventory differs")
    for name, entry in expected.items():
        request, receipt, checked = (folder / (name + s) for s in (".request", ".receipt", ".checked"))
        need(digest(request) == entry["request"] and digest(receipt) == entry["receipt"]
             and checked.read_bytes() == receipt.read_bytes(), "research replay or pins differ: " + name)
        query, value = read(request), read(receipt)
        need(query["format"] == "Permansson.App.ResearchRequest.v1"
             and value["format"] == "Permansson.App.ResearchReceipt.v1"
             and query["operation"] == value["operation"] == name
             and value["request_bytes_sha256"] == entry["request"]
             and value["checked"] is True and type(value["result"]) is dict
             and all(value[key] == entry[key] for key in ("family", "paper", "purpose"))
             and canonical(value["claims"]) == canonical({
                 "lean_status": "NOT_EXECUTED", "empirical_identification": "NOT_IDENTIFIED",
                 "scientific_claims_verified": False, "independent_acceptance": False,
                 "release_authorized": False}), "research scope or authority differs: " + name)
    return {"operations": len(expected), "catalogue_sha256": sha256(canonical(expected)).hexdigest()}


def validate_walkthrough(value, identity):
    # The independent CLI walkthrough already checks each expected command and
    # result, including C10/C11. Check its complete declared command set again.
    import importlib.util
    spec = importlib.util.spec_from_file_location("native_release_walkthrough", ROOT / APP_REL / "scripts/end_to_end.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    expected = [row[0] for row in module.PROFILES]
    rows = value.get("profiles", [])
    need(value.get("status") == "PASS" and value.get("failures") == [] and value.get("lean_compiled") is False,
         "legacy CLI walkthrough failed or claims Lean execution")
    commands = [row.get("command") for row in rows if row.get("command") != "run"]
    need(sorted(commands) == sorted(expected), "legacy walkthrough omitted or duplicated a command")
    native = [row for row in rows if row.get("command") == "run"]
    need(len(native) == len(module.NATIVE) and
         {row.get("example") for row in native} == {name for name, _ in module.NATIVE}
         and all(row.get("numeric_status") == "EXACT_RATIONAL_VERIFIED" for row in native),
         "native C10/C11 compatibility walkthrough is incomplete")
    need(Path(value.get("package_location", "")).is_relative_to(Path(identity["prefix"])),
         "legacy walkthrough did not use the installed package")
    return {"legacy_commands": len(commands), "native_replays": len(native)}


def qualify_route(python, wheel, app, destination, work, repo, env, policy, selected, examples):
    destination.mkdir()
    work.mkdir()
    venv = work / "venv"
    vpy = fresh_environment(python, venv, app, env)
    run_bounded([vpy, "-I", "-m", "pip", "install", "--no-index", "--no-deps", wheel], cwd=work, env=env)
    run_bounded([vpy, "-I", "-m", "pip", "check"], cwd=work, env=env)
    identity = installed_identity(vpy, app, venv, work, env, policy)
    write(destination / "identity.json", identity)
    mirror = work / "test-mirror"
    shutil.copytree(app, mirror, ignore=shutil.ignore_patterns("__pycache__", "*.egg-info", "build", "dist"))
    for path in (mirror / "src/permansson_app").rglob("*.py"):
        path.unlink()
    suite = run_suite(vpy, mirror, destination / "suite", repo, env, prefix=venv)
    suite_summary = validate_suite(suite, selected, installed=True)
    cases = case_replays(vpy, examples, destination / "cases", env)
    run_bounded([venv / "bin/permansson-native", "--research-all", destination / "research"],
                cwd=work, env=env, timeout=600, log=destination / "research.log")
    research = validate_research(destination / "research", policy)
    run_bounded([vpy, "-I", "-B", app / "scripts/end_to_end.py", "--app", venv / "bin/permansson-app",
                 "--source-root", repo, "--report", destination / "walkthrough.json"], cwd=work, env=env,
                timeout=3600, log=destination / "walkthrough.log")
    walkthrough = validate_walkthrough(read(destination / "walkthrough.json"), identity)
    run_bounded([venv / "bin/permansson-governance", "--help"], cwd=work, env=env,
                log=destination / "governance.log")
    return {"wheel_sha256": digest(wheel), "research": research, "suite": suite_summary, "cases": cases, "walkthrough": walkthrough,
            "pip_check": True, "governance_entry_point": True}


def source_binding(source):
    return {key: source[key] for key in ("commit", "tree")}


def qualify(repo, build, output, *, python=sys.executable, platform=None, wheelhouse=None):
    repo, build, output = repo.resolve(), build.resolve(), output.absolute()
    need(not output.exists() and not output.is_relative_to(repo) and output.parent.is_dir(),
         "qualification output must be new, outside the checkout, with an existing parent")
    source = source_identity(repo)
    need(source["clean"], "qualification requires the complete clean source commit")
    policy = load_policy(repo)
    app = repo / APP_REL
    selected = methods(repo, policy)
    if wheelhouse is not None:
        wheelhouse = wheelhouse.resolve(strict=True)
        need(wheelhouse.is_dir() and all(p.is_file() and not p.is_symlink() for p in wheelhouse.iterdir()),
             "offline wheelhouse must contain only regular files")
    env = environment(repo, wheelhouse)
    interpreter = probe_python(python, output.parent, env)
    actual = interpreter["platform"]
    need(actual in PLATFORMS and (platform is None or actual == platform), "interpreter is not the selected platform")
    built = check_builds(build, source)
    wheel, sdist = (build / "one" / built[kind]["name"] for kind in ("wheel", "sdist"))
    payload = verify_payload(wheel, app, policy["version"])
    examples = read(app / DATA / EXAMPLES)
    output.mkdir()
    try:
        with tempfile.TemporaryDirectory(prefix="permansson-native-qualify-") as temporary:
            work = Path(temporary)
            builder = fresh_environment(python, work / "builder", app, env)
            source_suite = run_suite(builder, app, output / "source-suite", repo, env)
            source_summary = validate_suite(source_suite, selected, installed=False)
            rebuilt = []
            for index in range(2):
                folder = work / ("sdist-rebuild-" + str(index))
                folder.mkdir()
                unpacked = extract_sdist(sdist, folder / "source", built["sdist"]["sha256"])
                run_bounded([builder, "-I", "-m", "build", "--wheel", "--no-isolation", "--outdir",
                             folder / "wheel", unpacked], cwd=folder,
                            env={**env, "SOURCE_DATE_EPOCH": str(source["commit_time"])}, timeout=1200,
                            log=output / ("sdist-build-" + str(index) + ".log"))
                files = list((folder / "wheel").glob("*.whl"))
                need(len(files) == 1, "normalized sdist produced an ambiguous wheel")
                rebuilt.append(files[0])
            need(digest(rebuilt[0]) == digest(rebuilt[1]) and
                 wheel_payload(rebuilt[0]) == payload == wheel_payload(rebuilt[1]),
                 "normalized sdist wheel is not reproducible or differs from the release wheel payload")
            rebuild = {"runs": 2, "wheel_sha256": digest(rebuilt[0]),
                       "payload_sha256": sha256(canonical(payload)).hexdigest()}
            write(output / "sdist-rebuild.json", rebuild)
            (output / "normalized-sdist-wheel").mkdir()
            shutil.copyfile(rebuilt[0], output / "normalized-sdist-wheel" / rebuilt[0].name)
            installed = {}
            for route, distribution in zip(ROUTES, (wheel, rebuilt[0])):
                installed[route] = qualify_route(python, distribution, app, output / route,
                                                work / route, repo, env, policy, selected, examples)
            need(installed[ROUTES[0]]["cases"] == installed[ROUTES[1]]["cases"],
                 "literal results differ between wheel and normalized sdist routes")
        need(source_identity(repo) == source, "source changed during installed qualification")
        report = {"format": FORMAT, "status": "PASS", "source": source_binding(source),
                  "package": policy["package"], "version": policy["version"], "platform": actual,
                  "interpreter": interpreter, "policy_sha256": digest(repo / POLICY_REL),
                  "distributions": {kind: built[kind] for kind in ("wheel", "sdist")},
                  "source_suite": source_summary, "sdist_rebuild": rebuild, "installed": installed,
                  "example_executions": 2 * len(examples["cases"]), "claims": CLAIMS,
                  "provisioning": "OFFLINE_HASH_LOCKED_WHEELHOUSE" if wheelhouse else "HASH_LOCKED_INDEX_INSTALL",
                  "evidence_status": "SELF_PRODUCED_UNTIL_AUTHENTICATED_BY_RELEASE_GATE"}
        write(output / "qualification.json", report)
        validate_report(repo, output, actual, source_binding(source), built,
                        wheel_payload_sha256=sha256(canonical(payload)).hexdigest())
        return report
    except BaseException as exc:
        write(output / "failure.json", {"status": "FAILED_OR_BLOCKED", "source": source_binding(source),
                                         "error": str(exc)[:3000], "type": type(exc).__name__})
        raise


def validate_report(repo, folder, platform, source, built, *, wheel_payload_sha256):
    """Re-derive coverage and literals from authenticated raw producer files."""
    policy = load_policy(repo)
    selected = methods(repo, policy)
    app = repo / APP_REL
    examples = read(app / DATA / EXAMPLES)
    report = read(folder / "qualification.json")
    need(report.get("format") == FORMAT and report.get("status") == "PASS" and report.get("source") == source
         and report.get("platform") == platform and platform in PLATFORMS, "qualification source/platform differs")
    need(report.get("version") == policy["version"] and report.get("package") == policy["package"] and
         report.get("policy_sha256") == digest(repo / POLICY_REL) and report.get("claims") == CLAIMS,
         "qualification version, policy or claims differ")
    need(report.get("distributions") == {kind: built[kind] for kind in ("wheel", "sdist")},
         "qualification is for different distributions")
    need(report.get("interpreter", {}).get("platform") == platform and
         report.get("example_executions") == 2 * len(examples["cases"]) and
         set(report.get("installed", {})) == set(ROUTES), "qualification omitted a route or example")
    source_record = read(folder / "source-suite/suite.json")
    need(source_record.get("expected_prefix") == str((app / "src").resolve()), "source suite imported from another checkout")
    source_summary = validate_suite(source_record, selected, installed=False)
    need(report["source_suite"] == source_summary, "source suite summary differs from raw outcomes")
    rebuilt = read(folder / "sdist-rebuild.json")
    need(rebuilt == report["sdist_rebuild"] and rebuilt.get("runs") == 2 and
         re.fullmatch(r"[0-9a-f]{64}", rebuilt.get("wheel_sha256", "")) and
         re.fullmatch(r"[0-9a-f]{64}", rebuilt.get("payload_sha256", "")), "sdist rebuild record differs")
    rebuilt_wheel = folder / "normalized-sdist-wheel" / built["wheel"]["name"]
    need(digest(rebuilt_wheel) == rebuilt["wheel_sha256"] and
         sha256(canonical(wheel_payload(rebuilt_wheel))).hexdigest() == rebuilt["payload_sha256"] == wheel_payload_sha256,
         "reconstructed wheel bytes or full payload differ from the original release wheel")
    reference = None
    for route in ROUTES:
        raw = folder / route
        identity = read(raw / "identity.json")
        validate_identity(identity, app, policy)
        suite = read(raw / "suite/suite.json")
        need(suite.get("expected_prefix") == identity["prefix"] and
             all(Path(path).is_relative_to(Path(identity["location"]).parent)
                 for path in suite.get("package_origins", {}).values()),
             "installed suite and package identity disagree")
        suite_summary = validate_suite(suite, selected, installed=True)
        cases = validate_cases(raw / "cases", examples)
        walkthrough = validate_walkthrough(read(raw / "walkthrough.json"), identity)
        expected = {"wheel_sha256": built["wheel"]["sha256"] if route == ROUTES[0] else rebuilt["wheel_sha256"],
                    "research": validate_research(raw / "research", policy),
                    "suite": suite_summary, "cases": cases, "walkthrough": walkthrough,
                    "pip_check": True, "governance_entry_point": True}
        need(report["installed"][route] == expected, "route summary differs from raw qualification: " + route)
        if reference is None:
            reference = cases
        need(cases == reference, "literal outputs differ across distribution routes")
    return {"platform": platform, "source_suite": source_summary,
            "installed_suites": {route: report["installed"][route]["suite"] for route in ROUTES},
            "qualification_sha256": digest(folder / "qualification.json"), "cases": reference,
            "sdist_rebuild": rebuilt, "example_executions": report["example_executions"]}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--python", default=sys.executable)
    parser.add_argument("--platform", choices=PLATFORMS)
    parser.add_argument("--wheelhouse", type=Path, help="optional pre-provisioned offline hash-locked wheels")
    args = parser.parse_args(argv)
    try:
        report = qualify(args.repo, args.build, args.output, python=args.python, platform=args.platform,
                         wheelhouse=args.wheelhouse)
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        print(json.dumps({"status": "FAILED_OR_BLOCKED", "error": str(exc)}), file=sys.stderr)
        return 2
    print(json.dumps({key: report[key] for key in ("status", "source", "version", "platform", "example_executions")},
                     indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
