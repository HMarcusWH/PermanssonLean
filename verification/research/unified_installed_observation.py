"""Observe installed artifacts without invoking or weakening full qualify().

This diagnostic phase runner records actual clean builds, isolated imports,
complete application suites and literal candidate replays. Failures are retained
per phase so a failed suite cannot conceal an unrelated packaging defect. It
never invokes Lean, the historical generalized gate, or release publication.
It is not a replacement for unified_installed_qualification.qualify().
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import sys
import traceback

from verification.research import unified_installed_qualification as q
from verification.research.successor_release_candidate import (
    extract_sdist, interpreter_identity, wheel_payload,
)

NOT_EXECUTED = {
    "receiving_lean": "NOT_EXECUTED",
    "historical_generalized_full_gate": "NOT_EXECUTED",
    "full_unified_qualification": "NOT_EXECUTED",
    "hosted_execution_authentication": "NOT_EXECUTED",
    "release_gate": "NOT_EXECUTED",
}


def pin(path):
    path = Path(path)
    return {"path": str(path), "sha256": q.digest(path), "bytes": path.stat().st_size}


def suite_summary(path):
    if not path.is_file():
        return {"status": "NOT_EXECUTED", "reason": "No completed suite outcome file"}
    data = q.decode(path.read_bytes())
    outcomes = data.get("outcomes", {})
    return {**pin(path), "ran": data.get("ran"),
            "discovered": len(data.get("discovered", [])),
            "excluded": data.get("excluded", []),
            "counts": {status: sum(v == status for v in outcomes.values())
                       for status in sorted(set(outcomes.values()))},
            "nonpass_methods": {k: v for k, v in outcomes.items() if v != "PASS"},
            "loader_errors": data.get("loader_errors", [])}


class Observation:
    def __init__(self, output, source):
        self.output = output
        self.report = {
            "format": "Permansson.PartialArtifactObservation.v2",
            "status": "PARTIAL_ARTIFACT_OBSERVATION", "source": source,
            "authority": dict(q.AUTHORITY), "unexecuted_gates": dict(NOT_EXECUTED),
            "independent_mathematical_acceptance": False,
            "phases": {}, "installed": {},
        }
        self.save()

    def save(self):
        (self.output / "observation.json").write_text(
            json.dumps(self.report, sort_keys=True, indent=2) + "\n")

    def phase(self, name, operation):
        self.report["phases"][name] = {"status": "RUNNING"}
        self.save()
        try:
            value = operation()
        except Exception as exc:
            self.report["phases"][name] = {
                "status": "FAIL", "exception_type": type(exc).__name__,
                "message": str(exc)[:6000], "traceback": traceback.format_exc()[-8000:],
            }
            self.save()
            print(name + ": FAIL", flush=True)
            return None
        self.report["phases"][name] = {"status": "PASS"}
        self.save()
        print(name + ": PASS", flush=True)
        return value


def observe_route(observer, route, platform, python, wheel, app, folder,
                  repo, wheelhouse, version, source_suite, registry, examples):
    folder.mkdir(parents=True)
    label = route + "/" + platform
    row = {"status": "PARTIAL_ARTIFACT_OBSERVATION", "wheel": pin(wheel),
           "interpreter": interpreter_identity(Path(python)), "cases": {}}
    observer.report["installed"][label] = row
    observer.save()
    vpy = observer.phase(label + "/environment", lambda: q.fresh_environment(
        python, folder / "venv", app, wheelhouse))
    if vpy is None:
        return
    env = q.safe_environment(wheelhouse, repo)
    def install():
        q.run_bounded([sys.executable, "-I", "-m", "pip", "--python", vpy,
                       "install", "--no-index", "--no-deps", wheel],
                      cwd=folder, env=env, log=folder / "install.log")
        q.run_bounded([sys.executable, "-I", "-m", "pip", "--python", vpy, "check"],
                      cwd=folder, env=env, log=folder / "pip-check.log")
        return True
    if observer.phase(label + "/install", install) is None:
        return
    def probe():
        code = '''import json,sys
from pathlib import Path
from hashlib import sha256
from importlib.metadata import version
import permansson_app
from permansson_app.candidate_registry_v2 import registry
root=Path(permansson_app.__file__).resolve().parent
print(json.dumps({'location':str(root/'__init__.py'),'prefix':sys.prefix,
'version':version('permansson-application-successor-recovery'),
'module_version':permansson_app.__version__,'registry':registry(),
'resources':{p.relative_to(root).as_posix():sha256(p.read_bytes()).hexdigest()
for p in (root/'data').rglob('*') if p.is_file()},
'examples':json.loads((root/'data/successor_candidate_examples.v2.json').read_bytes())}))'''
        raw = q.run_bounded([vpy, "-I", "-B", "-c", code], cwd=folder, env=env,
                            log=folder / "identity.json")
        identity = q.decode(raw)
        q.verify_package_location(identity["location"], identity["prefix"], repo)
        q.need(identity["version"] == identity["module_version"] == version,
               "Installed version differs from candidate overlay")
        q.need(identity["registry"] == registry and identity["examples"] == examples,
               "Installed registry/fixture differs")
        resources = {p.relative_to(app / "src/permansson_app").as_posix(): q.digest(p)
                     for p in (app / "src/permansson_app/data").rglob("*") if p.is_file()}
        q.need(identity["resources"] == resources, "Installed resources differ")
        return identity
    identity = observer.phase(label + "/identity", probe)
    if identity is None:
        return
    row["identity"] = identity
    mirror = folder / "test-mirror"
    shutil.copytree(app, mirror)
    for path in (mirror / "src/permansson_app").rglob("*.py"):
        path.unlink()
    installed_suite = observer.phase(label + "/suite", lambda: q.run_suite(
        vpy, mirror, folder / "suite", repo, installed_prefix=folder / "venv"))
    row["suite"] = suite_summary(folder / "suite/suite.json")
    if source_suite is not None and installed_suite is not None:
        row["suite_contract"] = observer.phase(label + "/suite-contract",
            lambda: q.validate_suite(source_suite, installed_suite, repo=repo))
    else:
        row["suite_contract"] = {"status": "NOT_EXECUTED",
                                 "reason": "A complete source or installed suite did not pass"}
    # Literal replay is independently observable even after a suite failure.
    # A pass here never changes the failed suite outcome or gate status.
    for name, request in q.verify_cases(examples, registry).items():
        def replay():
            req, receipt, checked = (folder / (name + suffix)
                                     for suffix in (".request", ".receipt", ".checked"))
            req.write_text(json.dumps(request, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n")
            selector = [vpy, "-I", "-B", "-m", "permansson_app.successor_candidate_v2", req]
            q.run_bounded([*selector, receipt], cwd=folder, env=env,
                          log=folder / (name + ".produce.log"))
            q.run_bounded([*selector, checked, "--verify", receipt], cwd=folder, env=env,
                          log=folder / (name + ".verify.log"))
            result = q.verify_literal_replay(req.read_bytes(), receipt.read_bytes(), checked.read_bytes())
            value = q.decode(receipt.read_bytes())
            if "generated_source" in value:
                (folder / (name + ".lean")).write_text(value["generated_source"])
            return result
        result = observer.phase(label + "/fixture/" + name, replay)
        row["cases"][name] = {"status": "PASS", "literal": result} if result is not None else {"status": "FAIL"}
        observer.save()


def observe(repo, interpreters, builder, wheelhouse, output, *, head, tree, historical_observation=None):
    repo, wheelhouse = (Path(p).resolve(strict=True) for p in (repo, wheelhouse))
    builder = Path(builder).absolute()
    q.need(not output.exists() and not output.resolve().is_relative_to(repo),
           "Observation output must be new and outside source")
    q.need(wheelhouse.is_dir() and all(p.is_file() and not p.is_symlink() for p in wheelhouse.iterdir()),
           "Preprovisioned regular-file wheelhouse required")
    source = q.source_identity(repo, head, tree)
    matrix = q.validate_matrix([interpreter_identity(Path(p)) for p in interpreters])
    scope = q.validate_scope(q.decode((repo / q.SCOPE).read_bytes()), repo)
    q.validate_platform_matrix(q.decode((repo / q.MATRIX).read_bytes()))
    output.mkdir(parents=True)
    obs = Observation(output, source)
    obs.report.update(interpreters=matrix, builder=interpreter_identity(builder),
                      helper_sources=[pin(Path(__file__)), pin(Path(q.__file__))],
                      wheelhouse=[pin(p) for p in sorted(wheelhouse.iterdir())])
    if historical_observation:
        historical = q.decode(Path(historical_observation).read_bytes())
        q.need(historical.get("status") == "PARTIAL_ARTIFACT_OBSERVATION" and
               historical["source"]["commit"] == q.ANCHOR and
               historical["source"]["tree"] == q.ANCHOR_TREE,
               "Historical observation is not the exact separate anchor")
        obs.report["historical_application_observation"] = pin(historical_observation)
        obs.report["historical_observation_authority"] = "LOCAL_SELF_PRODUCED_NOT_AUTHENTICATED"
    obs.save()
    app = repo / q.APP_REL
    source_suite = obs.phase("source-suite", lambda: q.run_suite(builder, app, output / "source-suite", repo))
    obs.report["source_suite"] = suite_summary(output / "source-suite/suite.json")
    overlay = output / "source-overlay"
    source_files = q.copy_tracked_app(repo, head, overlay)
    metadata = q.apply_version_overlay(overlay, head)
    q.verify_overlay_files(overlay, source_files, metadata)
    version = metadata["candidate_version"]
    obs.report.update(version_overlay=metadata, tracked_application_files_sha256=source_files)
    env = q.safe_environment(wheelhouse, repo)
    builds = []
    for label in ("one", "two"):
        def build():
            dest = output / "build" / label
            q.run_bounded([builder, "-I", overlay / "scripts/build_distributions.py", "--output", dest,
                           "--python", builder, "--epoch", str(source["commit_time"])],
                          cwd=output, env=env, timeout=1200, log=output / ("build-" + label + ".log"))
            return q.decode((dest / "distributions.json").read_bytes())
        builds.append(obs.phase("candidate-build-" + label, build))
    obs.report["builds"] = builds
    obs.save()
    if any(build is None for build in builds):
        return obs.report
    return finish_built_observation(obs, repo, builder, wheelhouse, output, source, matrix,
                                    builds, overlay, version, source_suite, scope, head, tree)


def finish_built_observation(obs, repo, builder, wheelhouse, output, source, matrix, builds, overlay, version, source_suite, scope, head, tree):
    for field in ("wheel", "sdist", "build_tools", "source_date_epoch"):
        q.need(builds[0][field] == builds[1][field], "Repeat candidate build differs: " + field)
    obs.report["two_candidate_builds_byte_identical"] = True
    wheel, sdist = (output / "build/one" / builds[0][kind]["name"] for kind in ("wheel", "sdist"))
    q.verify_version(version, head)
    payload = obs.phase("candidate-payload", lambda: q.verify_payload(wheel, overlay, version))
    if payload is None:
        return obs.report
    env = q.safe_environment(wheelhouse, repo)
    rebuilt = []
    for index in range(2):
        def rebuild():
            folder = output / ("sdist-rebuild-" + str(index))
            folder.mkdir()
            project = extract_sdist(sdist, folder / "source", builds[0]["sdist"]["sha256"])
            q.run_bounded([builder, "-I", "-m", "build", "--wheel", "--no-isolation", "--outdir", folder / "wheel", project],
                          cwd=folder, env={**env, "SOURCE_DATE_EPOCH": str(source["commit_time"])},
                          timeout=1200, log=folder / "build.log")
            files = list((folder / "wheel").glob("*.whl"))
            q.need(len(files) == 1, "Ambiguous rebuilt wheel")
            return files[0]
        rebuilt.append(obs.phase("normalized-sdist-build-" + str(index), rebuild))
    obs.report["artifacts"] = {"builder_wheel": pin(wheel), "normalized_sdist": pin(sdist)}
    if all(p is not None for p in rebuilt):
        q.need(q.digest(rebuilt[0]) == q.digest(rebuilt[1]) and
               wheel_payload(rebuilt[0]) == payload == wheel_payload(rebuilt[1]),
               "Normalized-sdist wheel is nondeterministic or its payload differs")
        obs.report["two_normalized_sdist_wheels_byte_identical"] = True
        obs.report["normalized_sdist_full_payload_matches_builder_wheel"] = True
        obs.report["artifacts"]["normalized_sdist_wheel"] = pin(rebuilt[0])
    registry = q.decode((overlay / "src/permansson_app" / q.REGISTRY).read_bytes())
    examples = q.decode((overlay / "src/permansson_app" / q.EXAMPLES).read_bytes())
    q.need(registry["profiles"] == scope["candidate_profiles"], "Registry/policy mismatch")
    obs.report["registered_profiles"] = len(registry["profiles"])
    obs.report["literal_examples"] = len(q.verify_cases(examples, registry))
    for route, distribution in zip(q.ROUTES, (wheel, rebuilt[0])):
        if distribution is None:
            continue
        for platform in q.PLATFORMS:
            obs.phase("route/" + route + "/" + platform, lambda: observe_route(
                obs, route, platform, matrix[platform]["path"], distribution, overlay,
                output / route / platform, repo, wheelhouse, version, source_suite, registry, examples))
    rows = list(obs.report["installed"].values())
    expected_cases = set(examples["cases"])
    complete = len(rows) == 4 and all(set(r["cases"]) == expected_cases and
               all(v["status"] == "PASS" for v in r["cases"].values()) for r in rows)
    obs.report["four_route_literal_agreement"] = bool(complete and all(
        r["cases"] == rows[0]["cases"] for r in rows[1:]))
    obs.report["source_after"] = q.source_identity(repo, head, tree)
    obs.report["source_unchanged"] = obs.report["source_after"] == source
    obs.report["phase_failure_count"] = sum(v["status"] == "FAIL" for v in obs.report["phases"].values())
    obs.save()
    return obs.report


def resume_built_observation(repo, builder, wheelhouse, output, *, head, tree):
    """Resume exact already-observed artifacts after a recorded checker repair.

    This is still only partial observation. Input hashes, source identity,
    source-suite outcomes, the version overlay and both builds are rechecked.
    No previous failing report is overwritten; it remains a bound predecessor.
    """
    repo = Path(repo).resolve(strict=True)
    builder, wheelhouse = Path(builder).absolute(), Path(wheelhouse).resolve(strict=True)
    source = q.source_identity(repo, head, tree)
    previous = output / "observation.json"
    data = q.decode(previous.read_bytes())
    q.need(data.get("status") == "PARTIAL_ARTIFACT_OBSERVATION" and data["source"] == source and
           data["authority"] == q.AUTHORITY and data["unexecuted_gates"] == NOT_EXECUTED,
           "Resume input has another source, status or authority")
    q.need(not data["installed"], "Resume requires no prior installed route; use a new observation for replay")
    saved = output / "observation_before_checker_correction.json"
    q.need(not saved.exists(), "Only one explicit resume is allowed per observation directory")
    shutil.copyfile(previous, saved)
    obs = Observation.__new__(Observation)
    obs.output, obs.report = output, data
    obs.report["resumed_from"] = pin(saved)
    obs.report["resumed_checker_sources"] = [pin(Path(__file__)), pin(Path(q.__file__))]
    obs.report["checker_correction"] = {
        "kind": "REQUIRES_PYTHON_CONSTRAINT_ORDER_NORMALIZATION",
        "original_failure_preserved": True,
        "requirement": "Same parsed SpecifierSet; removed or widened bounds still fail",
        "application_source_changed": False,
    }
    scope = q.validate_scope(q.decode((repo / q.SCOPE).read_bytes()), repo)
    matrix = q.validate_matrix([interpreter_identity(Path(r["path"])) for r in data["interpreters"].values()])
    q.need(matrix == data["interpreters"], "Interpreter identity changed before resume")
    suite_path = output / "source-suite/suite.json"
    q.need(q.digest(suite_path) == data["source_suite"]["sha256"], "Previous source-suite bytes changed")
    suite = q.decode(suite_path.read_bytes())
    q.need(not suite["loader_errors"] and not suite["excluded"] and
           set(suite["outcomes"]) == set(suite["discovered"]) and
           all(v == "PASS" for v in suite["outcomes"].values()), "Prior full source suite did not pass")
    overlay = output / "source-overlay"
    q.verify_overlay_files(overlay, data["tracked_application_files_sha256"], data["version_overlay"])
    builds = data["builds"]
    for index, label in enumerate(("one", "two")):
        folder = output / "build" / label
        q.need(q.decode((folder / "distributions.json").read_bytes()) == builds[index], "Build record changed")
        for kind in ("wheel", "sdist"):
            q.need(q.digest(folder / builds[index][kind]["name"]) == builds[index][kind]["sha256"], "Artifact bytes changed")
    obs.save()
    return finish_built_observation(obs, repo, builder, wheelhouse, output, source, matrix, builds,
        overlay, data["version_overlay"]["candidate_version"], suite, scope, head, tree)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--python", required=True, type=Path, action="append")
    parser.add_argument("--builder", required=True, type=Path)
    parser.add_argument("--wheelhouse", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--historical-observation", type=Path)
    parser.add_argument("--resume-built", action="store_true", help="resume exact recorded builds after checker correction")
    args = parser.parse_args()
    if args.resume_built:
        report = resume_built_observation(args.repo, args.builder, args.wheelhouse, args.output,
                                         head=args.head, tree=args.tree)
    else:
        report = observe(args.repo, args.python, args.builder, args.wheelhouse, args.output,
                         head=args.head, tree=args.tree, historical_observation=args.historical_observation)
    print(json.dumps({"status": report["status"], "phase_failure_count": report.get("phase_failure_count"),
                      "release_authorized": False}))


if __name__ == "__main__":
    main()
