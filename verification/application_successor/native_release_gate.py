#!/usr/bin/env python3
"""Owner-activated release gate for the final native application scope.

The original numeric gate remains available at release_gate.py. This gate
authenticates the same manual workflow and sole publishing job, joins two
actual platforms and two installed routes, and re-derives their evidence.
It publishes exactly the wheel, sdist, SHA256SUMS and release-manifest.json.

The separate receive command executes each registered generated Lean subject
once after all four routes agree. Its result remains a detached compiler
observation and cannot activate this release or the full portfolio certificate.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import urllib.error

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import native_installed_qualification as native
import release_gate as historical
from check_installed_package import APP_REL, check_builds, source_identity
from verification.research.unified_installed_qualification import receiving_replays, run_bounded

FORMAT = "Permansson.App.NativeReleaseManifest.v1"
REPOSITORY = historical.REPOSITORY
PLATFORM_JOBS = {
    "linux-x86_64-cpython-3.12": ("release-qualify-py312", "qualification-linux-cpython-3.12"),
    "linux-x86_64-cpython-3.13": ("release-qualify-py313", "qualification-linux-cpython-3.13"),
}


def joined_qualification(repo, folders, source, built, *, wheel_payload_sha256):
    native.need(set(folders) == set(native.PLATFORMS), "both native platforms are required exactly once")
    records, reference, payload = {}, None, None
    for platform in native.PLATFORMS:
        record = native.validate_report(repo, folders[platform], platform, source, built,
                                        wheel_payload_sha256=wheel_payload_sha256)
        if reference is None:
            reference = record["cases"]
            payload = record["sdist_rebuild"]
        native.need(record["cases"] == reference, "literal outputs differ across the four installed routes")
        native.need(record["sdist_rebuild"] == payload, "normalized sdist wheel differs across Python platforms")
        records[platform] = {key: value for key, value in record.items() if key != "cases"}
    return records, reference


def release_subject(policy, built):
    return {"format": "Permansson.App.NativeReleaseSubject.v1", "package": policy["package"],
            "version": policy["version"], "scope": policy["scope"],
            "distributions": {kind: built[kind] for kind in ("wheel", "sdist")},
            "platforms": policy["platforms"], "distribution_routes": policy["distribution_routes"],
            "research_operations": policy["research_operations"],
            "native_profiles": policy["native_profiles"], "legacy_exact_profile_ids": policy["legacy_exact_profile_ids"]}


def check_versioned_build(policy, built):
    stem = policy["package"].replace("-", "_") + "-" + policy["version"]
    native.need(built["wheel"]["name"] == stem + "-py3-none-any.whl" and
                built["sdist"]["name"] == stem + ".tar.gz", "distribution filenames differ from the final package")


def gate(repo, api, run_id, attempt, inputs, output):
    repo, output = repo.resolve(), output.absolute()
    native.need(not output.exists() and not output.is_relative_to(repo) and output.parent.is_dir(),
                "gated output must be new and outside source")
    policy = native.load_policy(repo)
    source = source_identity(repo)
    historical.check_checkout(repo, source["commit"])
    native.need(inputs.get("version") == policy["version"], "dispatch did not confirm the exact final version")
    activation = historical.authenticate_run(api, run_id, attempt, source["commit"], policy["release_authority"]["owner"])
    with tempfile.TemporaryDirectory(prefix="permansson-native-gate-") as temporary:
        artifacts = historical.fetch_artifacts(api, run_id,
                                               [historical.BUILD_ARTIFACT, *[row[1] for row in PLATFORM_JOBS.values()]],
                                               Path(temporary))
        build = artifacts[historical.BUILD_ARTIFACT]["path"]
        built = check_builds(build, source)
        check_versioned_build(policy, built)
        folders = {platform: artifacts[name]["path"] for platform, (_, name) in PLATFORM_JOBS.items()}
        payload = native.verify_payload(build / "one" / built["wheel"]["name"], repo / APP_REL, policy["version"])
        qualifications, cases = joined_qualification(repo, folders, native.source_binding(source), built,
                                                   wheel_payload_sha256=sha256(native.canonical(payload)).hexdigest())
        for platform, (job, artifact) in PLATFORM_JOBS.items():
            qualifications[platform].update(artifact_id=artifacts[artifact]["id"],
                                            artifact_digest=artifacts[artifact]["digest"],
                                            job_id=activation["jobs"][job])
        subject = release_subject(policy, built)
        manifest = {
            "format": FORMAT, "status": "QUALIFIED_OWNER_ACTIVATED",
            "package": policy["package"], "version": policy["version"],
            "tag": "permansson-app-v" + policy["version"],
            "source": {"repository": REPOSITORY, **native.source_binding(source)},
            "scope": policy["scope"], "policy": {"path": native.POLICY_REL, "sha256": native.digest(repo / native.POLICY_REL)},
            "release_authority": policy["release_authority"],
            "activation": {key: activation[key] for key in ("run_id", "attempt", "event", "actor", "triggering_actor",
                                                            "workflow", "branch")},
            "subject": subject, "subject_sha256": sha256(native.canonical(subject)).hexdigest(),
            "distributions": {"wheel": built["wheel"], "sdist": built["sdist"], "build_tools": built["build_tools"],
                              "source_date_epoch": built["source_date_epoch"],
                              "build_artifact_digest": artifacts[historical.BUILD_ARTIFACT]["digest"],
                              "build_job_id": activation["jobs"][historical.BUILD_JOB[0]]},
            "qualification": qualifications,
            "coverage": {"research_operations": len(policy["research_operations"]),
                         "research_example_executions": 4 * len(policy["research_operations"]),
                         "research_catalogue_sha256": sha256(native.canonical(policy["research_operations"])).hexdigest(),
                         "legacy_exact_profiles": len(policy["legacy_exact_profile_ids"]),
                         "native_profiles": len(policy["native_profiles"]),
                         "native_profile_mode_pairs": sum(len(v["modes"]) for v in policy["native_profiles"].values()),
                         "literal_examples": len(cases), "installed_routes": 4, "example_executions": 4 * len(cases),
                         "literal_outputs_sha256": sha256(native.canonical(cases)).hexdigest()},
            "claims": native.CLAIMS, "limitations": policy["limitations"],
        }
        native.need(source_identity(repo) == source, "release source changed during gate execution")
        output.mkdir()
        (output / "dist").mkdir()
        for kind in ("wheel", "sdist"):
            shutil.copyfile(build / "one" / built[kind]["name"], output / "dist" / built[kind]["name"])
        native.write(output / "release-manifest.json", manifest)
        (output / "SHA256SUMS").write_bytes(checksums(manifest, (output / "release-manifest.json").read_bytes()))
        (output / "release-notes.md").write_text(release_notes(manifest), encoding="utf-8")
    return manifest


def checksums(manifest, manifest_bytes):
    rows = [(manifest["distributions"][kind]["sha256"], manifest["distributions"][kind]["name"])
            for kind in ("wheel", "sdist")]
    rows.append((sha256(manifest_bytes).hexdigest(), "release-manifest.json"))
    return "".join(f"{pin}  {name}\n" for pin, name in rows).encode()


def release_notes(manifest):
    c = manifest["coverage"]
    patch = ""
    if manifest["version"] == "0.4.1":
        patch = ("This patch fixes receipt checks that could accept an invalid metric, a reordered state axis, "
                 "incorrect witness dimensions or a boolean in place of a number. It also checks the original "
                 "intervention and risk inputs and reports missing transport fields as validation errors.\n\n"
                 "Recheck saved receipts with their original requests before relying on them. "
                 "Keep the original files for comparison. The request formats and example catalogue are unchanged.\n\n")
    return (f"Permansson application {manifest['version']} — native engineering release.\n\n"
            f"{patch}"
            f"The distribution retains {c['legacy_exact_profiles']} compatible finite numeric profiles and provides "
            f"{c['native_profiles']} versioned native profiles ({c['native_profile_mode_pairs']} profile/mode pairs). "
            f"The research interface provides {c['research_operations']} checked operations. "
            "Run `permansson-native --research-list` to explore them. "
            "The interfaces overlap.\n\n"
            f"- Built from commit `{manifest['source']['commit']}`.\n"
            "- Qualified on Linux x86_64 with CPython 3.12 and 3.13.\n"
            f"- Both installation routes passed on both platforms with "
            f"{c['literal_examples']} literal examples, {c['example_executions']} V2 example executions, plus {c['research_example_executions']} research example executions.\n"
            "- Every installed suite uses installed imports. Named checkout-only methods passed against the same source.\n"
            f"- Activated by {manifest['activation']['actor']} in workflow run {manifest['activation']['run_id']}.\n\n"
            "Install the wheel and use `permansson-app`, `permansson-native`, or `permansson-governance`. "
            "Download all four assets and run `sha256sum -c SHA256SUMS` to check the wheel, sdist and manifest.\n\n"
            "Generated Lean source remains `NOT_EXECUTED` in this release workflow. The release grants no "
            "independent security or mathematical acceptance, empirical identification, aggregate process "
            "containment or external provider admission. The historical full portfolio certificate remains separate.\n")


def verify_published(api, tag, manifest_path):
    raw = manifest_path.read_bytes()
    manifest = native.read(manifest_path)
    native.need(manifest.get("format") == FORMAT and manifest.get("tag") == tag and
                manifest.get("claims") == native.CLAIMS, "manifest is for another tag or release scope")
    obj = api.json("/git/ref/tags/" + tag).get("object") or {}
    if obj.get("type") == "tag":
        obj = api.json("/git/tags/" + obj["sha"]).get("object") or {}
    native.need(obj.get("type") == "commit" and obj.get("sha") == manifest["source"]["commit"],
                "published tag points to another source")
    release = api.json("/releases/tags/" + tag)
    native.need(release.get("draft") is False, "release is not published")
    expected = {manifest["distributions"][kind]["name"]: manifest["distributions"][kind]["sha256"]
                for kind in ("wheel", "sdist")}
    expected.update({"release-manifest.json": sha256(raw).hexdigest(),
                     "SHA256SUMS": sha256(checksums(manifest, raw)).hexdigest()})
    assets = release.get("assets") or []
    native.need(sorted(a.get("name") for a in assets) == sorted(expected), "published asset set differs")
    for asset in assets:
        blob = api.bytes(f"/releases/assets/{asset['id']}", accept="application/octet-stream")
        native.need(sha256(blob).hexdigest() == expected[asset["name"]], "published asset differs: " + asset["name"])
    return {"status": "VERIFIED", "tag": tag, "commit": manifest["source"]["commit"], "assets": sorted(expected)}



def inspect_qualification(repo, build, folders):
    """Verify local four-route observations without activating a release."""
    repo, build = repo.resolve(), build.resolve()
    policy = native.load_policy(repo)
    source = source_identity(repo)
    native.need(source["clean"], "qualification inspection requires the same clean source")
    built = check_builds(build, source)
    check_versioned_build(policy, built)
    payload = native.verify_payload(build / "one" / built["wheel"]["name"], repo / APP_REL, policy["version"])
    records, cases = joined_qualification(repo, folders, native.source_binding(source), built,
                                          wheel_payload_sha256=sha256(native.canonical(payload)).hexdigest())
    return {"format": "Permansson.App.NativeQualificationInspection.v1",
            "status": "FOUR_INSTALLED_ROUTES_VERIFIED", "source": native.source_binding(source),
            "subject": release_subject(policy, built), "qualification": records,
            "research_operations": len(policy["research_operations"]),
            "research_example_executions": 4 * len(policy["research_operations"]),
            "example_executions": 4 * len(cases), "literal_examples": len(cases),
            "literal_outputs_sha256": sha256(native.canonical(cases)).hexdigest(),
            "claims": native.CLAIMS, "release_authorized": False, "hosted_execution_authenticated": False}


def receive(repo, build, folders, output, *, python, wheelhouse, compiler, compiler_sha256):
    """Detached subject-specific compiler observations after four-route agreement."""
    repo, build, output = repo.resolve(), build.resolve(), output.absolute()
    native.need(not output.exists() and not output.is_relative_to(repo) and output.parent.is_dir(),
                "receiving output must be new and outside source")
    policy = native.load_policy(repo)
    source = source_identity(repo)
    native.need(source["clean"], "receiving requires the same clean final source")
    built = check_builds(build, source)
    check_versioned_build(policy, built)
    payload = native.verify_payload(build / "one" / built["wheel"]["name"], repo / APP_REL, policy["version"])
    _, cases = joined_qualification(repo, folders, native.source_binding(source), built,
                                    wheel_payload_sha256=sha256(native.canonical(payload)).hexdigest())
    compiler = compiler.resolve(strict=True)
    native.need(compiler.name == "lean" and native.digest(compiler) == compiler_sha256,
                "selected Lean executable differs from the pinned compiler")
    env = native.environment(repo, wheelhouse.resolve(strict=True))
    examples = native.read(repo / APP_REL / native.DATA / native.EXAMPLES)
    output.mkdir()
    try:
        with tempfile.TemporaryDirectory(prefix="permansson-native-receive-") as temporary:
            reference = Path(temporary)
            vpy = native.fresh_environment(python, reference / "venv", repo / APP_REL, env)
            run_bounded([vpy, "-I", "-m", "pip", "install", "--no-index", "--no-deps",
                         build / "one" / built["wheel"]["name"]], cwd=reference, env=env)
            origin = folders[native.PLATFORMS[0]] / native.ROUTES[0] / "cases"
            for path in origin.iterdir():
                shutil.copyfile(path, reference / path.name)
            observed = receiving_replays(reference, examples, repo, compiler, compiler_sha256,
                                          output / "subjects", head=source["commit"], tree=source["tree"])
        native.need(source_identity(repo) == source, "receiving source changed during compiler execution")
        report = {"format": "Permansson.App.NativeReceivingObservations.v1",
                  "status": "REGISTERED_LITERAL_SUBJECTS_EXECUTED", "source": native.source_binding(source),
                  "compiler_executable_sha256": compiler_sha256, "subject": release_subject(policy, built),
                  "literal_outputs_sha256": sha256(native.canonical(cases)).hexdigest(),
                  "observations": observed, "compiler_executions_per_registered_literal_subject": 1,
                  "release_authorized": False, "independent_acceptance": False,
                  "aggregate_containment_qualified": False, "hosted_execution_authenticated": False}
        native.write(output / "receiving-observations.json", report)
        return report
    except BaseException as exc:
        native.write(output / "failure.json", {"status": "FAILED_OR_BLOCKED", "error": str(exc)[:3000],
                                                 "source": native.source_binding(source)})
        raise


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    fetch = sub.add_parser("fetch")
    fetch.add_argument("--run-id", type=int, required=True)
    fetch.add_argument("--name", required=True)
    fetch.add_argument("--output", type=Path, required=True)
    g = sub.add_parser("gate")
    g.add_argument("--repo", type=Path, default=ROOT)
    g.add_argument("--run-id", type=int, required=True)
    g.add_argument("--attempt", type=int, required=True)
    g.add_argument("--event-file", type=Path, required=True)
    g.add_argument("--output", type=Path, required=True)
    verify = sub.add_parser("verify-published")
    verify.add_argument("--tag", required=True)
    verify.add_argument("--manifest", type=Path, required=True)
    inspect = sub.add_parser("inspect")
    inspect.add_argument("--repo", type=Path, default=ROOT)
    inspect.add_argument("--build", type=Path, required=True)
    inspect.add_argument("--qualification-py312", type=Path, required=True)
    inspect.add_argument("--qualification-py313", type=Path, required=True)
    r = sub.add_parser("receive")
    r.add_argument("--repo", type=Path, default=ROOT)
    r.add_argument("--build", type=Path, required=True)
    r.add_argument("--qualification-py312", type=Path, required=True)
    r.add_argument("--qualification-py313", type=Path, required=True)
    r.add_argument("--python", default=sys.executable)
    r.add_argument("--wheelhouse", type=Path, required=True)
    r.add_argument("--compiler", type=Path, required=True)
    r.add_argument("--compiler-sha256", required=True)
    r.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        if args.command == "inspect":
            result = inspect_qualification(args.repo, args.build,
                                           dict(zip(native.PLATFORMS, (args.qualification_py312.resolve(),
                                                                      args.qualification_py313.resolve()))))
        elif args.command == "receive":
            result = receive(args.repo, args.build,
                             dict(zip(native.PLATFORMS, (args.qualification_py312.resolve(), args.qualification_py313.resolve()))),
                             args.output, python=args.python, wheelhouse=args.wheelhouse,
                             compiler=args.compiler, compiler_sha256=args.compiler_sha256)
            result = {key: result[key] for key in ("status", "source", "compiler_executions_per_registered_literal_subject")}
        else:
            api = historical._api_from_env()
            if args.command == "fetch":
                result = historical.fetch_one(api, args.run_id, args.name, args.output)
            elif args.command == "verify-published":
                result = verify_published(api, args.tag, args.manifest)
            else:
                result = gate(args.repo, api, args.run_id, args.attempt,
                              native.read(args.event_file).get("inputs") or {}, args.output)
                result = {key: result[key] for key in ("status", "package", "version", "tag", "source", "coverage")}
    except (ValueError, KeyError, OSError, subprocess.SubprocessError, historical.GateError) as exc:
        print(json.dumps({"status": "FAILED_OR_BLOCKED", "error": str(exc)}), file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
