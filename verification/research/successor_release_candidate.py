"""Versioned A-09 candidate: replay exact distribution bytes and receiving proof subjects.

This is an evidence producer, not an activation or publishing gate. The historic
release gate, package version, registry and workflows remain unchanged.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]
APP = "apps/permansson/application-successor"
POLICY = ROOT / "research/post_v201/next_integration/successor_release_candidate.v1.json"
ANCHOR = "1c082cc9b96daa8f4746fa7cc98efe3bc76af961"
ANCHOR_TREE = "551c1df8a22aa605aab3badfc85f06742ed1a854"
PARENTS = ("05f9d4896bb37397ac4515c65e75cf73fe148d44",
           "3fdb6b0243c05ae45ffaee34dc9e20478e2ee16b")
PROFILES = {"equilibrium_transport": ["exact"], "history_quotient": ["exact"],
            "ct_uniformization": ["interval"], "identified_model_set": ["exact", "conditional"],
            "theorem_evidence": ["evidence_only"]}
PLATFORMS = ("linux-x86_64-cpython-3.12", "linux-x86_64-cpython-3.13")
CASES = ("r6", "history", "ct_endpoint", "killed", "margin", "conditional", "exact", "evidence")
PROOFS = CASES[:5]
ROUTES = ("builder_wheel", "normalized_sdist_wheel")
AUTHORITY = dict(active_registry_change=False, production_qualified=False,
                 release_authorized=False, independent_acceptance=False, origin_authenticated=False)
MAX_ARCHIVE = 64 * 1024 * 1024
MAX_EXPANDED = 128 * 1024 * 1024
MAX_MEMBERS = 10000
PIN_PATHS = (
    APP + "/pyproject.toml", APP + "/requirements-build.lock", APP + "/scripts/build_distributions.py",
    APP + "/src/permansson_app/data/capabilities.json",
    APP + "/src/permansson_app/data/claim_registry.json",
    APP + "/src/permansson_app/data/schemas/generalized_candidate.v1.schema.json",
    APP + "/src/permansson_app/generalized_candidate.py",
    "verification/application_successor/release_gate.py",
    "verification/research/next_integration_installed.py",
    "verification/research/next_integration_replay.py",
    "verification/research/next_integration_qualification.py",
    "research/post_v201/next_integration/candidate_registry.v1.json",
    "research/post_v201/next_integration/qualification_scope.v1.json",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as f:
        from hashlib import file_digest
        return file_digest(f, "sha256").hexdigest()


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "duplicate JSON key")
        out[key] = value
    return out


def validate_policy(policy):
    require(set(policy) == {"format", "anchor", "profiles", "platforms", "cases",
                            "receiving_cases", "distribution_routes", "input_blobs",
                            "authority", "limitations"}, "unexpected policy fields")
    require(policy["format"] == "Permansson.Research.SuccessorReleaseCandidatePolicy.v1",
            "wrong candidate policy")
    require(policy["anchor"] == dict(commit=ANCHOR, tree=ANCHOR_TREE, parents=list(PARENTS)),
            "wrong merged source anchor")
    require(policy["profiles"] == PROFILES and policy["platforms"] == list(PLATFORMS),
            "candidate mode or platform matrix differs")
    for field, expected in (("cases", CASES), ("receiving_cases", PROOFS),
                            ("distribution_routes", ROUTES)):
        require(policy[field] == list(expected), "missing or altered " + field)
    pins = policy["input_blobs"]
    require(set(pins) == set(PIN_PATHS) and all(isinstance(v, str) and
            re.fullmatch(r"[0-9a-f]{40}", v) for v in pins.values()), "incomplete source pins")
    require(set(policy["authority"]) == set(AUTHORITY) and
            all(v is False for v in policy["authority"].values()), "unauthorized authority")
    require(isinstance(policy["limitations"], list) and bool(policy["limitations"]),
            "scope limitations missing")
    return policy


def verify_registry(registry):
    require(registry["format"] == "Permansson.Research.GeneralizedCandidateRegistry.v1" and
            registry["profiles"] == PROFILES and registry["active_registry_change"] is False and
            registry["production_qualified"] is False and
            registry["entry_point"] == "python -m permansson_app.generalized_candidate" and
            registry["schema_resource"] == "data/schemas/generalized_candidate.v1.schema.json",
            "candidate registry differs from frozen non-active profile matrix")


def verify_source(repo, context, policy):
    anchor = repo.commit(ANCHOR)
    require(anchor.tree == ANCHOR_TREE and anchor.parents == PARENTS, "merged PR154 identity differs")
    repo.run("merge-base", "--is-ancestor", ANCHOR, context.checked_sha)
    require(repo.commit(context.checked_sha).tree == context.checked_tree, "checkout tree differs")
    for path in (APP, ".github/workflows", "PermanssonLean", "PermanssonLean.lean",
                 "application", "release", "archival", "paper", "PermanssonResearch",
                 "PermanssonResearch.lean", "lean-toolchain", "lake-manifest.json"):
        before = repo.run("rev-parse", ANCHOR + ":" + path).decode().strip()
        after = repo.run("rev-parse", context.checked_sha + ":" + path).decode().strip()
        require(before == after, "protected candidate source changed: " + path)
    for path, oid in policy["input_blobs"].items():
        for commit in (ANCHOR, context.checked_sha):
            require(repo.run("rev-parse", commit + ":" + path).decode().strip() == oid,
                    "pinned source changed: " + path)
    verify_registry(json.loads((ROOT / "research/post_v201/next_integration/candidate_registry.v1.json").read_bytes(),
                               object_pairs_hook=unique_object))


def safe_parts(name):
    require(isinstance(name, str) and len(name) <= 1024 and "\\" not in name
            and ":" not in name and "\x00" not in name and not name.startswith("/"),
            "unsafe archive path")
    path = PurePosixPath(name)
    require(path.parts and all(part not in (".", "..") for part in path.parts)
            and path.as_posix() == name.rstrip("/"), "noncanonical archive path")
    return path.parts


def extract_sdist(archive, dest, expected):
    require(archive.stat().st_size <= MAX_ARCHIVE and digest(archive) == expected,
            "sdist bytes differ or exceed budget")
    dest.mkdir()
    roots, seen, size = set(), set(), 0
    with tarfile.open(archive, "r:gz") as source:
        for member in source:
            parts = safe_parts(member.name)
            require(parts not in seen and len(seen) < MAX_MEMBERS, "duplicate or excessive archive members")
            seen.add(parts)
            roots.add(parts[0])
            require(len(roots) == 1 and (member.isdir() or member.isfile()),
                    "sdist has multiple roots or non-regular members")
            target = dest.joinpath(*parts)
            if member.isdir():
                require(member.size == 0, "nonempty directory record")
                target.mkdir(parents=True, exist_ok=True)
            else:
                size += member.size
                require(member.size >= 0 and size <= MAX_EXPANDED, "sdist exceeds extraction budget")
                target.parent.mkdir(parents=True, exist_ok=True)
                with source.extractfile(member) as content, target.open("xb") as out:
                    shutil.copyfileobj(content, out, length=65536)
                require(target.stat().st_size == member.size, "incomplete archive member")
    require(len(roots) == 1, "empty sdist")
    project = dest / next(iter(roots))
    require((project / "pyproject.toml").is_file() and digest(archive) == expected,
            "missing project or changed source archive")
    return project


def wheel_payload(path):
    require(path.stat().st_size <= MAX_ARCHIVE, "wheel exceeds budget")
    files, seen, size = {}, set(), 0
    with zipfile.ZipFile(path) as wheel:
        for member in wheel.infolist():
            parts = safe_parts(member.filename)
            require(parts not in seen and len(seen) < MAX_MEMBERS, "duplicate or excessive wheel members")
            seen.add(parts)
            kind = stat.S_IFMT(member.external_attr >> 16)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "non-regular wheel member")
            if member.is_dir():
                require(member.file_size == 0, "nonempty wheel directory")
                continue
            size += member.file_size
            require(size <= MAX_EXPANDED, "wheel exceeds expansion budget")
            files[member.filename] = sha256(wheel.read(member)).hexdigest()
    require(bool(files), "empty wheel")
    return files


def rebuild_sdist(archive, expected, work, epoch):
    work.mkdir()
    project = extract_sdist(archive, work / "source", expected)
    output = work / "wheel"
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONHOME")}
    env.update(SOURCE_DATE_EPOCH=str(epoch), PIP_NO_INDEX="1")
    result = subprocess.run([sys.executable, "-I", "-m", "build", "--wheel", "--no-isolation",
                             "--outdir", str(output), str(project)], cwd=work, env=env,
                            capture_output=True, timeout=900)
    require(result.returncode == 0, "normalized sdist wheel build failed: " +
            (result.stderr or result.stdout)[-2000:].decode(errors="replace"))
    wheels = list(output.glob("*.whl"))
    require(len(wheels) == 1, "expected exactly one rebuilt wheel")
    require(digest(archive) == expected, "source archive moved during rebuild")
    return wheels[0]


def validate_matrix(rows):
    require(len(rows) == len(PLATFORMS) and {r["platform"] for r in rows} == set(PLATFORMS),
            "expected one real interpreter for each frozen platform")
    return {r["platform"]: r for r in rows}


def interpreter_identity(path):
    probe = ("import json,platform,sys; print(json.dumps(dict("
             "platform=platform.system().lower()+'-'+platform.machine()+'-'+"
             "sys.implementation.name+'-'+str(sys.version_info.major)+'.'+str(sys.version_info.minor),"
             "version=platform.python_version())))")
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONHOME")}
    raw = subprocess.check_output([str(path), "-I", "-c", probe], env=env, timeout=90)
    return {**json.loads(raw), "path": str(path.resolve())}


def collect_cases(folder, result):
    require(set(result["cases"]) == set(CASES), "incomplete installed case list")
    observed = {}
    for case in CASES:
        row = result["cases"][case]
        request, receipt, checked = (folder / (case + suffix) for suffix in
                                     (".request", ".receipt", ".checked"))
        require(receipt.read_bytes() == checked.read_bytes() and
                row["receipt_sha256"] == digest(receipt) and
                row["receipt_bytes"] == receipt.stat().st_size, "installed receipt replay differs: " + case)
        data = {"request_bytes_sha256": digest(request), "receipt_bytes_sha256": digest(receipt),
                "receipt_bytes": receipt.stat().st_size}
        if case in PROOFS:
            source = folder / (case + ".lean")
            require(row["receiving_source_sha256"] == digest(source), "emitted source differs: " + case)
            data["generated_source_sha256"] = digest(source)
        else:
            require("receiving_source_sha256" not in row, "evidence-only result claimed proof source")
        observed[case] = data
    return observed


def verify_receiving(report, context, case):
    require(report["format"] == "Permansson.Research.GeneralizedReceivingExecution.v1" and
            report["mode"] == "receiving_lean" and report["source"] == context and
            report["release_authorized"] is False and report["independent_acceptance"] is False,
            "receiving execution is for another source or authority")
    for field in ("request_bytes_sha256", "receipt_bytes_sha256", "generated_source_sha256"):
        require(report[field] == case[field], "receiving proof subject differs: " + field)
    require(bool(report["declaration_axioms"]) and bool(report["dependency_revisions"]) and
            bool(report["compiler"]) and all(re.fullmatch(r"[0-9a-f]{64}", report[field])
            for field in ("compiler_log_sha256", "build_log_sha256")), "incomplete observed receiving execution")


def qualify(interpreters, output, head, tree):
    # Imports are deferred so policy and archive adversaries run without a Lean toolchain.
    sys.path.insert(0, str(ROOT))
    from verification.integrity.git_objects import GitRepo
    from assurance_qualification import source
    from next_integration_inventory import verify_context
    from next_integration_installed import build, exercise
    from next_integration_replay import replay
    policy_bytes = POLICY.read_bytes()
    policy = validate_policy(json.loads(policy_bytes, object_pairs_hook=unique_object))
    output = output.resolve()
    require(not output.exists() and not output.is_relative_to(ROOT.resolve()), "output must be new and outside checkout")
    matrix = validate_matrix([interpreter_identity(p) for p in interpreters])
    repo = GitRepo(ROOT)
    try:
        ctx = source(repo)
        verify_context(ctx, head, tree)
        verify_source(repo, ctx, policy)
        with tempfile.TemporaryDirectory(prefix="permansson-successor-candidate-") as tmp:
            work = Path(tmp)
            first = build(work / "first", sys.executable)
            second = build(work / "second", sys.executable)
            for record in (first, second):
                require(record["source"]["commit"] == head and record["source"]["tree"] == tree
                        and record["source"]["clean"] is True, "builder source differs")
            for key in ("wheel", "sdist", "source", "build_tools", "source_date_epoch"):
                require(first[key] == second[key], "repeated build differs: " + key)
            for folder, record in ((work / "first", first), (work / "second", second)):
                for key in ("wheel", "sdist"):
                    require(digest(folder / record[key]["name"]) == record[key]["sha256"], "distribution bytes differ")
            direct = work / "first" / first["wheel"]["name"]
            sdist = work / "first" / first["sdist"]["name"]
            rebuilt = [rebuild_sdist(sdist, first["sdist"]["sha256"], work / ("archive-" + str(i)),
                                     first["source_date_epoch"]) for i in range(2)]
            require(rebuilt[0].name == direct.name == rebuilt[1].name and
                    digest(rebuilt[0]) == digest(rebuilt[1]), "normalized archive rebuild not reproducible")
            require(wheel_payload(direct) == wheel_payload(rebuilt[0]), "rebuilt wheel payload differs")
            observed, common, reference = {}, None, None
            for route, wheel in zip(ROUTES, (direct, rebuilt[0])):
                observed[route] = {}
                for platform in PLATFORMS:
                    folder = work / route / platform
                    folder.mkdir(parents=True)
                    result = exercise(matrix[platform]["path"], wheel, folder)
                    require(result["python"] == matrix[platform]["version"], "installed interpreter differs")
                    actual = collect_cases(folder, result)
                    if common is None:
                        common, reference = actual, folder
                    require(actual == common, "installed request, receipt or receiving source differs")
                    observed[route][platform] = {"python": result["python"], "wheel_sha256": digest(wheel),
                                                   "cases": actual}
            receiving = {}
            for case in PROOFS:
                proof = replay(reference / (case + ".request"), reference / (case + ".receipt"), head, tree)
                verify_receiving(proof, asdict(ctx), common[case])
                receiving[case] = proof
            require(source(repo) == ctx and POLICY.read_bytes() == policy_bytes, "source changed during replay")
            verify_source(repo, ctx, policy)
            # Preserve literal evidence; never publish a success report until all checks have run.
            output.mkdir()
            for route, wheel in zip(ROUTES, (direct, rebuilt[0])):
                shutil.copyfile(wheel, output / (route + "-" + wheel.name))
                for platform in PLATFORMS:
                    src = work / route / platform
                    dst = output / route / platform
                    dst.mkdir(parents=True)
                    for case in CASES:
                        for suffix in ((".request", ".receipt", ".checked", ".lean") if case in PROOFS
                                       else (".request", ".receipt", ".checked")):
                            shutil.copyfile(src / (case + suffix), dst / (case + suffix))
            shutil.copyfile(sdist, output / sdist.name)
            report = {"format": "Permansson.Research.SuccessorReleaseCandidateExecution.v1",
                      "source": asdict(ctx), "policy_sha256": sha256(policy_bytes).hexdigest(),
                      "distributions": first, "archive_wheel_sha256": digest(rebuilt[0]),
                      "repeat_builds": 2, "repeat_archive_builds": 2, "installed": observed,
                      "receiving": receiving, "authority": AUTHORITY,
                      "scope": "OBSERVED_SELECTED_SCOPE_ONLY", "limitations": policy["limitations"]}
            with (output / "qualification.json").open("x", encoding="utf-8") as file:
                json.dump(report, file, indent=2, sort_keys=True)
                file.write("\n")
            return report
    finally:
        repo.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python", type=Path, action="append", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    args = parser.parse_args()
    qualify(args.python, args.output, args.head, args.tree)


if __name__ == "__main__":
    main()
