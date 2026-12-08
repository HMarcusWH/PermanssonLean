"""Execute frozen candidate scenarios on the selected clean Git tree and record observed results."""
import argparse
from dataclasses import asdict
from hashlib import file_digest, sha256
import io
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import unittest

from verification.integrity.ci_context import capture_context, require_pr_acceptance
from verification.integrity.git_objects import GitRepo, full_oid

ROOT = Path(__file__).resolve().parents[2]
REGISTRY = ROOT / "research/post_v201/compatibility/provider_assurance.v1.json"
APP = ROOT / "apps/permansson/application-successor"
FORMAT = "Permansson.Research.ProviderAssuranceQualification.v1"


def require(value, message):
    if not value:
        raise ValueError(message)


def file_sha(path):
    with path.open("rb") as handle:
        return file_digest(handle, "sha256").hexdigest()


def read_registry(path=REGISTRY):
    registry = json.loads(path.read_bytes())
    require(registry["format"] == "Permansson.Research.CandidateRegistry.v1", "wrong registry")
    rows = registry["scenarios"]
    names = [r["id"] for r in rows]
    require(names and len(names) == len(set(names)), "duplicate scenario")
    for row in rows:
        require(row["tests"] and len(set(row["tests"])) == len(row["tests"]), "bad mandatory test list")
        require(row["authority"] and row["limits"] and row["dependencies"] and row["platform"],
                "incomplete candidate tuple")
    return registry


def run_tests(names):
    sys.path[:0] = [str(ROOT / "verification/research"), str(APP / "tests"), str(APP / "src")]
    loader = unittest.TestLoader()
    suite = loader.loadTestsFromNames(names)
    actual = [test.id() for group in suite for test in group]
    require(not loader.errors and actual == names, "mandatory test identities or discovery differ: " + str(loader.errors))
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    log = stream.getvalue()
    sys.stderr.write(log)
    require(result.wasSuccessful() and not (result.skipped or result.expectedFailures)
            and result.testsRun == len(names), "mandatory candidate tests did not all pass")
    return {"tests": names, "passed": result.testsRun, "log_sha256": sha256(log.encode()).hexdigest()}


def required_command(cmd, cwd=ROOT, timeout=1200):
    with tempfile.TemporaryFile() as log:
        result = subprocess.run(cmd, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
        if result.returncode:
            log.seek(max(0, log.tell() - 8192))
            raise ValueError(f"{cmd[:4]} failed ({result.returncode}): " + log.read().decode(errors="replace"))
        log.seek(0)
        return file_digest(log, "sha256").hexdigest()


def source(repo):
    entries = repo.run("ls-files", "-v", "-z").split(b"\0")
    require(all(entry.startswith(b"H ") for entry in entries if entry), "hidden qualification source entries")
    require(not repo.run("status", "--porcelain=v1", "--untracked-files=all"), "dirty qualification source")
    return capture_context(repo, repo.run("rev-parse", "HEAD").decode().strip(), os.getenv("GITHUB_EVENT_PATH"))


def compare_pr(repo, current, prior, head, scope, selected):
    require(prior.get("format") == FORMAT and prior.get("scope_sha256") == scope,
            "incompatible candidate report or scenario registry")
    ctx = prior["context"]
    require_pr_acceptance(ctx, head=full_oid(head), base=full_oid(ctx["base_sha"]),
                          synthetic=full_oid(ctx["checked_sha"]))
    merge = repo.commit(ctx["checked_sha"])
    require(merge.parents == (ctx["base_sha"], head) and merge.tree == ctx["checked_tree"] == current.checked_tree,
            "candidate PR and current checkout differ")
    modules = sorted({m for row in selected for m in row["lean_modules"]})
    require(prior.get("modules") == modules and (not modules or
            re.fullmatch(r"[0-9a-f]{64}", prior.get("build_log_sha256") or "")), "missing scoped Lean build")
    results = prior["scenarios"]
    require(isinstance(results, list) and len(results) == len(selected), "wrong PR scenario count")
    for found, expected in zip(results, selected):
        require(found["id"] == expected["id"] and found["status"] == "EXECUTED"
                and set(found.get("lean_probe_logs", {})) == set(expected.get("lean_probes", []))
                and all(re.fullmatch(r"[0-9a-f]{64}", stamp) for stamp in found["lean_probe_logs"].values())
                and found.get("authority") == expected["authority"]
                and found["tests"] == expected["tests"] and type(found["passed"]) is int
                and found["passed"] == len(expected["tests"])
                and re.fullmatch(r"[0-9a-f]{64}", found["log_sha256"]), "incomplete prior scenario")
    return {"origin": "OPERATOR_SUPPLIED_PR_REPORT", "head": head, "synthetic": ctx["checked_sha"],
            "same_tree": True, "rerun_event": current.event}


def qualify(ids=None, prior=None, head=None):
    registry = read_registry()
    scope = file_sha(REGISTRY)
    rows = registry["scenarios"]
    selected = [r for r in rows if ids is None or r["id"] in ids]
    require(ids is None or len(selected) == len(ids), "unknown or repeated scenario")
    require(bool(selected), "empty candidate scope")
    require(platform.system() == "Linux" and platform.machine() == "x86_64" and
            sys.version_info[:2] in ((3, 12), (3, 13)), "outside the frozen platform matrix")
    require((prior is None) == (head is None), "prior PR report and independently selected head are both required")
    repo = GitRepo(ROOT)
    try:
        context = source(repo)
        compared = compare_pr(repo, context, prior, head, scope, selected) if prior is not None else None
        modules = sorted({m for r in selected for m in r["lean_modules"]})
        build = None
        if modules:
            build = required_command(["lake", "build", *["+" + m + ":olean" for m in modules]])
        results = []
        for row in selected:
            audit_logs = {path: required_command(["lake", "env", "lean", path])
                          for path in row.get("lean_probes", [])}
            result = {"lean_probe_logs": audit_logs, **run_tests(row["tests"])}
            results.append({"id": row["id"], "status": "EXECUTED", "authority": row["authority"], **result})
        require(context == source(repo) and scope == file_sha(REGISTRY), "source changed during qualification")
        return {"format": FORMAT, "context": asdict(context), "scope_sha256": scope, "scenarios": results,
                "unselected": [r["id"] for r in rows if r not in selected], "modules": modules,
                "build_log_sha256": build, "python": platform.python_version(), "platform": platform.platform(),
                "comparison": compared, "foreign_native_execution": "REQUIRES_SEPARATE_PROVIDER_REPLAY",
                "independent_acceptance": False, "release_authority": False}
    finally:
        repo.close()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--scenario", action="append")
    cli.add_argument("--compare-pr", type=Path)
    cli.add_argument("--expected-head")
    args = cli.parse_args()
    previous = json.loads(args.compare_pr.read_bytes()) if args.compare_pr else None
    print(json.dumps(qualify(args.scenario, previous, args.expected_head), sort_keys=True))


if __name__ == "__main__":
    main()
