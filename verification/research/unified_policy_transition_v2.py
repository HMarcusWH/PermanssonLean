"""Inactive candidate workflow contract and authenticated artifact intake.

Qualification does not require this policy to activate. The staged workflow is
outside .github/workflows and cannot publish releases or required-check names.
API intake authenticates run/job/attempt/bytes only; it grants no reviewer,
mathematical, empirical or release authority.
"""
from __future__ import annotations

import argparse
import base64
from datetime import datetime
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import tempfile
import zipfile

from verification.research.unified_installed_qualification import (
    ROOT, AREA, APP_REL, ANCHOR, AUTHORITY, PLATFORMS, SCOPE, VERSION_PREFIX,
    ANCHOR_TREE, decode, digest, git, need, sha, source_identity, validate_scope,
)

DIRECTORY = "docs/operations/unified_workflow_candidate/"
MANIFEST = DIRECTORY + "manifest.json"
WORKFLOW = DIRECTORY + "qualification.yml"
POLICY = AREA + "release_policy_candidate.v2.json"
ACTIVATION_PATH = ".github/workflows/unified-qualification-v2.yml"
WORKFLOW_NAME = "Unified candidate v2 qualification"
PRODUCER_JOB = "unified candidate v2 qualification"
VERIFIER_JOB = "unified candidate v2 artifact check"
INVENTORY_NAME = "artifact_inventory.v2.json"
MAX_ARTIFACT_MEMBERS = 10_000
MAX_EXPANDED_BYTES = 128 * 1024**2
MAX_EVIDENCE_FILE_BYTES = 64 * 1024**2
MAX_ARCHIVE_BYTES = 64 * 1024**2
# An edited workflow plus a matching edited manifest is not a new selection.
STAGED_WORKFLOW_SHA256 = "fc3c0681883ace847e3b80b0aa63fe982eb695b1d78e401338d02e5a1cc729ae"
ACTION_PINS = (
    "actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
    "actions/setup-python@a26af69be951a213d495a4c3e4e4022e16d87065",
    "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",
)
ACTION_SOURCE_DIGESTS = (
    "6188f6991491ed38977347cdaad0b0cd921a6d6232892363c91f433c22954f4f",
    "0acca40eee6f548ea8269ece66fd625fe9deb1f61f31f0b58562068fc083eb37",
    "29b21270ff44638a165ea12abb4481796770c629e513217af7b4df1aa3821177",
)
FORBIDDEN_CONTEXTS = {"build", "research", "executable-verification", "application", "integrity",
                      "release build", "release qualify linux-cpython-3.12", "release qualify linux-cpython-3.13"}


def check_interpreters():
    """Observe the actual launchers and verify the locks before any download."""
    from verification.research.locked_test_environment import _check_locks
    from verification.research.successor_release_candidate import interpreter_identity
    _check_locks()
    paths = [Path(os.environ[key]) for key in ("QUALIFY_PY312", "QUALIFY_PY313")]
    need(all(p.is_absolute() for p in paths) and paths[0].samefile(sys.executable) and
         tuple(interpreter_identity(p)["platform"] for p in paths) == PLATFORMS,
         "expected the selected CPython 3.12 driver and distinct CPython 3.13 launcher")


def selected_toolchain(repo):
    """Select the receiver's seven binaries and dependency lock at PR155."""
    path = "research/post_v201/compatibility/toolchain_matrix.v1.json"
    raw = git(repo, "show", ANCHOR + ":" + path)
    profile = decode(raw)["profiles"]["opica"]
    need((repo / path).read_bytes() == raw and
         (repo / "lean-toolchain").read_text().strip() == profile["toolchain"] == "leanprover/lean4:v4.34.0" and
         digest(repo / "lake-manifest.json") == profile["lock_sha256"],
         "receiver toolchain selection or dependency lock differs from the historical anchor")
    return profile


def check_toolchain(*, prepared=False):
    """Verify before building, then recheck the complete prepared source roots."""
    from verification.research.xcomp.provider_replay import toolchain
    prefix = Path(os.environ["RUNNER_TEMP"]) / "unified-lean"
    profile = selected_toolchain(ROOT)
    toolchain(prefix, profile)
    for binary in ("lean", "lake"):
        need(shutil.which(binary) == str(prefix / "bin" / binary), "wrong PATH selection for " + binary)
    if prepared:
        from verification.research.unified_integration_qualification import runtime_context
        historical = prefix.parent / "unified-historical"
        source_identity(historical, ANCHOR, ANCHOR_TREE, historical=True)
        need(selected_toolchain(historical) == profile and
             (historical / ".lake/packages").samefile(ROOT / ".lake/packages"),
             "historical checkout must share the selected dependency tree")
        runtime_context(prefix / "bin/lean", os.environ["GITHUB_SHA"],
                        git(ROOT, "rev-parse", "HEAD^{tree}").decode().strip())
    return profile["linux_x86_64_binaries"]["bin/lean"]


def check_action_sources(sources):
    expected = [{"action": pin, "source_url": "https://github.com/" + pin.replace("@", "/blob/") + "/action.yml",
                 "action_yaml_sha256": digest, "declared_runtime": "node20",
                 "review_status": "PINNED_SOURCE_OBSERVED_RUNTIME_MIGRATION_NOT_APPROVED"}
                for pin, digest in zip(ACTION_PINS, ACTION_SOURCE_DIGESTS, strict=True)]
    need(sources == expected, "action source or runtime review record changed")


def artifact_name(run_id, attempt, head):
    need(type(run_id) is int and run_id > 0 and type(attempt) is int and attempt > 0 and
         type(head) is str and re.fullmatch(r"[0-9a-f]{40}", head), "invalid artifact event identity")
    return f"unified-candidate-v2-{run_id}-{attempt}-{head}"


def validate_policy(policy, scope):
    need(type(policy) is dict and set(policy) == {
        "format", "status", "candidate_qualification_requires_activation", "activation_required_for_publication",
        "owner_decision_reference", "independent_scope_review_reference", "legacy_exact_profile_ids",
        "candidate_profiles", "request_format", "receipt_format", "request_schema", "receipt_schema",
        "version_template", "platforms", "scope_qualification", "workflow_manifest", "workflow_activation_target",
        "required_historical_gate", "artifact_binding", "review_roles", "action_runtime_review", "authority"},
        "unexpected policy field or caller-supplied approval flag")
    need(policy["format"] == "Permansson.UnifiedReleasePolicyCandidate.v2" and
         policy["status"] == "INACTIVE_UNAPPROVED" and
         policy["candidate_qualification_requires_activation"] is False and
         policy["activation_required_for_publication"] is True and
         policy["owner_decision_reference"] is None and policy["independent_scope_review_reference"] is None,
         "candidate policy cannot activate itself or fabricate review")
    need(policy["legacy_exact_profile_ids"] == scope["legacy_exact_profile_ids"] and
         policy["candidate_profiles"] == scope["candidate_profiles"] and
         policy["version_template"] == VERSION_PREFIX + "{source_commit}" and
         policy["platforms"] == list(PLATFORMS), "old/new registry or version scope differs")
    need(policy["request_format"] == "Permansson.App.SuccessorCandidateRequest.v2" and
         policy["receipt_format"] == "Permansson.App.SuccessorCandidateReceipt.v2" and
         policy["request_schema"] == "data/schemas/successor_candidate_request.v2.schema.json" and
         policy["receipt_schema"] == "data/schemas/successor_candidate_result.v2.schema.json" and
         policy["workflow_manifest"] == MANIFEST and policy["workflow_activation_target"] == ACTIVATION_PATH,
         "candidate routing or schema differs")
    need(policy["authority"] == AUTHORITY and all(x is False for x in policy["authority"].values()),
         "inactive policy grants authority")
    need(policy["action_runtime_review"]["status"] == "PENDING_SEPARATE_RUNTIME_MIGRATION_REVIEW" and
         policy["required_historical_gate"] == {"commit": ANCHOR, "runner": "verification/research/successor_release_candidate.py", "unchanged": True},
         "historic gate or action review obligation was changed")
    need(policy["review_roles"] == ["engineering", "mathematical", "scholarly", "empirical"] and
         policy["scope_qualification"].get("full_release") ==
         "BLOCKED_KERNEL_AGGREGATE_EXTERNAL_PROVIDER_AND_INDEPENDENT_SCOPE_GATES" and
         policy["artifact_binding"] == [
             "repository", "event", "source_commit", "source_tree", "workflow_sha256", "run_id", "run_attempt",
             "successful_producer_job_id", "artifact_id", "artifact_sha256", "complete_member_inventory",
             "literal_request_receipt_goal_bytes"],
         "review, release block or required evidence binding changed")
    check_action_sources(policy["action_runtime_review"].get("sources"))
    return policy


def validate_workflow_bytes(raw, manifest):
    need(type(manifest) is dict and set(manifest) == {
        "format", "status", "path", "activation_target", "candidate_workflow_sha256", "active",
        "check_context_names", "action_pins", "action_runtime_sources", "active_workflows_preserved_sha256",
        "permissions", "triggers", "artifact_name", "activation_status", "historical_release_claims_changed"},
        "unexpected or missing workflow manifest field")
    need(type(raw) is bytes and sha(raw) == manifest.get("candidate_workflow_sha256"), "staged workflow hash differs")
    text = raw.decode("utf-8")
    need(manifest.get("format") == "Permansson.UnifiedWorkflowCandidateManifest.v2" and
         manifest.get("status") == "INACTIVE_NOT_INSTALLED" and manifest.get("path") == WORKFLOW and
         manifest.get("activation_target") == ACTIVATION_PATH and manifest.get("active") is False,
         "candidate workflow incorrectly marked active")
    check_action_sources(manifest.get("action_runtime_sources"))
    need(manifest.get("triggers") == ["workflow_dispatch"] and
         manifest.get("artifact_name") == "unified-candidate-v2-{run_id}-{run_attempt}-{source_commit}" and
         manifest.get("permissions") == {"default": {"contents": "read"},
                                         "artifact_verifier": {"contents": "read", "actions": "read"}} and
         manifest.get("activation_status") == "REQUIRES_SEPARATE_OWNER_AND_INDEPENDENT_SCOPE_REVIEW" and
         manifest.get("historical_release_claims_changed") is False,
         "manifest changed permissions, trigger or activation obligations")
    pins = re.findall(r"(?m)^\s*-?\s*uses:\s*([^\s#]+)", text)
    need(set(pins) == set(ACTION_PINS) and manifest.get("action_pins") == list(ACTION_PINS),
         "unknown or altered action pin")
    need(all(re.fullmatch(r"[^@]+@[0-9a-f]{40}", pin) for pin in pins), "action is not pinned to full commit")
    need(manifest.get("check_context_names") == [PRODUCER_JOB, VERIFIER_JOB] and
         not (set(manifest["check_context_names"]) & FORBIDDEN_CONTEXTS), "required-check context collision")
    need(text.startswith("name: " + WORKFLOW_NAME + "\n") and
         re.findall(r"(?m)^    name: (.+)$", text) == [PRODUCER_JOB, VERIFIER_JOB],
         "actual candidate job name differs")
    need("  workflow_dispatch:" in text and "pull_request_target:" not in text and
         "workflow_run:" not in text and "contents: write" not in text and "id-token: write" not in text and
         "persist-credentials: false" in text and "permissions:\n  contents: read" in text,
         "unreviewed trigger, token or permission change")
    need(text.split("\non:\n", 1)[-1].split("\nconcurrency:", 1)[0].strip() == "workflow_dispatch:" and
         "write" not in re.findall(r"(?m)^\s+(?:contents|actions|checks|statuses|packages|pull-requests|id-token|deployments):\s+(\w+)\s*$", text),
         "additional trigger or write permission")
    need("release_gate.py publish" not in text and "gh release" not in text and "twine upload" not in text,
         "candidate workflow cannot publish a distribution")
    need(sha(raw) == STAGED_WORKFLOW_SHA256, "workflow differs from independently pinned staged bytes")
    return manifest


def validate_staging(repo=ROOT):
    repo = Path(repo)
    selected_toolchain(repo)
    scope = validate_scope(decode((repo / SCOPE).read_bytes()), repo)
    policy = validate_policy(decode((repo / POLICY).read_bytes()), scope)
    manifest = decode((repo / MANIFEST).read_bytes())
    validate_workflow_bytes((repo / WORKFLOW).read_bytes(), manifest)
    historical = git(repo, "ls-tree", "-r", "--name-only", ANCHOR, "--", ".github/workflows").decode().splitlines()
    actual = sorted(p.relative_to(repo).as_posix() for p in (repo / ".github/workflows").rglob("*") if p.is_file())
    pins = manifest["active_workflows_preserved_sha256"]
    need(actual == sorted(historical) == sorted(pins), "active workflow inventory changed")
    for path in historical:
        need(digest(repo / path) == pins[path] == sha(git(repo, "show", ANCHOR + ":" + path)),
             "active workflow bytes changed: " + path)
    need(not (repo / ACTIVATION_PATH).exists(), "inactive candidate was installed without a migration")
    return {"status": "INACTIVE_POLICY_AND_WORKFLOW_VERIFIED", "policy": policy, "manifest": manifest,
            "release_authorized": False}


def capture_producer(repo, head):
    from dataclasses import asdict
    from verification.integrity.ci_context import capture_context
    from verification.integrity.git_objects import GitRepo
    handle = GitRepo(repo)
    try:
        context = capture_context(handle, head)
        return {"status": "LOCAL_CONTEXT_NOT_AUTHENTICATED" if context.event == "local" else "OBSERVED_CI_CONTEXT_REQUIRES_API_AUTHENTICATION",
                "context": asdict(context)}
    finally:
        handle.close()


def export_evidence(output, producer):
    """Export evidence bytes only; omit interpreter environments and source mirrors."""
    from verification.research.successor_release_candidate import safe_parts
    output = Path(output)
    need((output / "qualification.json").is_file() and not (output / "failure.json").exists(),
         "incomplete qualification cannot produce a success artifact")
    destination = output / "delivery"
    need(not destination.exists() and not destination.is_symlink(), "evidence destination must be new")
    reserved = output / INVENTORY_NAME
    need(not reserved.exists() and not reserved.is_symlink(), "generated inventory path is reserved")
    selected, directories, size = [], set(), 0
    for path in sorted(output.rglob("*")):
        if not path.is_file(): continue
        relative = path.relative_to(output)
        if any(part in {"venv", "build-env", "source-overlay", "test-mirror", "__pycache__"} for part in relative.parts):
            continue
        if relative.parts[0].startswith("sdist-rebuild-") and "source" in relative.parts:
            continue
        if path.suffix not in {".json", ".log", ".request", ".receipt", ".checked", ".lean", ".whl", ".gz"}:
            continue
        safe_parts(relative.as_posix())
        length = path.stat().st_size
        need(not path.is_symlink() and length <= MAX_EVIDENCE_FILE_BYTES, "unsafe/oversized evidence file")
        selected.append((relative, length))
        # A ZIP may explicitly include every parent below delivery/. Reserve
        # one additional regular member for the generated inventory itself.
        directories.update(relative.parents[:-1])
        need(len(selected) + len(directories) + 1 <= MAX_ARTIFACT_MEMBERS, "excessive evidence members")
        size += length
        need(size <= MAX_EXPANDED_BYTES, "evidence artifact exceeds bounded intake")

    with tempfile.TemporaryDirectory(dir=output) as tmp:
        staged = Path(tmp) / "delivery"
        rows = []
        for relative, length in selected:
            target = staged / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(output / relative, target)
            need(target.stat().st_size == length, "evidence file size changed during export")
            rows.append({"path": relative.as_posix(), "bytes": length, "sha256": digest(target)})
        report = decode((staged / "qualification.json").read_bytes())
        inventory = {"format": "Permansson.UnifiedCandidateArtifact.v2", "source": report["source"],
                     "producer": producer, "rows": rows, "authority": AUTHORITY}
        raw = (json.dumps(inventory, indent=2, sort_keys=True) + "\n").encode("utf-8")
        need(len(raw) <= MAX_EVIDENCE_FILE_BYTES, "oversized evidence inventory")
        need(size + len(raw) <= MAX_EXPANDED_BYTES, "inventory exceeds artifact expansion budget")
        decode(raw)  # Apply the same bounded JSON decoder used by intake.
        (staged / INVENTORY_NAME).write_bytes(raw)
        staged.rename(destination)
    return inventory


def validate_api_binding(run, job, artifact, *, run_id, attempt, head, name):
    """Check API observations; this pure helper does not authenticate supplied JSON."""
    need(run.get("id") == run_id and type(run.get("run_attempt")) is int and run["run_attempt"] == attempt and
         run.get("head_sha") == head and run.get("event") == "workflow_dispatch" and
         run.get("path") == ACTIVATION_PATH and run.get("repository", {}).get("full_name") == "HMarcusWH/PermanssonLean",
         "API run/attempt/source/workflow differs")
    need(job.get("run_id") == run_id and job.get("run_attempt") == attempt and job.get("head_sha") == head and
         job.get("name") == PRODUCER_JOB and job.get("status") == "completed" and job.get("conclusion") == "success" and
         type(job.get("id")) is int and job["id"] > 0, "actual producer job did not succeed on this attempt")
    need(name == artifact_name(run_id, attempt, head) and artifact.get("name") == name and
         artifact.get("expired") is False and artifact.get("workflow_run", {}).get("id") == run_id and
         artifact["workflow_run"].get("head_sha") == head and type(artifact.get("id")) is int and artifact["id"] > 0 and
         type(artifact.get("size_in_bytes")) is int and 0 < artifact["size_in_bytes"] <= MAX_ARCHIVE_BYTES and
         type(artifact.get("digest")) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]),
         "artifact is from another producing run, attempt or source")
    try:
        stamp = lambda value: datetime.fromisoformat(value.replace("Z", "+00:00"))
        need(stamp(job["started_at"]) <= stamp(artifact["created_at"]) <= stamp(job["completed_at"]),
             "artifact was not created during the producing job")
    except (TypeError, KeyError) as exc:
        raise ValueError("missing producer/artifact timing") from exc


def unpack_verified_artifact(raw, destination, *, expected_digest):
    from verification.research.successor_release_candidate import safe_parts
    need(type(raw) is bytes and 0 < len(raw) <= MAX_ARCHIVE_BYTES and sha(raw) == expected_digest,
         "downloaded artifact differs from GitHub digest")
    need(not destination.exists(), "artifact destination must be new")
    files, size, seen = {}, 0, set()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        for member in archive.infolist():
            parts = safe_parts(member.filename)
            need(parts not in seen and len(seen) < MAX_ARTIFACT_MEMBERS, "duplicate or excessive artifact members")
            seen.add(parts)
            if member.is_dir():
                need(member.file_size == 0 and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFDIR),
                     "nonempty or malformed artifact directory")
                continue
            need(stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG), "artifact has non-regular members")
            need(member.file_size <= MAX_EVIDENCE_FILE_BYTES, "oversized evidence member")
            size += member.file_size
            need(size <= MAX_EXPANDED_BYTES, "artifact expansion budget exceeded")
            files[member.filename] = archive.read(member)
    need(INVENTORY_NAME in files and "qualification.json" in files, "artifact inventory/report missing")
    inventory = decode(files[INVENTORY_NAME])
    need(inventory.get("format") == "Permansson.UnifiedCandidateArtifact.v2" and
         inventory.get("authority") == AUTHORITY and all(v is False for v in inventory["authority"].values()),
         "artifact inventory overstates authority")
    rows = inventory["rows"]
    need(type(rows) is list and len(rows) + 1 == len(files) and len({r["path"] for r in rows}) == len(rows) and
         {r["path"] for r in rows} == set(files) - {INVENTORY_NAME}, "artifact inventory omitted or added a file")
    for row in rows:
        need(set(row) == {"path", "bytes", "sha256"} and type(row["bytes"]) is int and
             len(files[row["path"]]) == row["bytes"] and sha(files[row["path"]]) == row["sha256"],
             "artifact member bytes differ from inventory")
    destination.mkdir()
    for relative, content in files.items():
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    return inventory


def authenticate_artifact(api, *, run_id, attempt, head, output):
    """Fetch independently from the authenticated GitHub API, then bind bytes.

    Passing a local manifest or a caller's approved=True is never an alternate
    path. The current policy stays inactive even when API provenance succeeds.
    """
    manifest = decode((ROOT / MANIFEST).read_bytes())
    validate_workflow_bytes((ROOT / WORKFLOW).read_bytes(), manifest)
    expected_workflow = manifest["candidate_workflow_sha256"]
    name = artifact_name(run_id, attempt, head)
    run = api.json(f"/actions/runs/{run_id}/attempts/{attempt}")
    jobs = api.json(f"/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100")
    need(type(jobs.get("total_count")) is int and jobs["total_count"] <= 100, "producer job list truncated")
    found = [j for j in jobs.get("jobs", []) if j.get("name") == PRODUCER_JOB]
    need(len(found) == 1, "ambiguous or missing producing job")
    listed = api.json(f"/actions/runs/{run_id}/artifacts?per_page=100")
    need(type(listed.get("total_count")) is int and listed["total_count"] <= 100, "artifact list truncated")
    artifacts = [a for a in listed.get("artifacts", []) if a.get("name") == name]
    need(len(artifacts) == 1, "ambiguous or missing exact-attempt artifact")
    artifact = artifacts[0]
    validate_api_binding(run, found[0], artifact, run_id=run_id, attempt=attempt, head=head, name=name)
    workflow = api.json("/contents/" + ACTIVATION_PATH + "?ref=" + head)
    need(workflow.get("encoding") == "base64" and
         sha(base64.b64decode(workflow["content"], validate=False)) == expected_workflow,
         "producing workflow differs from selected staged bytes")
    tree = api.json("/git/commits/" + head)["tree"]["sha"]
    raw = api.bytes(f"/actions/artifacts/{artifact['id']}/zip")
    need(len(raw) == artifact["size_in_bytes"], "downloaded archive size differs from GitHub metadata")
    inventory = unpack_verified_artifact(raw, Path(output), expected_digest=artifact["digest"].split(":", 1)[1])
    context = inventory["producer"]["context"]
    need(inventory["producer"]["status"] == "OBSERVED_CI_CONTEXT_REQUIRES_API_AUTHENTICATION" and
         context["repository"] == run["repository"]["full_name"] and
         context["event"] == "workflow_dispatch" and context["checked_sha"] == head and context["checked_tree"] == tree and
         context["run_id"] == run_id and context["run_attempt"] == attempt and
         inventory["source"]["commit"] == head and inventory["source"]["tree"] == tree,
         "artifact's producer context differs from independently fetched run/commit")
    report = decode((Path(output) / "qualification.json").read_bytes())
    need(report.get("status") == "SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED" and
         report.get("authority") == AUTHORITY and all(v is False for v in report["authority"].values()) and
         report.get("source") == inventory["source"],
         "artifact has no matching selected qualification result")
    return {"status": "GITHUB_API_ARTIFACT_PROVENANCE_VERIFIED_NOT_RELEASE_AUTHORIZATION",
            "repository": context["repository"], "event": run["event"], "workflow": run["path"],
            "workflow_sha256": expected_workflow, "artifact_name": name, "archive_bytes": len(raw),
            "job_started_at": found[0]["started_at"], "job_completed_at": found[0]["completed_at"],
            "artifact_created_at": artifact["created_at"],
            "run_id": run_id, "run_attempt": attempt, "job_id": found[0]["id"],
            "artifact_id": artifact["id"], "artifact_sha256": sha(raw), "head": head, "tree": tree,
            "authority": AUTHORITY}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate", action="store_true")
    parser.add_argument("--run-id", type=int)
    parser.add_argument("--attempt", type=int)
    parser.add_argument("--head")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.validate:
        validate_staging()
        print(json.dumps({"status": "INACTIVE_POLICY_AND_WORKFLOW_VERIFIED", "release_authorized": False}))
        return
    need(all(x is not None for x in (args.run_id, args.attempt, args.head, args.output)), "complete API intake arguments required")
    sys.path.insert(0, str(ROOT / "verification/application_successor"))
    from release_gate import GitHub
    token = os.environ.get("GITHUB_TOKEN")
    need(type(token) is str and bool(token), "read-only API credential unavailable")
    result = authenticate_artifact(GitHub("HMarcusWH/PermanssonLean", token), run_id=args.run_id,
                                   attempt=args.attempt, head=args.head, output=args.output)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
