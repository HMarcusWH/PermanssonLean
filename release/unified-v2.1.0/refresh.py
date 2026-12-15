#!/usr/bin/env python3
"""Join the native application and publication source indexes.

This indexes actual bytes. It does not execute tests, authenticate a workflow,
authorize a release, or infer independent acceptance from source presence.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import tomllib

ROOT = Path(__file__).resolve().parents[2]
AREA = Path("release/unified-v2.1.0")
APP = Path("apps/permansson/application-successor")
DATA = APP / "src/permansson_app/data"
POLICY = Path("verification/application_successor/native_release_policy.v1.json")
PAPER = Path("paper2/v2.1.0")
GUIDE = Path("docs/reference/v2.1.0")
BASELINE = "80a093c892fbaca2f6f4e3fbd479c52ea95af561"


def load(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()


def record(path):
    source = ROOT / path
    if not source.is_file() or source.is_symlink():
        raise ValueError(f"ordinary release source or artifact missing: {path}")
    data = source.read_bytes()
    return {"path": path.as_posix(), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}


def build():
    project = tomllib.loads((ROOT / APP / "pyproject.toml").read_text())["project"]
    init = ast.parse((ROOT / APP / "src/permansson_app/__init__.py").read_text())
    versions = [node.value.value for node in init.body
                if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant)
                and any(isinstance(target, ast.Name) and target.id == "__version__"
                        for target in node.targets)]
    policy = load(POLICY)
    registry = load(DATA / "successor_candidate_registry.v2.json")
    examples = load(DATA / "successor_candidate_examples.v2.json")["cases"]
    legacy = load(DATA / "acceptance_policy.successor_numeric.v1.json")
    if project["version"] != "0.3.0" or versions != ["0.3.0"] or policy["version"] != "0.3.0":
        raise ValueError("application version declarations disagree")
    if project["scripts"].get("permansson-native") != "permansson_app.successor_candidate_v2:main":
        raise ValueError("native installed entry point differs")
    profiles = registry["profiles"]
    if policy["native_profiles"] != profiles or policy["native_case_ids"] != sorted(examples):
        raise ValueError("native policy and packaged scope disagree")
    if policy["legacy_exact_profile_ids"] != sorted(legacy["required"]):
        raise ValueError("legacy profile inventory differs")
    modes = sorted({mode for profile in profiles.values() for mode in profile["modes"]})
    pairs = sorted((name, mode) for name, profile in profiles.items() for mode in profile["modes"])
    if (len(profiles), len(pairs), len(examples), len(legacy["required"])) != (20, 30, 47, 26):
        raise ValueError("release scope changed; review the explicit release contract")
    for name, request in examples.items():
        if (request["profile"], request["mode"]) not in pairs:
            raise ValueError(f"example outside the declared scope: {name}")
    counts = Counter(request["profile"] for request in examples.values())
    scope = {
        "format": "Permansson.UnifiedRelease.CapabilityScope.v1",
        "application_version": "0.3.0",
        "status": "SOURCE_SCOPE_NOT_EXECUTION_OR_PUBLICATION_EVIDENCE",
        "legacy_profile_ids": policy["legacy_exact_profile_ids"],
        "legacy_and_native_profile_counts_are_additive": False,
        "native_profile_count": len(profiles), "profile_mode_pair_count": len(pairs),
        "literal_example_count": len(examples), "modes": modes,
        "native_profiles": {name: {**profile, "literal_example_count": counts[name],
            "example_ids": sorted(key for key, request in examples.items() if request["profile"] == name)}
            for name, profile in sorted(profiles.items())},
        "platforms": policy["platforms"], "runtime_requirements": policy["runtime_requirements"],
        "distribution_routes": policy["distribution_routes"],
        "required_literal_example_executions": len(examples) * len(policy["platforms"]) * len(policy["distribution_routes"]),
        "claims": policy["claims"], "limitations": policy["limitations"],
        "policy": record(POLICY),
        "registry": record(DATA / "successor_candidate_registry.v2.json"),
        "examples": record(DATA / "successor_candidate_examples.v2.json"),
    }
    application_paths = [APP / "pyproject.toml", APP / "src/permansson_app/__init__.py", POLICY,
        APP / "requirements-build.lock", APP / "requirements-test.lock", APP / "requirements-runtime.lock",
        Path("verification/application_successor/native_installed_qualification.py"),
        Path("verification/application_successor/native_release_gate.py"),
        Path(".github/workflows/application-release.yml")]
    application = {
        "format": "Permansson.UnifiedRelease.ApplicationSourceManifest.v1",
        "status": "SOURCE_MANIFEST_NOT_HOSTED_RELEASE_EVIDENCE",
        "package": project["name"], "version": project["version"],
        "scripts": project["scripts"], "requires_python": project["requires-python"],
        "release_tag": "permansson-app-v0.3.0", "release_scope": policy["scope"],
        "baseline_commit": BASELINE,
        "source_identity": "Measure the final commit and tree after committing; execution and upload records are detached.",
        "inputs": [record(path) for path in application_paths],
        "published_asset_contract": ["permansson_application_successor_recovery-0.3.0-py3-none-any.whl",
            "permansson_application_successor_recovery-0.3.0.tar.gz", "SHA256SUMS", "release-manifest.json"],
        "published_asset_hashes": "Supplied by the authenticated release-manifest.json after actual qualification.",
        "claims": policy["claims"],
    }
    publication_paths = [PAPER / "Permansson_Regimes_v2.1.0.pdf", GUIDE / "Permansson_Reference_v2.1.0.pdf",
        PAPER / "Permansson_Publication_v2.1.0_Source_Companion.zip", PAPER / "publication_manifest.json",
        PAPER / "SHA256SUMS"]
    statement_index = load(PAPER / "indices/statement_index.json")
    publication = {
        "format": "Permansson.UnifiedRelease.PublicationSourceManifest.v1",
        "status": "ARTIFACT_BYTES_INDEXED_PUBLICATION_DELIVERY_SEPARATE",
        "edition": "2.1.0", "release_tag": "permansson-paper-v2.1.0",
        "publication_kind": "AUTHOR_PREPRINT_AND_REFERENCE_GUIDE",
        "baseline_commit": BASELINE,
        "numbered_mathematical_items": len(statement_index),
        "independent_scholarly_acceptance": False,
        "assets": [record(path) for path in publication_paths],
        "reproduction": str(PAPER / "README.md"),
        "review_and_build_evidence": str(PAPER / "publication_manifest.json"),
    }
    return {"CAPABILITY_SCOPE.json": scope, "APPLICATION_MANIFEST.json": application,
            "PUBLICATION_MANIFEST.json": publication}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    values = build()
    data = {name: canonical(value) for name, value in values.items()}
    checksums = [f"{hashlib.sha256(raw).hexdigest()}  {name}" for name, raw in sorted(data.items())]
    data["SHA256SUMS"] = ("\n".join(checksums) + "\n").encode()
    for name, raw in data.items():
        path = ROOT / AREA / name
        if args.write:
            path.write_bytes(raw)
        elif not path.is_file() or path.read_bytes() != raw:
            raise SystemExit(f"stale joined release index: {path.relative_to(ROOT)}")
    print(json.dumps({"status": "SOURCE_INDEX_WRITTEN" if args.write else "SOURCE_INDEX_CURRENT",
                      "application_version": "0.3.0", "publication_version": "2.1.0",
                      "native_profiles": 20, "profile_mode_pairs": 30, "literal_examples": 47,
                      "runtime_execution_inferred": False, "publication_delivery_inferred": False}))


if __name__ == "__main__":
    main()
