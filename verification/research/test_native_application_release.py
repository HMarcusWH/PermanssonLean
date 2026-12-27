"""Boundaries of the native software release; synthetic records are not release evidence."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "verification/application_successor"))
import native_installed_qualification as native
import native_release_gate as gate


def suite_record():
    return {"discovered": ["test_example.Tests.test_present"], "ran": 1, "loader_errors": [],
            "outcomes": {"test_example.Tests.test_present": "PASS"},
            "package_origins": {"permansson_app": "/tmp/native/venv/lib/python3.12/site-packages/permansson_app/__init__.py"},
            "expected_prefix": "/tmp/native/venv"}


class NativePolicyTests(unittest.TestCase):
    def test_scope_keeps_both_interfaces_and_false_scientific_authority(self):
        policy = native.load_policy(ROOT)
        self.assertEqual(policy["version"], "0.4.1")
        self.assertEqual(len(policy["legacy_exact_profile_ids"]), 26)
        self.assertEqual((len(policy["native_profiles"]), sum(len(v["modes"]) for v in policy["native_profiles"].values()),
                          len(policy["native_case_ids"])), (20, 30, 47))
        self.assertEqual(len(policy["research_operations"]), 44)
        subprocess.run([sys.executable, "-I", "-B", ROOT / "verification/application_successor/research_scope.py",
                        "--check"], cwd=ROOT, timeout=90, check=True)
        self.assertEqual(policy["claims"], native.CLAIMS)
        self.assertEqual(native.PLATFORMS, tuple(policy["platforms"]))

    def test_policy_cannot_omit_a_route_or_claim_unperformed_acceptance(self):
        original_read = native.read
        policy = original_read(ROOT / native.POLICY_REL)
        for field, altered in (("version", "0.4.0"), ("distribution_routes", [native.ROUTES[0]]),
                               ("research_operations", dict(list(policy["research_operations"].items())[1:])),
                               ("research_methods", []),
                               ("platforms", [native.PLATFORMS[0]]), ("native_case_ids", policy["native_case_ids"][:-1]),
                               ("claims", dict(native.CLAIMS, lean_status="PASS")),
                               ("release_authority", dict(policy["release_authority"], independent_security_review=True))):
            changed = dict(policy, **{field: altered})
            def read(path):
                return changed if path == ROOT / native.POLICY_REL else original_read(path)
            with self.subTest(field=field), patch.object(native, "read", side_effect=read):
                with self.assertRaises(ValueError):
                    native.load_policy(ROOT)


    def test_recheck_advice_is_specific_to_the_patch(self):
        manifest = {"version": "0.4.1", "source": {"commit": "a" * 40},
                    "activation": {"actor": "example", "run_id": 1},
                    "coverage": {"legacy_exact_profiles": 26, "native_profiles": 20,
                                 "native_profile_mode_pairs": 30, "research_operations": 44,
                                 "literal_examples": 47, "example_executions": 188,
                                 "research_example_executions": 176}}
        self.assertIn("Recheck saved receipts", gate.release_notes(manifest))
        self.assertNotIn("Recheck saved receipts", gate.release_notes(dict(manifest, version="0.4.0")))

    def test_research_replay_requires_matching_bytes_scope_and_claims(self):
        name = "test_op"
        raw = native.canonical({"format": "Permansson.App.ResearchRequest.v1", "operation": name,
                                "subject": {}}) + b"\n"
        entry = {"request": sha256(raw).hexdigest(), "family": "games", "purpose": "test", "paper": ["6.1"]}
        receipt = {"operation": name, "format": "Permansson.App.ResearchReceipt.v1",
                   "family": "games", "purpose": "test", "paper": ["6.1"],
                   "request_bytes_sha256": entry["request"], "result": {}, "checked": True,
                   "claims": {"lean_status": "NOT_EXECUTED", "empirical_identification": "NOT_IDENTIFIED",
                              "scientific_claims_verified": False, "independent_acceptance": False,
                              "release_authorized": False}}
        policy = {"research_operations": {name: entry}}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "test_op.request").write_bytes(raw)
            for change in ({}, {"checked": 1}, {"claims": dict(receipt["claims"], release_authorized=True)},
                           {"paper": ["6.3"]}, {"request_bytes_sha256": "0"*64}):
                data = native.canonical(dict(receipt, **change)) + b"\n"
                entry["receipt"] = sha256(data).hexdigest()
                (root / "test_op.receipt").write_bytes(data)
                (root / "test_op.checked").write_bytes(data)
                if change:
                    with self.subTest(change=change), self.assertRaises(ValueError):
                        native.validate_research(root, policy)
                else:
                    self.assertEqual(native.validate_research(root, policy)["operations"], 1)
                    (root / "test_op.checked").write_bytes(data + b" ")
                    with self.assertRaises(ValueError):
                        native.validate_research(root, policy)


class MethodCoverageTests(unittest.TestCase):
    def test_method_identity_is_required_not_just_a_count(self):
        expected = set(suite_record()["discovered"])
        self.assertEqual(native.validate_suite(suite_record(), expected, installed=False)["passed"], 1)
        for change in ({"discovered": ["test_other.Tests.test_present"]},
                       {"outcomes": {"test_other.Tests.test_present": "PASS"}},
                       {"ran": True}, {"loader_errors": ["missing module"]},
                       {"outcomes": {next(iter(expected)): "SKIPPED"}},
                       {"package_origins": {"permansson_app": "/checkout/permansson_app/__init__.py"}}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                native.validate_suite(dict(suite_record(), **change), expected, installed=True)

    def test_named_source_only_skip_needs_the_source_pass(self):
        name = sorted(native.SOURCE_ONLY_METHODS)[0]
        record = dict(suite_record(), discovered=[name], outcomes={name: "SKIPPED"})
        self.assertEqual(native.validate_suite(record, {name}, installed=True)["source_only_skips"], [name])
        with self.assertRaises(ValueError):
            native.validate_suite(record, {name}, installed=False)


class FourRouteTests(unittest.TestCase):
    def records(self):
        return {platform: {"cases": {"literal": {"request": "a", "receipt": "b"}},
                           "sdist_rebuild": {"runs": 2, "wheel_sha256": "c", "payload_sha256": "d"}}
                for platform in native.PLATFORMS}

    def join(self, records, folders=None):
        folders = folders or {p: Path(p) for p in native.PLATFORMS}
        with patch.object(native, "validate_report", side_effect=lambda repo, folder, platform, source, built, **kw:
                          deepcopy(records[platform])):
            return gate.joined_qualification(ROOT, folders, {}, {}, wheel_payload_sha256="d")

    def test_both_platforms_and_literal_agreement_are_required(self):
        records = self.records()
        self.assertEqual(len(self.join(records)[0]), 2)
        with self.assertRaises(ValueError):
            self.join(records, {native.PLATFORMS[0]: Path("first")})
        records[native.PLATFORMS[1]]["cases"]["literal"]["receipt"] = "substituted"
        with self.assertRaises(ValueError):
            self.join(records)

    def test_sdist_disagreement_is_rejected(self):
        records = self.records()
        records[native.PLATFORMS[1]]["sdist_rebuild"]["wheel_sha256"] = "changed"
        with self.assertRaises(ValueError):
            self.join(records)


class PublishedFilesTests(unittest.TestCase):
    def fixture(self, root):
        tag, commit = "permansson-app-v0.3.0", "a" * 40
        blobs = {"app.whl": b"wheel", "app.tar.gz": b"sdist"}
        manifest = {"format": gate.FORMAT, "tag": tag, "source": {"commit": commit}, "claims": native.CLAIMS,
                    "distributions": {kind: {"name": name, "sha256": sha256(blobs[name]).hexdigest()}
                                      for kind, name in (("wheel", "app.whl"), ("sdist", "app.tar.gz"))}}
        path = root / "manifest.json"
        native.write(path, manifest)
        blobs["release-manifest.json"] = path.read_bytes()
        blobs["SHA256SUMS"] = gate.checksums(manifest, path.read_bytes())
        class FakeAPI:
            def __init__(self):
                self.commit, self.names, self.blobs = commit, list(blobs), blobs.copy()
            def json(self, endpoint):
                if endpoint.startswith("/git/ref/tags/"):
                    return {"object": {"type": "commit", "sha": self.commit}}
                return {"draft": False, "assets": [{"id": i, "name": name} for i, name in enumerate(self.names)]}
            def bytes(self, endpoint, accept=None):
                return self.blobs[self.names[int(endpoint.rsplit("/", 1)[1])]]
        return tag, path, FakeAPI()

    def test_four_published_assets_and_tag_match(self):
        with tempfile.TemporaryDirectory() as temporary:
            tag, path, api = self.fixture(Path(temporary))
            self.assertEqual(gate.verify_published(api, tag, path)["status"], "VERIFIED")
            api.names.append("unexpected.pdf")
            with self.assertRaises(ValueError):
                gate.verify_published(api, tag, path)

    def test_changed_tag_or_asset_cannot_reuse_manifest(self):
        with tempfile.TemporaryDirectory() as temporary:
            tag, path, api = self.fixture(Path(temporary))
            api.commit = "b" * 40
            with self.assertRaises(ValueError):
                gate.verify_published(api, tag, path)
            api.commit = "a" * 40
            api.blobs["app.whl"] = b"other bytes"
            with self.assertRaises(ValueError):
                gate.verify_published(api, tag, path)


if __name__ == "__main__":
    unittest.main()
