"""Inactive-policy adversaries; synthetic API shapes are never real reviews."""
import copy
import io
import json
from pathlib import Path
import stat
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from verification.research import unified_policy_transition_v2 as p
from verification.research import unified_installed_qualification as q


class UnifiedPolicyTransition(unittest.TestCase):
    def policy(self): return q.decode((q.ROOT / p.POLICY).read_bytes())
    def scope(self): return q.decode((q.ROOT / q.SCOPE).read_bytes())
    def manifest(self): return q.decode((q.ROOT / p.MANIFEST).read_bytes())

    def test_exact_inactive_policy_keeps_all26_active_workflows_and_gate(self):  # I23.D01
        result = p.validate_staging()
        self.assertFalse(result["release_authorized"])
        self.assertEqual(len(result["manifest"]["active_workflows_preserved_sha256"]), 26)
        policy = self.policy(); policy["legacy_exact_profile_ids"].pop()
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["candidate_profiles"].pop("composition_graph")
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["required_historical_gate"]["unchanged"] = False
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())

    def test_fake_owner_or_reviewer_fields_cannot_activate(self):  # I23.D02
        for field in ("owner_decision_reference", "independent_scope_review_reference"):
            policy = self.policy(); policy[field] = {"approved": True, "reviewer": "invented"}
            with self.subTest(field=field), self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["approved"] = True
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["authority"]["release_authorized"] = True
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())

    def test_required_context_collision_or_additional_job_is_rejected(self):  # I23.D03
        raw = (q.ROOT / p.WORKFLOW).read_bytes()
        mutants = [raw.replace(("    name: " + p.PRODUCER_JOB).encode(), b"    name: research"),
                   raw + b"\n  extra:\n    name: build\n    runs-on: ubuntu-latest\n"]
        for changed in mutants:
            manifest = self.manifest(); manifest["candidate_workflow_sha256"] = q.sha(changed)
            with self.assertRaises(ValueError): p.validate_workflow_bytes(changed, manifest)

    def binding(self):
        head = "a" * 40; name = p.artifact_name(1001, 2, head)
        run = {"id": 1001, "run_attempt": 2, "head_sha": head, "event": "workflow_dispatch",
               "path": p.ACTIVATION_PATH, "repository": {"full_name": "HMarcusWH/PermanssonLean"}}
        job = {"id": 2002, "run_id": 1001, "run_attempt": 2, "head_sha": head,
               "name": p.PRODUCER_JOB, "status": "completed", "conclusion": "success",
               "started_at": "2026-12-09T10:00:00Z", "completed_at": "2026-12-09T11:00:00Z"}
        artifact = {"id": 3003, "name": name, "expired": False,
                    "workflow_run": {"id": 1001, "head_sha": head}, "size_in_bytes": 100,
                    "digest": "sha256:" + "b" * 64, "created_at": "2026-12-09T10:59:00Z"}
        return run, job, artifact, {"run_id": 1001, "attempt": 2, "head": head, "name": name}

    def test_wrong_artifact_run_attempt_head_or_job_cannot_be_borrowed(self):  # I23.D04
        run, job, artifact, expected = self.binding()
        self.assertIsNone(p.validate_api_binding(run, job, artifact, **expected))
        for which, key, value in ((0, "run_attempt", 1), (0, "head_sha", "c" * 40),
                                  (1, "run_attempt", 1), (1, "conclusion", "failure"),
                                  (1, "name", "research"), (2, "name", "unified-candidate-v2-1001-1-" + "a" * 40),
                                  (2, "created_at", "2026-12-09T09:00:00Z"), (2, "expired", True)):
            values = list(self.binding()[:3]); values[which][key] = value
            with self.subTest(which=which, key=key), self.assertRaises(ValueError):
                p.validate_api_binding(*values, **expected)

    def test_unknown_action_pin_write_permission_or_extra_trigger_rejected(self):  # I23.D05
        raw = (q.ROOT / p.WORKFLOW).read_bytes()
        for changed in (raw.replace(p.ACTION_PINS[0].encode(), b"actions/checkout@main"),
                        raw.replace(b"contents: read", b"contents: write"),
                        raw.replace(b"  workflow_dispatch:\n", b"  workflow_dispatch:\n  pull_request_target:\n")):
            manifest = self.manifest(); manifest["candidate_workflow_sha256"] = q.sha(changed)
            with self.assertRaises(ValueError): p.validate_workflow_bytes(changed, manifest)

    def test_candidate_qualification_does_not_require_policy_activation(self):  # I23.D06
        policy = self.policy(); p.validate_policy(policy, self.scope())
        self.assertFalse(policy["candidate_qualification_requires_activation"])
        self.assertFalse((q.ROOT / p.ACTIVATION_PATH).exists())
        policy["candidate_qualification_requires_activation"] = True
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())

    def archive(self, *, changed_member=False, omitted_row=False, extra_member=False, malicious=None):
        report = b'{"status":"synthetic_fixture_not_execution"}\n'
        row = {"path": "qualification.json", "bytes": len(report), "sha256": q.sha(report)}
        inventory = {"format": "Permansson.UnifiedCandidateArtifact.v2", "source": {}, "producer": {},
                     "rows": [] if omitted_row else [row], "authority": q.AUTHORITY}
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as archive:
            archive.writestr("qualification.json", report + (b" " if changed_member else b""))
            archive.writestr("artifact_inventory.v2.json", json.dumps(inventory))
            if extra_member: archive.writestr("undeclared.json", "{}")
            if malicious == "path": archive.writestr("../escape", "bad")
            if malicious == "symlink":
                item = zipfile.ZipInfo("linked"); item.create_system = 3
                item.external_attr = (stat.S_IFLNK | 0o777) << 16
                archive.writestr(item, "/outside")
        return data.getvalue()

    def test_download_digest_complete_members_and_regular_paths_are_required(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); raw = self.archive()
            inventory = p.unpack_verified_artifact(raw, root / "good", expected_digest=q.sha(raw))
            self.assertFalse(inventory["authority"]["release_authorized"])
            with self.assertRaises(ValueError):
                p.unpack_verified_artifact(raw, root / "wrong_digest", expected_digest="0" * 64)
            for index, kwargs in enumerate(({"changed_member": True}, {"omitted_row": True},
                                            {"extra_member": True}, {"malicious": "path"}, {"malicious": "symlink"})):
                bad = self.archive(**kwargs)
                with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                    p.unpack_verified_artifact(bad, root / str(index), expected_digest=q.sha(bad))
            self.check_export_bounds(root)

    def check_export_bounds(self, root):
        def fixture(name):
            folder = root / name
            nested = folder / "route" / "suite"
            nested.mkdir(parents=True)
            (folder / "qualification.json").write_bytes(b'{"source":{}}\n')
            for log in ("a.log", "b.log"):
                (nested / log).write_bytes(b"fixture\n")
            return folder

        # Three files share two directory entries. The sixth entry is the
        # generated inventory, whose actual JSON bytes also count at intake.
        original = fixture("original")
        expected = p.export_evidence(original, {})
        delivery = original / "delivery"
        size = sum(path.stat().st_size for path in delivery.rglob("*") if path.is_file())
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, "w") as archive:
            for path in sorted(delivery.rglob("*")):
                archive.write(path, path.relative_to(delivery).as_posix())
            self.assertEqual(len(archive.infolist()), 6)
        raw = stream.getvalue()
        with patch.multiple(p, MAX_ARTIFACT_MEMBERS=6, MAX_EXPANDED_BYTES=size):
            self.assertEqual(p.export_evidence(fixture("exact"), {}), expected)
            self.assertEqual(p.unpack_verified_artifact(raw, root / "exact-intake",
                                                       expected_digest=q.sha(raw)), expected)
        for label, members, budget in (("directory", 5, size), ("inventory", 6, size - 1)):
            folder = fixture(label)
            with self.subTest(label=label), patch.multiple(p, MAX_ARTIFACT_MEMBERS=members,
                                                          MAX_EXPANDED_BYTES=budget):
                with self.assertRaises(ValueError):
                    p.export_evidence(folder, {})
                self.assertFalse((folder / "delivery").exists())
                with self.assertRaises(ValueError):
                    p.unpack_verified_artifact(raw, root / (label + "-intake"), expected_digest=q.sha(raw))
        reserved = fixture("reserved")
        # A compressible member can exceed the per-file limit while leaving
        # the aggregate expanded size and the archive itself within budget.
        bounded = fixture("single-file")
        (bounded / "route" / "suite" / "a.log").write_bytes(b"x" * 4096)
        with patch.object(p, "MAX_EVIDENCE_FILE_BYTES", 4096):
            manifest = p.export_evidence(bounded, {})
            archive_bytes = io.BytesIO()
            with zipfile.ZipFile(archive_bytes, "w", compression=zipfile.ZIP_DEFLATED) as archive:
                for path in sorted((bounded / "delivery").rglob("*")):
                    archive.write(path, path.relative_to(bounded / "delivery").as_posix())
            payload = archive_bytes.getvalue()
            self.assertLess(len(payload), 4095)
            self.assertEqual(p.unpack_verified_artifact(payload, root / "bounded",
                                                       expected_digest=q.sha(payload)), manifest)
        with patch.object(p, "MAX_EVIDENCE_FILE_BYTES", 4095):
            with self.assertRaisesRegex(ValueError, "oversized evidence member"):
                p.unpack_verified_artifact(payload, root / "too-big", expected_digest=q.sha(payload))
            self.assertFalse((root / "too-big").exists())
        (reserved / "artifact_inventory.v2.json").write_bytes(b"preexisting")
        with self.assertRaisesRegex(ValueError, "reserved"):
            p.export_evidence(reserved, {})
        self.assertFalse((reserved / "delivery").exists())
        with self.assertRaisesRegex(ValueError, "must be new"):
            p.export_evidence(original, {})


if __name__ == "__main__": unittest.main()
