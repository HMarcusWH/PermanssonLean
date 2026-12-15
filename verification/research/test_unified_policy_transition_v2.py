"""Inactive-policy adversaries; synthetic API shapes are never real reviews."""
import base64
import io
import json
import os
from pathlib import Path
import re
import stat
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch
import zipfile

from verification.research import unified_policy_transition_v2 as p
from verification.research import unified_installed_qualification as q


# PR #164 is the last merged source with both the V2 staging files and the
# 0.2.0 metadata. The earlier PR #155 anchor predates the staging files.
STAGING_HEAD = "80a093c892fbaca2f6f4e3fbd479c52ea95af561"
STAGING_TREE = "94f67e78cbb804ea4c49f3e10a30087898c18feb"
NATIVE_PUBLISHER_SHA256 = "c12834b0d1c7fabcac95b58fd593c73d090b959c41b2e7f0ad6e53208e3459e8"


def staged_checkout(test):
    checkout = Path(test.enterContext(tempfile.TemporaryDirectory())) / "staging"
    q.git(q.ROOT, "clone", "--quiet", "--shared", "--no-checkout", str(q.ROOT), str(checkout))
    q.git(checkout, "checkout", "--quiet", "--detach", STAGING_HEAD)
    q.source_identity(checkout, STAGING_HEAD, STAGING_TREE)
    return checkout


class UnifiedPolicyTransition(unittest.TestCase):
    def policy(self): return q.decode((q.ROOT / p.POLICY).read_bytes())
    def scope(self): return q.decode((q.ROOT / q.SCOPE).read_bytes())
    def manifest(self): return q.decode((q.ROOT / p.MANIFEST).read_bytes())

    def test_exact_inactive_policy_keeps_all26_active_workflows_and_gate(self):  # I23.D01
        historical = staged_checkout(self)
        result = p.validate_staging(historical)
        self.assertFalse(result["release_authorized"])
        pins = result["manifest"]["active_workflows_preserved_sha256"]
        self.assertEqual(len(pins), 26)
        # Keep the inactive contract itself intact. Only the separately
        # reviewed application publisher changed in the active set.
        metadata = {q.APP_REL + "/" + name for name in q.OVERLAY_FILES}
        preserved = set(q.PRESERVATION_PATHS) - metadata
        for path in (q.SCOPE, p.POLICY, p.MANIFEST, p.WORKFLOW, *sorted(preserved)):
            self.assertEqual((q.ROOT / path).read_bytes(), (historical / path).read_bytes(), path)
        release = ".github/workflows/application-release.yml"
        active = {path.relative_to(q.ROOT).as_posix(): q.digest(path)
                  for path in (q.ROOT / ".github/workflows").rglob("*") if path.is_file()}
        self.assertEqual(active, {**pins, release: NATIVE_PUBLISHER_SHA256})
        # The old validator must still reject each change independently.
        with self.assertRaisesRegex(ValueError, "historical gate or metadata changed: .*pyproject"):
            p.validate_staging()
        (historical / release).write_bytes((q.ROOT / release).read_bytes())
        with self.assertRaisesRegex(ValueError, "active workflow bytes changed: .*application-release"):
            p.validate_staging(historical)

        policy = self.policy(); policy["legacy_exact_profile_ids"].pop()
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["candidate_profiles"].pop("composition_graph")
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["required_historical_gate"]["unchanged"] = False
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["action_runtime_review"]["sources"].pop()
        with self.assertRaisesRegex(ValueError, "runtime review"): p.validate_policy(policy, self.scope())
        self.check_selected_prerequisites()

    def check_selected_prerequisites(self):
        # A duplicated real launcher must fail before any package download.
        with patch.dict(os.environ, QUALIFY_PY312=sys.executable, QUALIFY_PY313=sys.executable):
            with self.assertRaisesRegex(ValueError, "distinct CPython"): p.check_interpreters()
        profile = p.selected_toolchain(q.ROOT)
        binaries = profile["linux_x86_64_binaries"]
        self.assertEqual(len(binaries), 7)
        self.assertEqual(binaries["bin/lean"], "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550")
        # Tiny fixture files are only hashed and located, never executed.
        with tempfile.TemporaryDirectory() as tmp:
            prefix = Path(tmp).resolve() / "unified-lean"
            for name in binaries:
                path = prefix / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(name.encode())
                path.chmod(0o755)
            fixture = {"linux_x86_64_binaries": {name: q.sha(name.encode()) for name in binaries}}
            with patch.dict(os.environ, RUNNER_TEMP=str(prefix.parent), PATH=str(prefix / "bin")), \
                    patch.object(p, "selected_toolchain", return_value=fixture):
                self.assertEqual(p.check_toolchain(), q.sha(b"bin/lean"))
                for name in binaries:
                    (prefix / name).write_bytes(b"substitution")
                    with self.subTest(name=name), self.assertRaisesRegex(ValueError, "wrong toolchain"):
                        p.check_toolchain()
                    (prefix / name).write_bytes(name.encode())
                with patch.dict(os.environ, PATH=str(prefix)):
                    with self.assertRaisesRegex(ValueError, "PATH selection"): p.check_toolchain()

    def test_fake_owner_or_reviewer_fields_cannot_activate(self):  # I23.D02
        for field in ("owner_decision_reference", "independent_scope_review_reference"):
            policy = self.policy(); policy[field] = {"approved": True, "reviewer": "invented"}
            with self.subTest(field=field), self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["approved"] = True
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["authority"]["release_authorized"] = True
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        for field in ("artifact_binding", "review_roles"):
            policy = self.policy(); policy[field].pop()
            with self.subTest(field=field), self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        policy = self.policy(); policy["scope_qualification"]["full_release"] = "APPROVED"
        with self.assertRaises(ValueError): p.validate_policy(policy, self.scope())
        manifest = self.manifest(); manifest["approved"] = True
        with self.assertRaises(ValueError):
            p.validate_workflow_bytes((q.ROOT / p.WORKFLOW).read_bytes(), manifest)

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
        self.check_verifier_receipt()

    def check_verifier_receipt(self):
        # Exercise intake offline against synthetic API responses. No real
        # observation or authority survives the temporary fixture.
        run, job, artifact, args = self.binding()
        args.pop("name")
        workflow = (q.ROOT / p.WORKFLOW).read_bytes()
        source = {"commit": args["head"], "tree": "d" * 40}
        report = {"source": source, "status": "SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED",
                  "authority": q.AUTHORITY}
        context = {"event": run["event"], "repository": run["repository"]["full_name"],
                   "checked_sha": args["head"], "checked_tree": source["tree"],
                   "run_id": args["run_id"], "run_attempt": args["attempt"]}
        producer = {"status": "OBSERVED_CI_CONTEXT_REQUIRES_API_AUTHENTICATION", "context": context}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "qualification.json").write_text(json.dumps(report))
            p.export_evidence(root, producer)
            data = io.BytesIO()
            with zipfile.ZipFile(data, "w") as archive:
                for path in (root / "delivery").iterdir():
                    archive.write(path, path.name)
            raw = data.getvalue()
            artifact.update(size_in_bytes=len(raw), digest="sha256:" + q.sha(raw))
            def receive(folder):
                api = Mock()
                api.json.side_effect = [run, {"total_count": 1, "jobs": [job]},
                                        {"total_count": 1, "artifacts": [artifact]},
                                        {"encoding": "base64", "content": base64.b64encode(workflow)},
                                        {"tree": {"sha": source["tree"]}}]
                api.bytes.return_value = raw
                return p.authenticate_artifact(api, output=root / folder, **args)
            receipt = receive("good")
            self.assertEqual(receipt["workflow_sha256"], q.sha(workflow))
            self.assertEqual(receipt["artifact_name"], artifact["name"])
            self.assertEqual(receipt["artifact_created_at"], artifact["created_at"])
            self.assertFalse(any(receipt["authority"].values()))
            artifact["size_in_bytes"] += 1
            with self.assertRaisesRegex(ValueError, "archive size"): receive("size")
            artifact["size_in_bytes"] -= 1
            workflow += b"\n"
            with self.assertRaisesRegex(ValueError, "producing workflow"): receive("workflow")

    def test_unknown_action_pin_write_permission_or_extra_trigger_rejected(self):  # I23.D05
        raw = (q.ROOT / p.WORKFLOW).read_bytes()
        for changed in (raw.replace(p.ACTION_PINS[0].encode(), b"actions/checkout@main"),
                        raw.replace(b"contents: read", b"contents: write"),
                        raw.replace(b"  workflow_dispatch:\n", b"  workflow_dispatch:\n  pull_request_target:\n")):
            manifest = self.manifest(); manifest["candidate_workflow_sha256"] = q.sha(changed)
            with self.assertRaises(ValueError): p.validate_workflow_bytes(changed, manifest)
        for field in ("permissions", "action_runtime_sources", "triggers", "activation_status", "artifact_name"):
            manifest = self.manifest()
            manifest[field] = None
            with self.subTest(field=field), self.assertRaises(ValueError):
                p.validate_workflow_bytes(raw, manifest)
        for before, after in ((b'--require-hashes', b'--no-deps'),
                              (b'"$outer" -B -m', b'"$QUALIFY_PY312" -B -m'),
                              (b'check_toolchain(prepared=True)', b'check_toolchain()'),
                              (b'caaa9835', b'deadbeef'), (b'd1198185', b'deadbeef'),
                              (b'persist-credentials: false', b'persist-credentials: true'),
                              (b'if-no-files-found: error', b'if-no-files-found: warn')):
            changed = raw.replace(before, after, 1)
            self.assertNotEqual(changed, raw)
            manifest = self.manifest(); manifest["candidate_workflow_sha256"] = q.sha(changed)
            with self.subTest(before=before), self.assertRaisesRegex(ValueError, "independently pinned"):
                p.validate_workflow_bytes(changed, manifest)
        producer = raw.decode().split("\n  unified-candidate-v2-artifact:", 1)[0]
        limits = [int(x) for x in re.findall(r"(?m)^        timeout-minutes: (\d+)$", producer)]
        self.assertEqual(len(limits), producer.count("\n      - "))
        self.assertLessEqual(sum(limits), 350)
        marker = producer.split("<<'JSON'\n", 1)[1].split("\n          JSON", 1)[0]
        early = json.loads(marker)
        self.assertEqual(early.pop("status"), "PRODUCER_FAILED")
        ids = re.findall(r"(?m)^        id: (\w+)$", producer)
        self.assertEqual(early, {key: "${{ steps." + key + ".outcome }}" for key in ids})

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
