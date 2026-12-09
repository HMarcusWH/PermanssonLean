"""Fail-closed candidate-policy, archive and byte-subject regression controls."""
import copy
from hashlib import sha256
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
import zipfile

from successor_release_candidate import (
    AUTHORITY, CASES, PROOFS, PLATFORMS, POLICY, PROFILES, collect_cases, digest,
    extract_sdist, safe_parts, validate_matrix, validate_policy, verify_receiving,
    verify_registry, wheel_payload,
)


class SuccessorCandidateTests(unittest.TestCase):
    def policy(self):
        return json.loads(POLICY.read_bytes())

    def test_exact_frozen_policy(self):
        validate_policy(self.policy())
        for field in ("cases", "receiving_cases", "platforms", "distribution_routes"):
            bad = self.policy()
            bad[field].pop()
            with self.subTest(field=field), self.assertRaises(ValueError):
                validate_policy(bad)

    def test_cannot_activate_via_policy(self):
        for key in AUTHORITY:
            for forged in (True, 0, "false"):
                bad = self.policy()
                bad["authority"][key] = forged
                with self.subTest(key=key, forged=forged), self.assertRaises(ValueError):
                    validate_policy(bad)

    def test_frozen_anchor_and_pins(self):
        for mutate in (lambda p: p["anchor"].update(commit="0"*40),
                       lambda p: p["anchor"]["parents"].reverse(),
                       lambda p: p["input_blobs"].pop(next(iter(p["input_blobs"])))):
            bad = self.policy()
            mutate(bad)
            with self.assertRaises(ValueError):
                validate_policy(bad)

    def test_candidate_not_active_registry(self):
        registry = dict(format="Permansson.Research.GeneralizedCandidateRegistry.v1",
                        profiles=copy.deepcopy(PROFILES), active_registry_change=False,
                        production_qualified=False, entry_point="python -m permansson_app.generalized_candidate",
                        schema_resource="data/schemas/generalized_candidate.v1.schema.json")
        verify_registry(registry)
        for key, value in (("active_registry_change", True), ("production_qualified", True),
                           ("profiles", {"ct_uniformization": ["exact"]})):
            with self.assertRaises(ValueError):
                verify_registry({**registry, key: value})

    def test_no_duplicate_or_unqualified_platform(self):
        good = [{"platform": p} for p in PLATFORMS]
        self.assertEqual(len(validate_matrix(good)), 2)
        for rows in (good[:1], good[:1]*2, good + good[:1],
                     [good[0], {"platform": "linux-aarch64-cpython-3.13"}]):
            with self.assertRaises(ValueError):
                validate_matrix(rows)

    def test_archive_path_controls(self):
        for path in ("/root", "../root", "root/../escape", "root//file", "./root",
                     "root/./file", "root\\file", "C:/file", ""):
            with self.subTest(path=path), self.assertRaises(ValueError):
                safe_parts(path)

    def archive(self, path, members):
        with tarfile.open(path, "w:gz") as tar:
            for name, kind, body in members:
                item = tarfile.TarInfo(name)
                item.type = kind
                if kind == tarfile.SYMTYPE:
                    item.linkname = "/outside"
                item.size = len(body)
                tar.addfile(item, io.BytesIO(body))

    def test_sdist_literal_bytes_and_regular_members(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            archive = root / "pkg.tar.gz"
            good = [("pkg/pyproject.toml", tarfile.REGTYPE, b"[build-system]\n")]
            self.archive(archive, good)
            extracted = extract_sdist(archive, root/"ok", digest(archive))
            self.assertEqual((extracted/"pyproject.toml").read_bytes(), good[0][2])
            with self.assertRaises(ValueError):
                extract_sdist(archive, root/"wrong", "0"*64)
            for i, bad in enumerate((
                good + good, good + [("other/file", tarfile.REGTYPE, b"x")],
                good + [("pkg/escape", tarfile.SYMTYPE, b"")],
                good + [("pkg/../escape", tarfile.REGTYPE, b"x")],
            )):
                self.archive(archive, bad)
                with self.subTest(index=i), self.assertRaises(ValueError):
                    extract_sdist(archive, root/str(i), digest(archive))

    def test_wheel_semantic_payload(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            a, b = root/"a.whl", root/"b.whl"
            for path, body in ((a, b"one"), (b, b"two")):
                with zipfile.ZipFile(path, "w") as archive:
                    archive.writestr("pkg/module.py", body)
            self.assertNotEqual(wheel_payload(a), wheel_payload(b))
            with zipfile.ZipFile(b, "w") as archive:
                archive.writestr("../escape", b"bad")
            with self.assertRaises(ValueError):
                wheel_payload(b)

    def fixtures(self, folder):
        cases = {}
        for case in CASES:
            (folder/(case+".request")).write_bytes(case.encode())
            for suffix in (".receipt", ".checked"):
                (folder/(case+suffix)).write_bytes(b"receipt")
            cases[case] = {"receipt_sha256": sha256(b"receipt").hexdigest(), "receipt_bytes": 7}
            if case in PROOFS:
                (folder/(case+".lean")).write_bytes(b"theorem")
                cases[case]["receiving_source_sha256"] = sha256(b"theorem").hexdigest()
        return {"cases": cases}

    def test_literal_case_replay_and_proof_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            result = self.fixtures(folder)
            actual = collect_cases(folder, result)
            context = {"checked_sha": "1"*40}
            proof = dict(format="Permansson.Research.GeneralizedReceivingExecution.v1",
                         mode="receiving_lean", source=context, release_authorized=False,
                         independent_acceptance=False, declaration_axioms={"decl": []},
                         dependency_revisions={"mathlib": "pinned"}, compiler="Lean 4",
                         compiler_log_sha256="1"*64, build_log_sha256="2"*64,
                         **actual["r6"])
            verify_receiving(proof, context, actual["r6"])
            for field in ("request_bytes_sha256", "receipt_bytes_sha256", "generated_source_sha256",
                          "source", "compiler_log_sha256", "declaration_axioms"):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    verify_receiving({**proof, field: ""}, context, actual["r6"])
            with self.assertRaises(ValueError):
                verify_receiving({**proof, "release_authorized": True}, context, actual["r6"])
            (folder/"r6.checked").write_bytes(b"forged")
            with self.assertRaises(ValueError):
                collect_cases(folder, result)

    def test_missing_case_and_forged_evidence_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            result = self.fixtures(folder)
            result["cases"].pop("exact")
            with self.assertRaises(ValueError):
                collect_cases(folder, result)
            result = self.fixtures(folder)
            result["cases"]["evidence"]["receiving_source_sha256"] = "0"*64
            with self.assertRaises(ValueError):
                collect_cases(folder, result)
