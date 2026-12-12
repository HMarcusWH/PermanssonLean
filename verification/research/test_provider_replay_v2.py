"""Adversarial v2 boundaries; fixtures do not assert native compiler execution."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verification.research.xcomp import closure_audit_v2 as closure
from verification.research.xcomp import replay_v2 as replay

BANNER = "Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit " + "a" * 40 + ", Release)"


def header(version="4.34.0", commit="a" * 40):
    return b"olean\x02\x01" + version.encode().ljust(33, b"\0") + commit.encode() + b"synthetic object"


class ProviderReplayV2Tests(unittest.TestCase):
    def test_I04_D01_cross_version_or_build_object(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "Module.olean"
            path.write_bytes(header())
            self.assertEqual(closure.object_version(path, BANNER)["version"], "4.34.0")
            for content in (header("4.35.0"), header(commit="b" * 40), b"not an olean"):
                path.write_bytes(content)
                with self.assertRaises(ValueError):
                    closure.object_version(path, BANNER)

    def test_I04_D02_shadow_ambient_and_stale_provider_imports(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            roots = {role: root / role for role in ("fresh", "package", "sysroot")}
            for path in roots.values():
                (path / "FFBBP").mkdir(parents=True)
            own = roots["fresh"] / "FFBBP/Selected.olean"
            own.write_bytes(header())
            found = closure.loaded_closure(["FFBBP.Selected"], roots, ("FFBBP.",), BANNER)
            self.assertFalse(found["native_execution_observed"])
            signature = own.with_suffix(".ir.sig")
            signature.write_bytes(b"first")
            def observe(**kwargs):
                return closure.loaded_closure(["FFBBP.Selected"], roots, ("FFBBP.",), BANNER,
                                              include_ir_signatures=True, **kwargs)
            pinned = observe()["imports"]
            self.assertIn(".ir.sig", pinned["FFBBP.Selected"]["files"])
            self.assertEqual(found, closure.loaded_closure(["FFBBP.Selected"], roots, ("FFBBP.",), BANNER))
            signature.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "loaded object bytes"):
                observe(expected=pinned)
            signature.unlink()
            with self.assertRaisesRegex(ValueError, "loaded object bytes"):
                observe(expected=pinned)
            shadow = roots["package"] / "FFBBP/Selected.olean"
            shadow.write_bytes(header())
            with self.assertRaises(ValueError):
                closure.loaded_closure(["FFBBP.Selected"], roots, ("FFBBP.",), BANNER)
            own.unlink()
            with self.assertRaises(ValueError):
                closure.loaded_closure(["FFBBP.Selected"], roots, ("FFBBP.",), BANNER)
            shadow.unlink()
            ambient = root / "ambient.olean"
            ambient.write_bytes(header())
            own.symlink_to(ambient)
            with self.assertRaises(ValueError):
                closure.loaded_closure(["FFBBP.Selected"], roots, ("FFBBP.",), BANNER)

    def test_I04_D03_fixed_historical_manifest_and_toolchain_matrix(self):
        matrix, scenarios = replay.policies()
        self.assertEqual(set(scenarios), replay.KINDS)
        self.assertEqual({row["toolchain"] for row in matrix["profiles"].values()},
                         {"leanprover/lean4:v4.33.0-rc2", "leanprover/lean4:v4.34.0", "leanprover/lean4:v4.35.0"})
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "matrix.json"
            changed = deepcopy(matrix)
            changed["profiles"]["ffbbp"]["lock_sha256"] = "0" * 64
            path.write_text(json.dumps(changed))
            with patch.object(replay, "MATRIX", path), self.assertRaises(ValueError):
                replay.policies()

    def test_I04_D04_missing_runtime_cannot_use_stale_stdout(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "toolchain").mkdir()
            matrix, _ = replay.policies()
            profile = matrix["profiles"]["ffbbp"]
            (root / "lean-version.stdout").write_text(profile["linux_x86_64_version"])
            with self.assertRaises(FileNotFoundError):
                replay.legacy.toolchain(root / "toolchain", profile)
            # No public data-inspection helper supplies a native execution flag.
            self.assertNotIn("native_execution_observed", matrix)

    def test_I04_D05_ZE_ZG_ZP_roles_cannot_be_substituted(self):
        matrix, _ = replay.policies()
        self.assertEqual(matrix["profiles"]["signed-gram"]["source_role"], "ZE")
        self.assertEqual(matrix["profiles"]["opica"]["source_role"], "ZP")
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "matrix.json"
            for role in ("ZG", "ZP"):
                changed = deepcopy(matrix)
                changed["profiles"]["signed-gram"]["source_role"] = role
                path.write_text(json.dumps(changed))
                with patch.object(replay, "MATRIX", path), self.assertRaises(ValueError):
                    replay.policies()

    def test_I04_D06_strict_FFBBP_policy_cannot_be_weakened(self):
        row = {"declaration": "Selected.theorem", "type": "synthetic exact type",
               "proof": "synthetic exact proof", "axioms": [], "universes": []}
        expected = {"declaration": row["declaration"], "type_sha256": sha256(row["type"].encode()).hexdigest(),
                    "proof_sha256": sha256(row["proof"].encode()).hexdigest(), "axioms": []}
        self.assertEqual(len(closure.exact_exports([row], [expected], strict=True)), 1)
        changed, reference = deepcopy(row), deepcopy(expected)
        changed["axioms"] = reference["axioms"] = ["propext"]
        with self.assertRaises(ValueError):
            closure.exact_exports([changed], [reference], strict=True)
        for field in ("type", "proof", "declaration"):
            changed = {**row, field: "different"}
            with self.subTest(field=field), self.assertRaises(ValueError):
                closure.exact_exports([changed], [expected], strict=True)

    def test_sources_toolchains_and_artifacts_must_have_disjoint_roots(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            replay.disjoint_roots([root / "source", root / "compiler", root / "output"])
            for paths in ([root, root / "output"], [root / "same", root / "same"]):
                with self.assertRaises(ValueError):
                    replay.disjoint_roots(paths)

    def test_native_replay_requires_explicit_pinned_tools_before_execution(self):
        _, selected = replay.policies()
        reference = selected["encabulator-native"]["provenance"]
        with patch.object(replay.legacy, "invoke", side_effect=AssertionError("must not run")):
            with self.assertRaisesRegex(ValueError, "explicit"):
                replay.native_tooling(None, None, reference)
            with tempfile.TemporaryDirectory() as work:
                root = Path(work)
                for name in ("rustc", "cargo", "node"):
                    path = root / name
                    path.write_text("#!/bin/sh\nexit 0\n")
                    path.chmod(0o755)
                with self.assertRaisesRegex(ValueError, "historical pin"):
                    replay.native_tooling(root, root / "node", reference)


if __name__ == "__main__":
    unittest.main()
