import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from verification.research.xcomp import provider_replay as replay


class ProviderReplayTests(unittest.TestCase):
    def test_gram_recipe_retains_distinct_historical_roles(self):
        matrix = json.loads(replay.MATRIX.read_bytes())
        roles = replay.inventory()
        self.assertEqual(matrix["profiles"]["signed-gram"]["source_role"], "ZE")
        self.assertEqual(len({roles[x]["commit"] for x in ("Z", "ZG", "ZE")}), 3)
        self.assertEqual(matrix["profiles"]["opica"]["source_role"], "ZP")
        self.assertNotEqual(roles["P"]["commit"], roles["ZP"]["commit"])
        self.assertNotEqual(roles["F"]["commit"], matrix["profiles"]["ffbbp"]["source"]["commit"])

    def test_compiler_and_lock_substitution(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            digest = hashlib.sha256(b"real component").hexdigest()
            with self.assertRaises(FileNotFoundError):
                replay.toolchain(p, {"linux_x86_64_binaries": {"lean": digest}})
            (p / "lean").write_text("Lean (version 4.35.0, valid looking stdout)")
            with self.assertRaisesRegex(ValueError, "toolchain"):
                replay.toolchain(p, {"linux_x86_64_binaries": {"lean": digest}})
            (p / "lake-manifest.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "lock"):
                replay.package_paths(p, digest)

    def test_checkout_identity_and_dirty_or_skipped_source(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            def git(*args):
                subprocess.run(["git", "-C", str(p), *args], check=True, capture_output=True)
            git("init", "-q")
            f = p / "Example.lean"
            f.write_text("theorem valid : True := True.intro")
            git("add", f.name)
            git("-c", "user.name=test", "-c", "user.email=test@localhost", "commit", "-qm", "fixture")
            spec = {k: replay.git(p, "rev-parse", ref).decode().strip() for k, ref in
                    [("commit", "HEAD"), ("tree", "HEAD^{tree}")]}
            replay.checkout(p, spec)
            with self.assertRaisesRegex(ValueError, "commit"):
                replay.checkout(p, {**spec, "commit": "a" * 40})
            f.write_text("axiom valid : False")
            with self.assertRaisesRegex(ValueError, "dirty"):
                replay.checkout(p, spec)
            git("update-index", "--assume-unchanged", f.name)
            with self.assertRaisesRegex(ValueError, "hidden index"):
                replay.checkout(p, spec)

    def test_exact_lock_rejects_wrong_installed_mathlib_revision(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            pkg = root / ".lake/packages/mathlib"
            pkg.mkdir(parents=True)
            for args in [("init", "-q"), ("-c", "user.name=test", "-c", "user.email=test@localhost",
                                          "commit", "-q", "--allow-empty", "-m", "other revision")]:
                subprocess.run(["git", "-C", str(pkg), *args], check=True, capture_output=True)
            lock = root / "lake-manifest.json"
            lock.write_text(json.dumps({"packagesDir": ".lake/packages", "packages": [
                {"name": "mathlib", "type": "git", "rev": "0" * 40}]}))
            with self.assertRaisesRegex(ValueError, "wrong package revision"):
                replay.package_paths(root, replay.sha(lock))

    def test_imports_reject_foreign_and_shadow_objects(self):
        with tempfile.TemporaryDirectory() as d:
            tmp = Path(d)
            roots = {k: tmp / k for k in ("fresh", "mathlib")}
            rel = Path("FFBBP/Concrete.olean")
            for base in roots.values():
                (base / rel.parent).mkdir(parents=True)
            (roots["mathlib"] / rel).write_bytes(b"stale")
            with self.assertRaisesRegex(ValueError, "stale"):
                replay.objects(["FFBBP.Concrete"], roots, ("FFBBP.",))
            (roots["fresh"] / rel).write_bytes(b"fresh")
            with self.assertRaisesRegex(ValueError, "shadowed"):
                replay.objects(["FFBBP.Concrete"], roots, ("FFBBP.",))
            (roots["mathlib"] / rel).unlink()
            (roots["fresh"] / rel).unlink()
            (roots["fresh"] / rel).symlink_to(tmp / "ambient.olean")
            (tmp / "ambient.olean").write_bytes(b"ambient")
            with self.assertRaisesRegex(ValueError, "linked"):
                replay.objects(["FFBBP.Concrete"], roots, ("FFBBP.",))

    def test_forged_outputs_cannot_supply_the_proposition(self):
        spec = json.loads(replay.MATRIX.read_bytes())["profiles"]["ffbbp"]["exports"][0]
        row = {"declaration": spec["declaration"], "consumer": spec["consumer"], "universes": spec["universes"],
               "axioms": [], "type": "True", "consumerType": "True", "proof": "True.intro"}
        with self.assertRaisesRegex(ValueError, "wrong proof"):
            replay.check_ffbbp_export("XCOMP_PROOF " + json.dumps(row), [spec])
        for output in ("", 'XCOMP_MODULES ["Foo","Foo"]', 'XCOMP_MODULES ["../bad"]',
                       'XCOMP_MODULES ["Foo"]\nXCOMP_MODULES ["Foo"]'):
            with self.subTest(output=output), self.assertRaises(ValueError):
                replay.modules(output)
