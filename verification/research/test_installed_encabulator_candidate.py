"""Built-wheel receiving checks and exact prebuilt-archive identity boundaries.

Synthetic ELF-prefix files exercise archive checks only. They are never executed
or counted as native provider qualification.
"""
from copy import deepcopy
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor"
sys.path.insert(0, str(APP / "src"))

from permansson_app.errors import AppError
from permansson_app.federation import encabulator_candidate_v2 as check
from permansson_app.federation import provider_artifacts_v2 as artifacts
from permansson_app.identity import canonical_bytes
from verification.research.locked_test_environment import run_in_locked_environment


def installation(root):
    root.mkdir()
    components, assets = {}, {}
    for role in sorted(artifacts.COMPONENTS):
        native = role in ("matrix_driver", "rust_verifier", "node", "python")
        path = ("bin/" if native else "runtime/") + role
        data = (b"\x7fELF synthetic test identity, never executed " if native else b"test data ") + role.encode()
        target = root / path
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data)
        target.chmod(0o755 if native else 0o644)
        components[role] = path
        assets[path] = {"sha256": sha256(data).hexdigest(), "bytes": len(data), "kind": "elf" if native else "script"}
    manifest = {"format": artifacts.FORMAT, "sources": deepcopy(artifacts.SOURCES),
                "rule_registries": artifacts.REGISTRY, "locks": artifacts.LOCKS,
                "components": components, "files": assets}
    raw = canonical_bytes(manifest)
    (root / artifacts.MANIFEST).write_bytes(raw)
    return artifacts.InstallationExpectation(sha256(raw).hexdigest()), manifest


class ProviderArtifactsV2Tests(unittest.TestCase):
    def test_asset_reader_rejects_fifo_and_linked_ancestry_without_waiting(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            plain = root / "plain"
            plain.mkdir()
            (plain / "asset").write_bytes(b"bounded data")
            linked = root / "linked"
            linked.symlink_to(plain, target_is_directory=True)
            for path in (linked / "asset",):
                with self.assertRaises(AppError):
                    with artifacts._open_ordinary(path):
                        pass
            fifo = root / "fifo"
            os.mkfifo(fifo)
            with self.assertRaises(AppError):
                with artifacts._open_ordinary(fifo):
                    pass

    def test_exact_prebuilt_archive_installs_once_without_native_authority(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            expected, _ = installation(root / "source")
            package = root / "provider.tar"
            with tarfile.open(package, "w") as archive:
                for path in sorted((root / "source").rglob("*")):
                    archive.add(path, arcname=path.relative_to(root / "source").as_posix(), recursive=False)
            expected = artifacts.InstallationExpectation(expected.manifest_sha256, sha256(package.read_bytes()).hexdigest())
            result = artifacts.install_archive(package, expected, root / "installed")
            self.assertEqual(result["files"], len(artifacts.COMPONENTS))
            self.assertFalse(result["native_execution_observed"])
            self.assertFalse(result["runtime_closure_qualified"])
            self.assertEqual(artifacts.verify_installation(root / "installed", expected), result)
            with self.assertRaises(AppError):
                artifacts.install_archive(package, expected, root / "installed")

    def test_changed_binary_missing_component_extra_asset_and_wrong_lock_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "installed"
            expected, manifest = installation(root)
            target = root / manifest["components"]["matrix_driver"]
            original = target.read_bytes()
            target.write_bytes(original + b"tampered")
            with self.assertRaises(AppError):
                artifacts.verify_installation(root, expected)
            target.write_bytes(original)
            extra = root / "extra"
            extra.write_text("unselected runtime")
            with self.assertRaises(AppError):
                artifacts.verify_installation(root, expected)
            extra.unlink()
            target.unlink()
            with self.assertRaises(FileNotFoundError):
                artifacts.verify_installation(root, expected)
            target.write_bytes(original)
            target.chmod(0o755)
            manifest["locks"] = {**manifest["locks"], "verifier": "0" * 64}
            raw = canonical_bytes(manifest)
            (root / artifacts.MANIFEST).write_bytes(raw)
            with self.assertRaises(AppError):
                artifacts.verify_installation(root, artifacts.InstallationExpectation(sha256(raw).hexdigest()))

    def test_archive_path_traversal_links_duplicates_and_wrong_hash_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            for name, kind, duplicate in (("../escape", tarfile.REGTYPE, False),
                                          ("escape", tarfile.SYMTYPE, False),
                                          ("escape", tarfile.LNKTYPE, False),
                                          ("same", tarfile.REGTYPE, True)):
                package = root / "bad.tar"
                with tarfile.open(package, "w") as archive:
                    for _ in range(2 if duplicate else 1):
                        member = tarfile.TarInfo(name)
                        member.type = kind
                        member.linkname = "outside"
                        member.size = 0
                        archive.addfile(member, io.BytesIO())
                expected = artifacts.InstallationExpectation("1" * 64, sha256(package.read_bytes()).hexdigest())
                with self.subTest(name=name, kind=kind), self.assertRaises(AppError):
                    artifacts.install_archive(package, expected, root / "output")
                self.assertFalse((root / "output").exists())
            with self.assertRaises(AppError):
                artifacts.install_archive(package, artifacts.InstallationExpectation("1" * 64, "2" * 64), root / "output")

    def test_matching_assets_cannot_bypass_missing_aggregate_backend(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "installed"
            expected, _ = installation(root)
            request = {"format": check.REQUEST, "operation": "matrix_product", "profile": "i64",
                       "left": [["1"]], "right": [["1"]]}
            with self.assertRaises(AppError) as failure:
                check.execute(request, dispatch="provider_root", expectation=expected, provider_root=root)
            self.assertEqual(failure.exception.code, "PLATFORM_UNQUALIFIED")


class InstalledEncabulatorWheelTests(unittest.TestCase):
    def test_real_wheel_imports_and_checks_without_research_checkout(self):
        if run_in_locked_environment(self, require_pip=True):
            return
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            source = root / "source"
            shutil.copytree(APP, source, ignore=shutil.ignore_patterns("__pycache__", "build", "dist", "*.egg-info", ".pytest_cache"))
            wheels, target = root / "wheels", root / "installed"
            build = subprocess.run([sys.executable, "-m", "pip", "wheel", "--no-index", "--no-deps",
                                    "--no-build-isolation", "--wheel-dir", str(wheels), str(source)],
                                   cwd=root, capture_output=True, timeout=120)
            self.assertEqual(build.returncode, 0, build.stderr.decode(errors="replace")[-4000:])
            wheel, = wheels.glob("*.whl")
            install = subprocess.run([sys.executable, "-m", "pip", "install", "--no-index", "--no-deps",
                                      "--target", str(target), str(wheel)], cwd=root, capture_output=True, timeout=120)
            self.assertEqual(install.returncode, 0, install.stderr.decode(errors="replace")[-4000:])
            code = """
import json,sys
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from permansson_app.federation import encabulator_candidate_v2 as c
from importlib.resources import files
assert Path(c.__file__).is_relative_to(Path(sys.argv[1]))
assert not any(k == 'research' or k.startswith('research.') for k in sys.modules)
request={'format':c.REQUEST,'operation':'matrix_product','profile':'i64','left':[['2']],'right':[['3']]}
receipt=c.check_candidate(request,{'matrix':[['6']]})
assert receipt['result']['matrix']==[['6']]
assert all(value is False for value in receipt['authority'].values())
for name in ('typed_exchange.v2.schema.json','proof_execution_receipt.v2.schema.json','external_arithmetic.v2.schema.json'):
 assert json.loads(files('permansson_app').joinpath('data/schemas/'+name).read_text())['$id'].startswith('urn:permansson:')
print('installed independent checks passed; no native execution')
"""
            smoke = subprocess.run([sys.executable, "-I", "-c", code, str(target)], cwd=root,
                                   capture_output=True, timeout=30)
            self.assertEqual(smoke.returncode, 0, smoke.stderr.decode(errors="replace"))
            self.assertIn(b"installed independent checks passed", smoke.stdout)


if __name__ == "__main__":
    unittest.main()
