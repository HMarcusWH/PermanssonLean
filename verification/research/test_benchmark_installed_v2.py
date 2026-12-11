"""Standalone fixed-resource benchmark route; no repository source checkout."""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
sys.path.insert(0, str(APP))

from permansson_app.benchmark_sources import PINNED
from permansson_app.benchmarks_v2.source_contract import (
    BUNDLE_NAME, BUNDLE_SHA256, staged_sources, verified_bundle,
)

FIXTURES = json.loads((ROOT / "verification/research/approx_equilibrium/fixtures.json").read_bytes())
GOLDEN = json.loads((ROOT / "research/paper_closures/spec/certificates/x1_exact_tables.json").read_bytes())
X1 = {"format": "Permansson.Research.FixedBenchmark.v1", "kind": "x1"}


class PackagedBenchmarkSources(unittest.TestCase):
    def test_exact_fifteen_file_closure_and_historical_bytes(self):
        sources = verified_bundle()
        self.assertEqual(set(sources), set(PINNED))
        self.assertEqual(len(sources), 15)
        for name, contents in sources.items():
            self.assertEqual(hashlib.sha256(contents).hexdigest(), PINNED[name])
            self.assertEqual(contents, (ROOT / name).read_bytes())
        raw = (APP / "permansson_app/data" / BUNDLE_NAME).read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), BUNDLE_SHA256)

    def test_private_stage_is_read_only_and_removed(self):
        with staged_sources() as root:
            original = root
            self.assertEqual({str(p.relative_to(root)) for p in root.rglob("*") if p.is_file()},
                             set(PINNED))
            self.assertFalse(root.stat().st_mode & 0o222)
            for name in PINNED:
                self.assertEqual(stat.S_IMODE((root / name).stat().st_mode), 0o400)
                self.assertEqual(hashlib.sha256((root / name).read_bytes()).hexdigest(), PINNED[name])
        self.assertFalse(original.exists())


@unittest.skipUnless(sys.platform == "linux", "installed candidate selects Linux single-worker scope")
class InstalledBenchmarkStandalone(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.tmp = Path(temporary.name)
        self.installed = self.tmp / "installed"
        self.installed.mkdir()
        # This is an installation-layout replay, not an assertion that a wheel
        # was built. Full artifact qualification runs the same entry point.
        shutil.copytree(APP / "permansson_app", self.installed / "permansson_app",
                        ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
        self.work = self.tmp / "work"
        self.work.mkdir()
        self.count = 0

    def invoke(self, request, *, expected=None, success=True, limits=None):
        self.count += 1
        path = self.work / f"request-{self.count}.json"
        path.write_bytes(request if type(request) is bytes else json.dumps(request).encode())
        output = self.work / f"result-{self.count}.json"
        bootstrap = ("import sys; sys.path.insert(0,sys.argv[1]); "
                     "from permansson_app.benchmarks_v2.installed import main; "
                     "raise SystemExit(main(sys.argv[2:]))")
        command = [sys.executable, "-I", "-S", "-B", "-c", bootstrap,
                   str(self.installed), str(path), str(output)]
        if expected is not None:
            prior = self.work / f"prior-{self.count}.json"
            prior.write_bytes(json.dumps(expected).encode())
            command += ["--verify", str(prior)]
        # Even a hostile caller's cwd/PYTHONPATH cannot provide verification code.
        environment = {**os.environ, "PYTHONPATH": str(self.work)}
        if limits is not None:
            environment["PERMANSSON_RUN_BUDGET"] = json.dumps(limits)
        process = subprocess.run(command, cwd=self.work, env=environment,
                                 capture_output=True, timeout=30)
        if not success:
            self.assertNotEqual(process.returncode, 0)
            self.assertFalse(output.exists())
            return process
        self.assertEqual(process.returncode, 0, process.stderr.decode())
        raw = output.read_bytes()
        report = json.loads(process.stdout)
        self.assertEqual(report["receipt_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(report["receipt_bytes"], len(raw))
        self.assertEqual(report["verified_prior_receipt"], expected is not None)
        self.assertEqual(report["bundle_sha256"], BUNDLE_SHA256)
        self.assertEqual(report["source_mode"], "PACKAGED_FIXED_SOURCE_CLOSURE")
        return json.loads(raw), report

    def test_full_x1_tables_and_occupation_targets(self):
        receipt, _ = self.invoke(X1)
        self.assertEqual(receipt["format"], "Permansson.App.InstalledBenchmarkCandidate.v2")
        candidate = receipt["candidate"]
        result = candidate["result"]
        self.assertEqual(result["models"], GOLDEN["models"])
        self.assertEqual(result["margins"], GOLDEN["margins"])
        self.assertEqual(len(result["models"]), 8)
        self.assertTrue(all(len(model["matrix"]) == 18 for model in result["models"].values()))
        self.assertEqual(sum(len(row) for model in result["models"].values()
                             for row in model["matrix"]), 2592)
        self.assertEqual(sum(len(row) for model in result["models"].values()
                             for row in model["values"]), 576)
        self.assertEqual(result["baseline_occupations"]["L"]["classes"][0]["descriptor_replete"],
                         "44984685451641390245/355006278148174557117")
        self.assertEqual(candidate["verification"]["lean_status"], "NOT_EXECUTED")
        self.assertFalse(candidate["verification"]["original_regime_certificate"])
        replay, _ = self.invoke(X1, expected=receipt)
        self.assertEqual(replay, receipt)

    def test_four_original_ae_operations_standalone(self):
        for name, kind in (("matching", "regret"), ("kite", "kite"),
                           ("x1", "discounted"), ("transport", "transport")):
            with self.subTest(kind=kind):
                request = FIXTURES[name]
                receipt, _ = self.invoke(request)
                candidate = receipt["candidate"]
                self.assertEqual(candidate["kind"], kind)
                self.assertEqual(candidate["verification"]["numeric_status"],
                                 "VERIFIED_EXACT_RATIONAL")
                replay, _ = self.invoke(request, expected=receipt)
                self.assertEqual(replay, receipt)

    def test_hostile_ambient_research_module_cannot_execute(self):
        marker = self.work / "ambient-executed"
        poison = self.work / "verification"
        poison.mkdir()
        (poison / "__init__.py").write_text(f"open({str(marker)!r},'w').close()\nraise RuntimeError('poison')\n")
        from unittest.mock import patch
        from permansson_app.benchmarks_v2.installed import compute_installed
        foreign = object()
        with patch.dict(sys.modules, {"verification.injected": foreign}):
            with self.assertRaisesRegex(ValueError, "ambient research modules"):
                compute_installed(json.dumps(FIXTURES["matching"]).encode())
            receipt, _ = self.invoke(FIXTURES["matching"])
            self.assertEqual(receipt["candidate"]["kind"], "regret")
            self.invoke(X1)
            replay, _ = self.invoke(FIXTURES["matching"], expected=receipt)
            self.assertEqual(replay, receipt)
            self.assertIs(sys.modules["verification.injected"], foreign)
        self.assertFalse(marker.exists())
        self.assertFalse((self.installed / "verification").exists())

    def test_modified_packaged_source_is_rejected_before_import(self):
        resource = self.installed / "permansson_app/data" / BUNDLE_NAME
        contents = json.loads(resource.read_bytes())
        marker = self.work / "modified-executed"
        name = "verification/research/approx_equilibrium/__init__.py"
        contents["sources"][name] = f"open({str(marker)!r},'w').close()\n"
        resource.write_text(json.dumps(contents))
        self.invoke(FIXTURES["matching"], success=False)
        self.assertFalse(marker.exists())

    def test_missing_resource_is_not_checkout_fallback(self):
        resource = self.installed / "permansson_app/data" / BUNDLE_NAME
        resource.unlink()
        self.invoke(X1, success=False)

    def test_source_and_claim_substitution_are_rejected(self):
        receipt, _ = self.invoke(X1)
        for mutation in ("source", "authority", "model", "two_worlds", "missing_start"):
            forged = copy.deepcopy(receipt)
            if mutation == "source":
                forged["bundle_sha256"] = "0" * 64
            elif mutation == "authority":
                forged["candidate"]["verification"]["lean_status"] = "COMPILED"
            elif mutation == "model":
                first = next(iter(forged["candidate"]["result"]["models"].values()))
                first["matrix"][0][0] = "123"
            elif mutation == "two_worlds":
                first = next(iter(forged["candidate"]["result"]["models"].values()))
                first["matrix"] = [row[:2] for row in first["matrix"][:2]]
            else:
                first = next(iter(forged["candidate"]["result"]["models"].values()))
                first["values"] = first["values"][:-1]
            self.invoke(X1, expected=forged, success=False)

    def test_outside_kite_cannot_be_promoted_to_repair(self):
        request = copy.deepcopy(FIXTURES["kite"])
        request["x"] = ["0", "1"]
        receipt, _ = self.invoke(request)
        result = receipt["candidate"]["result"]
        self.assertEqual(result["result"]["branch"], "OUTSIDE_KITE")
        self.assertIsNone(result["result"]["output"])
        forged = copy.deepcopy(receipt)
        forged["candidate"]["result"]["result"]["branch"] = "UNCHANGED"
        self.invoke(request, expected=forged, success=False)

    def test_ae_dimensions_units_and_modes_remain_closed(self):
        too_large = copy.deepcopy(FIXTURES["matching"])
        too_large["x"] = ["1/17"] * 17
        changed_units = copy.deepcopy(FIXTURES["matching"])
        changed_units["R"][0][0] = "2"
        for request in (
            too_large,
            changed_units,
            {**FIXTURES["matching"], "learner": "global"},
            {**FIXTURES["x1"], "states": 7},
            {**FIXTURES["transport"], "comparison": [0]},
        ):
            self.invoke(request, success=False)

    def test_requests_keep_original_limits_and_atomic_failure(self):
        for request in (
            {**X1, "horizon": 2},
            {**X1, "checkout": str(ROOT)},
            b'{"kind":"x1","kind":"regret"}',
            b" " * 131073,
        ):
            self.invoke(request, success=False)
        self.invoke(X1, limits={"stream_bytes": 100}, success=False)

    def test_existing_destination_is_preserved(self):
        # The API's hard-link publication refuses an existing output.
        existing = self.work / "kept.json"
        existing.write_bytes(b"keep")
        request = self.work / "publish.json"
        request.write_text(json.dumps(X1))
        bootstrap = ("import sys; sys.path.insert(0,sys.argv[1]); "
                     "from permansson_app.benchmarks_v2.installed import main; "
                     "raise SystemExit(main(sys.argv[2:]))")
        process = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", bootstrap, str(self.installed),
             str(request), str(existing)],
            cwd=self.work, capture_output=True, timeout=30)
        self.assertNotEqual(process.returncode, 0)
        self.assertEqual(existing.read_bytes(), b"keep")


if __name__ == "__main__":
    unittest.main()
