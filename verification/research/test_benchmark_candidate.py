"""Exercise the same bounded application module invoked by checkout or installed callers."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
FIXTURES = json.loads((ROOT / "verification/research/approx_equilibrium/fixtures.json").read_bytes())
X1 = {"format": "Permansson.Research.FixedBenchmark.v1", "kind": "x1"}


@unittest.skipUnless(sys.platform == "linux", "candidate single-worker scope is Linux")
class BenchmarkCandidate(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.count = 0

    def invoke(self, raw, *, expected=None, checkout=ROOT, limits=None, success=True):
        self.count += 1
        path = self.tmp / str(self.count)
        path.write_bytes(raw if isinstance(raw, bytes) else json.dumps(raw).encode())
        out = path.with_suffix(".out")
        cmd = [sys.executable, "-B", "-m", "permansson_app.benchmark_candidate",
               str(path), str(out), "--checkout", str(checkout)]
        if expected is not None:
            prior = path.with_suffix(".prior")
            prior.write_bytes(expected)
            cmd.extend(["--verify", str(prior)])
        env = {**os.environ, "PYTHONPATH": str(APP)}
        if limits:
            env["PERMANSSON_RUN_BUDGET"] = json.dumps(limits)
        proc = subprocess.run(cmd, cwd=self.tmp, env=env, capture_output=True, timeout=25)
        if not success:
            self.assertNotEqual(proc.returncode, 0)
            self.assertFalse(out.exists())
            return
        self.assertEqual(proc.returncode, 0, proc.stderr.decode())
        wire = out.read_bytes()
        report = json.loads(proc.stdout)
        self.assertEqual(report["receipt_sha256"], hashlib.sha256(wire).hexdigest())
        self.assertEqual(report["receipt_bytes"], len(wire))
        self.assertEqual(report["verified_prior_receipt"], expected is not None)
        return wire

    def test_x1_full_fixed_domain_and_stationary_targets(self):
        wire = self.invoke(X1)
        obj = json.loads(wire)
        self.assertEqual(self.invoke(X1, expected=wire), wire)
        result = obj["result"]
        expected = json.loads((ROOT / "research/paper_closures/spec/certificates/x1_exact_tables.json").read_bytes())
        self.assertEqual(result["models"], expected["models"])
        self.assertEqual(result["margins"], expected["margins"])
        self.assertEqual(sum(len(row) for v in result["models"].values() for row in v["matrix"]), 2592)
        self.assertEqual(sum(len(row) for v in result["models"].values() for row in v["values"]), 576)
        e, l = (result["baseline_occupations"][m] for m in "EL")
        self.assertEqual([len(c["state_indices"]) for c in e["classes"]], [2] * 9)
        self.assertEqual(l["classes"][0]["descriptor_replete"], "44984685451641390245/355006278148174557117")
        self.assertEqual(len(l["transient_indices"]), 2)
        self.assertEqual(obj["verification"]["lean_status"], "NOT_EXECUTED")

    def test_regret(self):
        self.verify_kind("matching", "regret")

    def test_kite(self):
        self.verify_kind("kite", "kite")

    def test_discounted(self):
        self.verify_kind("x1", "discounted")

    def test_transport(self):
        self.verify_kind("transport", "transport")

    def verify_kind(self, name, kind):
        raw = FIXTURES[name]
        wire = self.invoke(raw)
        checked = json.loads(wire)
        self.assertEqual(checked["kind"], kind)
        self.assertEqual(checked["verification"]["numeric_status"], "VERIFIED_EXACT_RATIONAL")
        self.assertFalse(checked["verification"]["original_regime_certificate"])
        self.assertEqual(self.invoke(raw, expected=wire), wire)
        checked["result"]["result"] = {"threshold_met": True}
        self.invoke(raw, expected=json.dumps(checked).encode(), success=False)

    def test_lost_tied_attainer_and_authority_escalation(self):
        good = self.invoke(X1)
        for field in ("attainers", "lean_status", "source"):
            altered = json.loads(good)
            if field == "attainers":
                altered["result"]["margins"]["E/action"]["attainers"].pop()
            elif field == "source":
                altered["source_sha256"].clear()
            else:
                altered["verification"]["lean_status"] = "CHECKED"
            self.invoke(X1, expected=json.dumps(altered).encode(), success=False)

    def test_input_limits_and_atomic_failure(self):
        for raw in (b'{"kind":"regret","kind":"x1"}', {**X1, "horizon": 2},
                    {**FIXTURES["matching"], "kind": "transport"}, b" " * 131073):
            self.invoke(raw, success=False)
        self.invoke(X1, limits={"stream_bytes": 200}, success=False)

    def test_wrong_checkout_cannot_supply_code(self):
        from shutil import copytree
        src = Path("verification/research/approx_equilibrium")
        copytree(ROOT / src, self.tmp / src)
        marker = self.tmp / "executed"
        (self.tmp / src / "regret.py").write_text(f"open({str(marker)!r}, 'w').close()")
        self.invoke(FIXTURES["matching"], checkout=self.tmp, success=False)
        self.assertFalse(marker.exists())
