"""Compile the selected partial-observation, identification, and sampling-law proofs."""
from pathlib import Path
import re
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]


class MathematicalReceiptTests(unittest.TestCase):
    def test_examples_and_transitive_axioms(self):
        probe = ROOT / "verification/research/identification/SemanticCases.lean"
        run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, timeout=900,
                             capture_output=True, text=True)
        log = run.stdout + run.stderr
        self.assertEqual(run.returncode, 0, log)
        self.assertNotIn("sorryAx", log)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for label in re.findall(r"^#print axioms ([\w.]+)$", probe.read_text(), re.M):
            self.assertIn(label, log)
        for axioms in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log):
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, allowed)
