"""Compiler rejections for time zero and first-entry residence on physical words."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection

ROOT = Path(__file__).resolve().parents[2]
NAMESPACE = "PermanssonResearch.Composition.ObserveFirstResidenceFixtures.Mutation"


class ObserveFirstResidenceNegativeTests(unittest.TestCase):
    def check_false_claim(self, expression):
        prefix = (
            "import PermanssonResearch.Composition.ObserveFirstResidenceFixtures\n"
            f"namespace {NAMESPACE}\n"
            "open PermanssonResearch.Composition.ObserveFirstResidence\n"
            f"theorem physical_result : {expression} = false := by decide +kernel\n"
            f"#print axioms {NAMESPACE}.physical_result\n"
        )
        mutation = f"example : {expression} = true := by\n  rw [physical_result]\n  norm_num\n"
        start = len(prefix.splitlines()) + 1
        end = start + len(mutation.splitlines()) - 1
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "ResidenceMutation.lean"
            probe.write_text(prefix + mutation + f"end {NAMESPACE}\n")
            checked = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
        self.assertTrue(semantic_rejection(checked.returncode, checked.stdout, (start, end), probe),
                        checked.stdout)
        check_axioms(checked.stdout, [f"{NAMESPACE}.physical_result"])

    def test_dummy_is_not_a_physical_transition(self):
        self.check_false_claim("checkTraceEvent .retryable target 0 0 0 (physicalWord 1 initialRead) true")

    def test_first_entry_rejects_a_retry(self):
        self.check_false_claim(
            "checkTraceEvent .firstEntry target 2 1 0 (physicalWord 3 interrupted.2.2.2) true")


if __name__ == "__main__":
    unittest.main()
