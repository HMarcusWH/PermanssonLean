"""Real positive, axiom, and wrong-conclusion elaborations for both scoped nonfinite claims."""
from pathlib import Path
import sys
import tempfile
import unittest

from application_proof_execution import ROOT, observing
from permansson_app.errors import AppError
from permansson_app.expert.nonfinite_contract import ATTAINMENT, DUALITY
from permansson_app.proof.evidence_consumer import verify_execution

sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/tests"))
from test_candidate_evidence_routes import MODEL, Receiver


class ApplicationProofExecution(unittest.TestCase):
    def test_real_first_moment_receivers(self):
        with tempfile.TemporaryDirectory() as tmp, observing(ROOT) as observe:
            for i, theorem in enumerate((DUALITY, ATTAINMENT)):
                with self.subTest(theorem=theorem):
                    parent = Path(tmp) / str(i)
                    parent.mkdir()
                    request = {**MODEL, "theorem": theorem}
                    root = parent / "execution"
                    local = observe(request, root)
                    self.assertEqual(local["status"], "LOCAL_PINNED_COMPILER")
                    self.assertFalse(local["origin_authenticated"])
                    self.assertFalse(local["independent_math_certification"])
                    # This temporary test key exercises the receiver end-to-end. It is never distributed.
                    rcv = Receiver(parent, "proof_execution", local["source"], request)
                    manifest = local["manifest"]
                    signed = rcv.envelope(manifest)
                    rcv.write("model", {**request, "right_dirac_atom": 4})
                    with self.assertRaisesRegex(AppError, "outside the selected request"):
                        verify_execution(rcv.receiver, root, manifest, signed)
                    rcv.write("model", request)
                    receipt = verify_execution(rcv.receiver, root, manifest, signed)
                    self.assertTrue(receipt["origin_authenticated"])
                    self.assertEqual(receipt["subject_sha256"], local["subject_sha256"])
                    self.assertFalse(receipt["hosted_run_authenticated"])
                    self.assertFalse(receipt["numeric_evaluation"])
                    self.assertFalse(receipt["application_release_authorized"])


if __name__ == "__main__":
    unittest.main()
