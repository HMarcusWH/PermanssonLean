from importlib.resources import files
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from permansson_app.generalized_candidate import compute, run

DATA = files("permansson_app").joinpath("data")


def example(name):
    if name == "identified":
        s = json.loads(DATA.joinpath("examples/identified_set_candidate.json").read_text())
        return {"format":"Permansson.Research.GeneralizedCandidateRequest.v1",
                "capability":"identified_model_set","mode":"conditional","subject":s}
    return json.loads(DATA.joinpath(f"generalized_{name}.v1.json").read_text())


class CandidateIntegrationTests(unittest.TestCase):
    def test_installed_selector_and_end_to_end_verification(self):
        for name in ("r6","history","ct_endpoint","identified"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                request = Path(tmp)/"input"
                request.write_text(json.dumps(example(name)))
                out, verified = Path(tmp)/"receipt", Path(tmp)/"verified"
                self.assertFalse(run(request,out)["verified_prior"])
                self.assertTrue(run(request,verified,out)["verified_prior"])
                self.assertEqual(out.read_bytes(),verified.read_bytes())
                receipt = json.loads(out.read_bytes())
                self.assertFalse(receipt["release_authorized"])
                self.assertFalse(receipt["lean_executed"])
                self.assertEqual(len(receipt["scientific_certificate_dimensions"]),9)

    def test_unknown_capability(self):
        raw = example("r6")
        for change in (dict(capability="generic_solver"),dict(mode="receiving_lean"),
                       dict(mode="production"),dict(mode="conditional")):
            with self.assertRaises(ValueError):
                compute(dict(raw,**change))

    def test_wrong_receipt_subject_premise(self):
        raw = example("r6")
        receipt = compute(raw)
        raw["subject"]["horizon"] += 1
        with self.assertRaises(ValueError):
            compute(raw,receipt)

    def test_unresolved_interval_promoted(self):
        raw = example("ct_endpoint")
        raw["subject"].update(order=0,time="1",threshold="1/2")
        out = compute(raw)
        self.assertEqual(out["result"]["strict_threshold_decision"],"UNRESOLVED")
        out["result"]["strict_threshold_decision"] = "PROVED_GREATER"
        with self.assertRaises(ValueError):
            compute(raw,out)

    def test_partial_dag_failure(self):
        raw = example("r6")
        with tempfile.TemporaryDirectory() as td:
            out, inp = Path(td)/"out", Path(td)/"request"
            inp.write_text(json.dumps(dict(raw,mode="evidence_only")))
            with self.assertRaises(ValueError):
                run(inp,out)
            self.assertFalse(out.exists())

    def test_forged_signature_replay(self):
        raw = example("identified")
        out = compute(raw)
        out["scientific_certificate_dimensions"]["independent_review"] = "SUPPORTED"
        with self.assertRaises(ValueError):
            compute(raw,out)

    def test_unqualified_os_architecture(self):
        with patch("permansson_app.generalized_candidate.platform.machine",return_value="unknown"):
            with self.assertRaisesRegex(ValueError,"Linux"):
                run(Path("request"),Path("out"))

    def test_registered_source_reference_requires_literal_source(self):
        catalog = json.loads(DATA.joinpath("generalized_theorems.v1.json").read_text())
        name, entry = next(iter(catalog.items()))
        # Installed tests run independently of a repository. The negative controls
        # can exercise the consumer using only its canonical packaged reference.
        subject = {"declaration":name, "source_text":"wrong module"}
        raw = {"format":"Permansson.Research.GeneralizedCandidateRequest.v1", "capability":"theorem_evidence",
               "mode":"evidence_only","subject":subject}
        for payload in (subject, dict(subject,declaration="unknown"), dict(subject,source_sha256=entry["source_sha256"])):
            with self.assertRaises(ValueError):
                compute(dict(raw,subject=payload))
