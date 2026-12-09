from hashlib import sha256
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"apps/permansson/application-successor/src"))
from permansson_app.generalized_candidate import compute


class TheoremReferences(unittest.TestCase):
    def test_every_registered_module_matches_actual_source(self):
        catalog = json.loads(files("permansson_app").joinpath("data/generalized_theorems.v1.json").read_bytes())
        for name, row in catalog.items():
            raw = (ROOT/row["source_path"]).read_bytes()
            self.assertEqual(sha256(raw).hexdigest(),row["source_sha256"])
            request = {"format":"Permansson.Research.GeneralizedCandidateRequest.v1","mode":"evidence_only",
                       "capability":"theorem_evidence","subject":{"declaration":name,"source_text":raw.decode()}}
            receipt = compute(request)
            self.assertEqual(compute(request,receipt), receipt)
            self.assertFalse(receipt["lean_executed"])
            self.assertEqual(receipt["scientific_certificate_dimensions"]["lean"], "UNASSESSED")
            self.assertEqual(receipt["scientific_certificate_dimensions"]["numeric"], "UNASSESSED")
            self.assertEqual(receipt["scientific_certificate_dimensions"]["source"], "SUPPORTED")
            with self.assertRaises(ValueError):
                compute(request,dict(receipt,lean_executed=True))
