"""Source lookup and typed premise controls. Signed fixtures are synthetic logs,
authenticated with real ephemeral test keys; they never claim local compilation.
"""
from copy import deepcopy
from hashlib import sha256
from importlib.resources import files
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import jsonschema

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from test_candidate_evidence_routes import Receiver
from test_subject_binding_v2 import DESCRIPTOR, fixture
from permansson_app.bundle import create_detached_manifest
from permansson_app.errors import AppError
from permansson_app.expert import theorem_evidence_v2 as evidence
from permansson_app.expert import typed_premises_v2 as premises
from permansson_app.expert.nonfinite_contract import ATTAINMENT
from permansson_app.federation.trust_policy_v2 import PURPOSE
from permansson_app.identity import canonical_bytes


def query(entry="first_moment_duality"):
    index = evidence.catalog_index()
    row = next(item for item in index["entries"] if item["id"] == entry)
    return {"format": evidence.LOOKUP, "entry": entry, "catalog_sha256": index["catalog_sha256"],
            "source_sha256": row["source_sha256"]}


def dirac_query(entry="first_moment_duality"):
    request = {**query(entry), "format": evidence.DIRAC, "model": deepcopy(DESCRIPTOR["request"])}
    if entry == "first_moment_dual_attainment":
        request["model"]["theorem"] = ATTAINMENT
    return request


def contract(expected):
    selected = evidence.lookup(query())["entry"]
    model = deepcopy(DESCRIPTOR["request"])
    rows = []
    for i, identifier in enumerate(selected["required_premise_roles"]):
        original = expected["declarations"][0]
        rows.append({"id": identifier, "elaborated_type": original["elaborated_type"] if i == 0 else
                     "Synthetic receiver premise type " + identifier,
                     "universes": original["universes"], "allowed_axioms": original["axioms"],
                     "model_sha256": sha256(canonical_bytes(model)).hexdigest(),
                     "subject_sha256": expected["subject_sha256"], "declaration": original["declaration"],
                     "source": expected["source"], "attempt": expected["attempt"]})
    return {"format": premises.CONTRACT, "catalog_entry": selected["id"],
            "catalog_sha256": query()["catalog_sha256"], "theorem_source": selected["source"],
            "expected_theorem_type": "Synthetic receiver-selected target type; no compiler export claimed",
            "model": model, "premises": rows}


class NonfiniteEvidenceV2Tests(unittest.TestCase):
    def test_versioned_schema_keeps_lookup_and_generated_sources_unexecuted(self):
        schema = json.loads(files("permansson_app").joinpath("data/schemas/nonfinite_expert.v2.schema.json").read_text())
        jsonschema.Draft202012Validator.check_schema(schema)
        validator = jsonschema.Draft202012Validator(schema)
        _, _, expected = fixture()
        for value in (query(), evidence.lookup(query()), dirac_query(), evidence.prepare_dirac(dirac_query()),
                      contract(expected), premises.match_premises(contract(expected), {})):
            validator.validate(value)
        forged = evidence.lookup(query())
        forged["compiled_proof"] = True
        with self.assertRaises(jsonschema.ValidationError):
            validator.validate(forged)

    def test_I18_D01_bare_declaration_is_not_a_pinned_theorem_request(self):
        for value in ("PermanssonResearch.Probability.firstMoment_couplingW1_eq_dual_supremum",
                      {"declaration": "PermanssonResearch.Probability.firstMoment_couplingW1_eq_dual_supremum"},
                      {"format": evidence.LOOKUP, "entry": "first_moment_duality"}):
            with self.assertRaises(AppError):
                evidence.lookup(value)

    def test_literal_source_paths_and_source_contexts_are_recorded(self):
        data, _ = evidence.catalog()
        root = Path(os.environ.get("PERMANSSON_SOURCE_ROOT", Path(__file__).resolve().parents[4])).resolve()
        for row in data["entries"]:
            raw = (root / row["source"]["path"]).read_bytes()
            self.assertEqual(sha256(raw).hexdigest(), row["source"]["sha256"])
            self.assertIn(row["source_signature"].encode(), raw)
            self.assertIsNone(row["kernel_type"])
            self.assertFalse(row["compiled_export_observed"])
        attainment = evidence.lookup(query("first_moment_dual_attainment"))["entry"]
        self.assertEqual(attainment["source"]["path"],
                         "PermanssonResearch/Probability/FirstMomentDualAttainment.lean")
        self.assertFalse(any(row["source"]["path"].endswith("/FirstMomentAttainment.lean") for row in data["entries"]))

    def test_two_existing_real_Dirac_sources_remain_generated_not_executed(self):
        for entry in ("first_moment_duality", "first_moment_dual_attainment"):
            request = dirac_query(entry)
            generated = evidence.prepare_dirac(request)
            self.assertFalse(generated["compiled_proof"])
            self.assertIsNone(generated["elaborated_type"])
            self.assertIn("integrable_dirac", generated["source"])
            self.assertEqual(generated["descriptor"]["request"], request["model"])
        with self.assertRaises(AppError):
            evidence.prepare_dirac(dirac_query("optimal_coupling"))

    def test_I18_D02_missing_moment_or_regular_premise_stays_unproved(self):
        _, _, expected = fixture()
        value = contract(expected)
        result = premises.match_premises(value, {})
        self.assertEqual(result["status"], "CONDITIONAL_PREMISES_UNPROVED")
        self.assertIn("left_first_moment", result["remaining_premises"])
        self.assertIn("borel_space", result["remaining_premises"])
        self.assertFalse(result["compiled_proof"])
        for omitted in ("left_first_moment", "borel_space"):
            changed = deepcopy(value)
            changed["premises"] = [row for row in changed["premises"] if row["id"] != omitted]
            with self.assertRaises(AppError):
                premises.match_premises(changed, {})
        with self.assertRaises(AppError):
            premises.match_premises(value, {value["premises"][0]["id"]: {"origin_authenticated": True}})

    def _signed(self, parent):
        selected, artifacts, expected = fixture()
        root = parent / "bundle"
        root.mkdir()
        for name, raw in artifacts.items():
            (root / name).write_bytes(raw)
        receiver = Receiver(parent, PURPOSE, expected["source"])
        receiver.scope.update(capability=selected.profile, subject_sha256=selected.subject_sha256)
        receiver.policy["keys"]["key1"]["capability"] = selected.profile
        receiver.write("policy", receiver.policy)
        receiver.write("request", receiver.request)
        receiver.write("proof_subject.v2", DESCRIPTOR)
        receiver.write("proof_expectation.v2", expected)
        manifest = create_detached_manifest(root, scope=selected.profile,
                                            source_commit=expected["source"]["source_commit"],
                                            source_tree=expected["source"]["source_tree"])
        with patch("permansson_app.proof.receiving_execution_v2.run_local", side_effect=AssertionError("source execution")):
            observed = evidence.authenticated_dirac(dirac_query(), receiver.receiver, root,
                                                   manifest, receiver.envelope(manifest))
        return observed, expected

    def test_I18_D03_wrong_actual_measure_or_model_proof_is_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            observed, expected = self._signed(Path(work))
            value = contract(expected)
            key = value["premises"][0]["id"]
            checked = premises.match_premises(value, {key: observed})
            self.assertEqual(len(checked["matched"]), 1)
            self.assertFalse(checked["all_premises_locally_observed"])
            self.assertFalse(checked["target_theorem_application_executed"])
            altered = deepcopy(value)
            altered["model"]["left_dirac_atom"] = 17
            for row in altered["premises"]:
                row["model_sha256"] = sha256(canonical_bytes(altered["model"])).hexdigest()
            with self.assertRaises(AppError):
                premises.match_premises(altered, {key: observed})
            with self.assertRaises(AppError):
                premises.PremiseEvidence(None, observed.record())

    def test_I18_D04_forged_full_type_source_universe_or_attempt(self):
        with tempfile.TemporaryDirectory() as work:
            observed, expected = self._signed(Path(work))
            value = contract(expected)
            key = value["premises"][0]["id"]
            for field, replacement in (("elaborated_type", "Other proposition with equal numeric value"),
                                       ("universes", ["u"]), ("declaration", "Other.theorem")):
                altered = deepcopy(value)
                altered["premises"][0][field] = replacement
                with self.assertRaises(AppError):
                    premises.match_premises(altered, {key: observed})
            altered = deepcopy(value)
            altered["premises"][0]["source"]["compiler_executable_sha256"] = "0" * 64
            with self.assertRaises(AppError):
                premises.match_premises(altered, {key: observed})
            altered = deepcopy(value)
            altered["theorem_source"]["sha256"] = "0" * 64
            with self.assertRaises(AppError):
                premises.match_premises(altered, {})

    def test_I18_D05_unbounded_models_and_proposition_inputs_are_rejected(self):
        for value in (1000001, True, 1.5, "1"):
            request = dirac_query()
            request["model"]["left_dirac_atom"] = value
            with self.assertRaises(AppError):
                evidence.prepare_dirac(request)
        _, _, expected = fixture()
        value = contract(expected)
        value["expected_theorem_type"] = "X" * (256 * 1024 + 1)
        with self.assertRaises(AppError):
            premises.match_premises(value, {})

    def test_I18_D06_catalogue_and_signed_origin_are_not_compiled_proofs(self):
        for row in evidence.catalog_index()["entries"]:
            result = evidence.lookup(query(row["id"]))
            self.assertEqual(result["status"], "SOURCE_LOOKUP_ONLY")
            self.assertFalse(result["compiled_proof"])
            self.assertFalse(result["receiving_execution_observed"])
        with self.assertRaises(AppError):
            evidence.lookup({**query(), "compiled_proof": True})
        with tempfile.TemporaryDirectory() as work:
            observed, _ = self._signed(Path(work))
            self.assertTrue(observed.record()["signed_origin_authenticated"])
            self.assertFalse(observed.record()["local_execution_observed"])
            self.assertFalse(observed.record()["target_theorem_application_executed"])


if __name__ == "__main__":
    unittest.main()
