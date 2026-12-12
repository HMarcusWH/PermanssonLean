"""Complete typed graph subjects, actual-law edge checks and literal proof binding."""
from copy import deepcopy
from hashlib import sha256
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from permansson_app.composition_v2.graph import compute_graph, emit_graph_source
from permansson_app.identity import canonical_bytes
from permansson_app.errors import AppError
from permansson_app.proof.subject_binding_v2 import subject
from permansson_app.successor_candidate_v2 import compute


def request():
    return json.loads(files("permansson_app").joinpath(
        "data/successor_candidate_examples.v2.json").read_bytes())["cases"]["composed_receiving_source"]


class RegisteredGraphV2Tests(unittest.TestCase):
    def test_both_actual_law_edges_share_the_complete_original_model(self):
        raw = request()["subject"]
        result = compute_graph(raw)
        self.assertEqual(compute_graph(raw, result), result)
        self.assertEqual([x["id"] for x in result["nodes"]], ["discrete", "clock"])
        self.assertTrue(all(x["parents"] == {"models": result["models_sha256"]} for x in result["nodes"]))
        self.assertEqual(result["cross_property_transport"], "NOT_ASSERTED")
        self.assertTrue(all(x["lean_execution"] == "NOT_EXECUTED" for x in result["nodes"]))
        self.assertFalse(result["release_authorized"])

    def test_cycles_foreign_parents_and_unregistered_rules_fail(self):
        for field, value in (("parents", {"discrete": "0" * 64}), ("parents", {"models": "0" * 64}),
                             ("rule", "R6.*"), ("rule", "/tmp/provider.py")):
            raw = request()["subject"]
            raw["nodes"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                compute_graph(raw)

    def test_role_domain_and_property_substitution_cannot_replay(self):
        raw = request()["subject"]
        evidence = compute_graph(raw)
        for key in ("reference", "approximate"):
            changed = deepcopy(raw)
            changed["nodes"][0]["subject"][key] = deepcopy(changed["models"]["intervention"])
            with self.assertRaises(ValueError):
                compute_graph(changed, evidence)
        changed = deepcopy(raw)
        changed["nodes"][1]["subject"]["comparison"].pop()
        with self.assertRaises(ValueError):
            compute_graph(changed)
        changed = deepcopy(raw)
        changed["nodes"][1]["subject"]["property"]["score"] = ["0", "0", "0"]
        with self.assertRaises(ValueError):
            compute_graph(changed, evidence)

    def test_omitted_duplicate_or_promoted_outputs_are_rejected(self):
        raw = request()["subject"]
        evidence = compute_graph(raw)
        for changed in (dict(raw, outputs=["clock"]), dict(raw, nodes=[raw["nodes"][0]] * 2)):
            with self.assertRaises(ValueError):
                compute_graph(changed)
        forged = deepcopy(evidence)
        forged["nodes"][0]["receipt"]["lower"] = "10"
        forged["nodes"][0]["receipt_sha256"] = sha256(canonical_bytes(forged["nodes"][0]["receipt"])).hexdigest()
        with self.assertRaises(ValueError):
            compute_graph(raw, forged)
        forged = deepcopy(evidence)
        forged["release_authorized"] = True
        with self.assertRaises(ValueError):
            compute_graph(raw, forged)

    def test_conjunction_source_binds_each_actual_guarantee_and_literal_bytes(self):
        req = request(); raw = canonical_bytes(req) + b"\n"
        receipt = compute(raw)
        selected = subject({"format": "Permansson.App.ReceivingSubject.v2", "profile": "unified.receiving.v2",
                            "request": {"raw_utf8": raw.decode()}, "receipt": receipt})
        self.assertEqual(selected.source, emit_graph_source(req["subject"], receipt["result"]).encode())
        self.assertEqual(selected.declarations[-1], "PermanssonResearch.ApplicationBridge.ReifiedCompositionV2.checked_graph")
        self.assertIn(b"actual_marked_margin_transport", selected.source)
        self.assertIn(b"actual_complete_domain_margin", selected.source)
        self.assertEqual(selected.source.count(b"  rw [pow_zero]; exact Matrix.one_mulVec g\n"), 4)
        self.assertIn(selected.source, selected.audit)
        self.assertTrue(selected.mutation.startswith(selected.source))
        self.assertEqual(selected.mutation.splitlines()[selected.mutation_line - 1],
                         b"  exact " + selected.declarations[0].encode())
        self.assertEqual(receipt["status"]["lean_execution"], "NOT_EXECUTED")

    def test_graph_retains_interval_status_of_its_common_clock_child(self):
        req = request(); req["mode"] = "interval_numeric"
        receipt = compute(canonical_bytes(req))
        self.assertEqual(receipt["status"]["interval"], "ENCLOSURE_ONLY")
        req["mode"] = "exact_numeric"
        with self.assertRaises(AppError):
            compute(canonical_bytes(req))


if __name__ == "__main__":
    unittest.main()
