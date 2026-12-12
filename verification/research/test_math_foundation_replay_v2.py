"""Nonpromotion controls using synthetic transcripts, never proof observations.

These tests exercise the local replay classifier's acceptance boundary. No Lean
process runs here; actual positive and negation-witness compilation is a separate
required operation performed by math_foundation_replay_v2 or its local scheduler.
"""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from verification.research import math_foundation_replay_v2 as replay


ROOT = Path(__file__).resolve().parents[2]


class MathematicalNegativeBoundaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {case: (positive.encode(), mutant.encode())
                     for case, _, _, positive, mutant in replay.fixture_sources(ROOT)}

    def axioms(self, source):
        return "\n".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                         for name in replay._expected_axiom_declarations(source.decode())).encode()

    def transcript(self, case="identified_exact", message=None, *, obligation=None, filename=None):
        positive, mutant = self.cases[case]
        selected = replay.freeze_case_sources(case, positive, mutant)
        target = obligation or selected["primary_obligation"]
        line = selected["planned_error_spans"][target][0]
        body = message or ("Tactic `decide` failed for proposition\n  the selected closed obligation\n"
                           "because its `Decidable` instance did not reduce to `isTrue` or `isFalse`.\n")
        return f"/recorded/{filename or case + '_negative.lean'}:{line}:7: error: {body}\n".encode()

    def observation(self, case="identified_exact"):
        positive, mutant = self.cases[case]
        selection = replay.freeze_case_sources(case, positive, mutant)
        witness = selection["witness_source"]
        return dict(positive_source=positive, positive_output=self.axioms(positive), positive_code=0,
                    mutant_source=mutant, mutant_output=self.transcript(case), mutant_code=1,
                    witness_source=witness, witness_output=self.axioms(witness), witness_code=0,
                    frozen_source_hashes=deepcopy(selection["source_sha256"]),
                    observed_source_hashes=deepcopy(selection["source_sha256"]))

    def reject(self, case="identified_exact", **changes):
        values = {**self.observation(case), **changes}
        result = replay.classify_semantic_rejection(case, **values)
        self.assertFalse(result["accepted"], result)
        self.assertFalse(result["installed_qualification"])
        self.assertFalse(result["release_authorized"])
        return result

    def test_exact_negation_and_paired_positive_are_required_before_decidable_failure_can_count(self):
        for case in replay.REQUIRED_CASES:
            with self.subTest(case=case):
                result = replay.classify_semantic_rejection(case, **self.observation(case))
                self.assertEqual(result["status"], "SEMANTIC_REJECTION_OBSERVED")
                self.assertTrue(result["accepted"])
                self.assertFalse(result["installed_qualification"])
                self.reject(case, witness_code=None, witness_output=b"")
                self.reject(case, witness_code=1, witness_output=self.transcript(case))
                self.reject(case, positive_code=1)
                self.reject(case, mutant_code=0)

    def test_old_typeclass_failure_is_not_semantic_even_with_a_successful_negation(self):
        for message in (
            "failed to synthesize\n  Decidable (dualFeasible matrix coefficients upperDual)",
            "unknown identifier 'selected_models'",
            "unknown constant 'Some.transitiveDependency'",
            "unexpected token ':='; expected term",
            "typeclass resolution failed for selected obligation",
        ):
            with self.subTest(message=message):
                result = self.reject("outer_interval", mutant_output=self.transcript("outer_interval", message))
                self.assertEqual(result["status"], "ELABORATION_FAILURE")

    def test_resource_and_loader_failures_never_promote_the_exact_mutant(self):
        for message in (
            "maximum recursion depth has been reached; use set_option maxRecDepth",
            "maximum number of heartbeats has been reached", "memory_exception",
            "object file dependency.olean does not exist", "unknown module prefix 'Missing'",
            "stack overflow", "(deterministic) timeout", "failed to read file 'Dependency.olean.private'",
        ):
            with self.subTest(message=message):
                result = self.reject(mutant_output=self.transcript(message=message))
                self.assertEqual(result["status"], "INFRASTRUCTURE_FAILURE")
        for code in (-9, None, True):
            with self.subTest(code=code):
                self.reject(mutant_code=code)

    def test_wrong_negated_claim_cannot_replace_the_witness_even_when_all_supplied_hashes_match(self):
        observed = self.observation()
        witness = observed["witness_source"]
        prefix = witness.split(b"theorem semantic_counterexample : ", 1)[0]
        ending = witness.split(b"#print axioms semantic_counterexample", 1)[1]
        # This replacement proves a true, unrelated closed negation while
        # retaining the literal model prefix and expected declaration name.
        altered = (prefix + b"theorem semantic_counterexample : " + "¬ False".encode() +
                   b" := by decide\n#print axioms semantic_counterexample" + ending)
        observed["witness_source"] = altered
        observed["witness_output"] = self.axioms(self.observation()["witness_source"])
        for key in ("frozen_source_hashes", "observed_source_hashes"):
            observed[key]["witness"] = replay._digest(altered)
        result = replay.classify_semantic_rejection("identified_exact", **observed)
        self.assertFalse(result["accepted"])
        self.assertEqual(result["status"], "SOURCE_BINDING_FAILURE")

    def test_missing_extra_or_unsafe_axiom_records_fail_both_required_successful_proofs(self):
        for role in ("positive", "witness"):
            values = self.observation()
            valid = values[role + "_output"]
            for output in (b"", valid + b"\n'Unrelated.fact' does not depend on any axioms",
                           valid.replace(b"propext", b"sorryAx", 1),
                           valid.replace(b"propext", b"propext, propext", 1), valid + b"\n" + valid):
                with self.subTest(role=role, output=output[:70]):
                    self.reject(**{role + "_output": output})
            self.reject(**{role + "_output": valid + b"\n'Hidden.fact' depends on axioms: [sorryAx"})

    def test_unrelated_or_unlocated_errors_cannot_piggyback_on_the_primary_failure(self):
        selected = replay.freeze_case_sources("identified_exact", *self.cases["identified_exact"])
        last_line = len(self.cases["identified_exact"][1].splitlines())
        primary = self.transcript()
        for extra in (
            f"/recorded/identified_exact_negative.lean:{last_line}:1: error: Tactic `decide` failed\n".encode(),
            self.transcript(filename="Other.lean"), b"error: Tactic `decide` failed\n",
        ):
            with self.subTest(extra=extra[:90]):
                self.reject(mutant_output=primary + extra)
        self.assertGreater(last_line, selected["planned_error_spans"]["selected_models"][1])

    def test_downstream_planned_consequence_does_not_replace_primary_obligation(self):
        only_secondary = self.transcript("history_rational", obligation="support_positive")
        self.reject("history_rational", mutant_output=only_secondary)
        combined = self.transcript("history_rational") + only_secondary
        result = replay.classify_semantic_rejection("history_rational",
            **{**self.observation("history_rational"), "mutant_output": combined})
        self.assertTrue(result["accepted"])
        self.assertEqual({e["obligation"] for e in result["scoped_errors"]},
                         {"support_checked", "support_positive"})

    def test_changed_literal_or_unplanned_edit_cannot_reuse_successful_positive(self):
        positive, mutant = self.cases["identified_exact"]
        for source in (positive, mutant + b"\n#check Wrong.identifier\n"):
            with self.subTest(source=source[-60:]), self.assertRaises(ValueError):
                replay.freeze_case_sources("identified_exact", positive, source)
        for key in ("frozen_source_hashes", "observed_source_hashes"):
            values = self.observation(); values[key]["negative"] = "0" * 64
            result = replay.classify_semantic_rejection("identified_exact", **values)
            self.assertEqual(result["status"], "SOURCE_BINDING_FAILURE")
            self.assertFalse(result["accepted"])

    def test_every_case_and_all_twenty_four_exact_sources_freeze_before_execution(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "observation"
            scope, sources = replay.freeze_replay_sources(ROOT, output)
            self.assertEqual(tuple(row["id"] for row in scope["cases"]), replay.REQUIRED_CASES)
            self.assertEqual(len(list(output.glob("*.lean"))), 24)
            self.assertEqual(scope["status"], "FROZEN_BEFORE_EXECUTION")
            self.assertIsNone(scope["compiler"])
            self.assertFalse(scope["release_authorized"])
            for selected in scope["cases"]:
                for role, relative in selected["paths"].items():
                    literal = (output / relative).read_bytes()
                    self.assertEqual(literal, sources[selected["id"]][role])
                    self.assertEqual(replay._digest(literal), selected["source_sha256"][role])
            # An earlier observation must not be silently overwritten.
            with self.assertRaises(FileExistsError):
                replay.freeze_replay_sources(ROOT, output)


if __name__ == "__main__":
    unittest.main()
