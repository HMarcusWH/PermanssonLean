"""Adversarial documentary and real-signature tests; no fabricated case review.

Temporary Ed25519 keys and all signed review identities are synthetic fixtures.
No test writes an approval to a historical ledger or calls a network service.
Type-parser fixtures are explicitly synthetic and assert no execution authority.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from verification.research import historical_case_dossier_v2 as h

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.identity import canonical_bytes


def encoded(value):
    return json.dumps(value, separators=(",", ":")).encode("utf-8")


class HistoricalDossier(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dossier = h.build_dossier()

    def test_exact56_preserves_full259_not_only_selected136(self):
        recorded = h.read_json((ROOT / h.CROSSWALK).read_bytes())
        self.assertEqual(recorded, self.dossier)
        self.assertEqual((recorded["case_count"], recorded["required_declaration_occurrences"],
                          recorded["distinct_required_declarations"], recorded["required_source_modules"]),
                         (56, 325, 259, 137))
        self.assertEqual(recorded["selected_tranche10_distinct_declarations"], 136)
        self.assertEqual(recorded["accepted_case_count"], 0)
        self.assertEqual(recorded["frozen_status_counts"], h.COUNTS)
        self.assertTrue(all(c["missing_obligations"] and not c["execution_evidence"] and
                            not c["detached_reviews"] for c in recorded["cases"]))
        self.assertEqual({c["case_key"] for c in recorded["cases"]}, h.CASE_KEYS)
        # Compare all 154 original routes and their original roles, not
        # merely the new, larger total after adding direct controls.
        original = h.read_json((ROOT / h.SOURCE_MAP).read_bytes())["cases"]
        self.assertEqual(sum(len(c["test_method_candidates"]) for c in original), 154)
        by_key = {case["case_key"]: case for case in recorded["cases"]}
        for case in original:
            row = by_key["original_45/" + case["case_id"]]
            historical = case["test_method_candidates"]
            self.assertEqual([(c["path"], c["method"], c.get("historical_role", c["role"]))
                              for c in row["control_candidates"][:len(historical)]],
                             [(c["path"], c["method"], c["role"]) for c in historical])
        limited = {(key, c["method"]) for key, row in by_key.items() for c in row["control_candidates"]
                   if "scope_note" in c}
        self.assertEqual(limited, set(h.LIMITED_CONTROLS))
        self.assertEqual(len(limited), 16)
        self.assertEqual(set(h.DIRECT_CONTROLS), {"original_45/" + x for x in
                         "X-01 X-05 Q-03 Q-04 Q-05 D-07 D-08 D-09 E-04".split()} | {"later_11/N3"})
        for key, (good, bad) in h.DIRECT_CONTROLS.items():
            row = by_key[key]
            prefix = "test_" + row["case_id"].replace("-", "").lower() + "_"
            self.assertTrue(bad.startswith(prefix))
            self.assertTrue(good.startswith(prefix) or
                            (key == "original_45/Q-03" and good == "test_realized_good_history_and_retained_product"))
            for name, kind in [(good, "positive"), (bad, "negative")]:
                self.assertEqual(sum(t.endswith("." + name) for t in row[kind + "_control_candidates"]), 1)
            for c in row["control_candidates"]:
                if "scope_note" in c:
                    self.assertEqual(c["role"], "SCOPE_BOUNDARY")
                    self.assertNotIn(c["test_id"], row["positive_control_candidates"] +
                                     row["negative_control_candidates"])
        # Pin the case-specific compiler routes independently of the builder.
        for case, method in {
            "X-01": "test_complete_stochastic_mutation_live_lean",
            "Q-03": "test_q03_dependent_actual_measure_event_tv",
            "Q-04": "test_q04_intervention_reaches_bad_row",
            "D-08": "test_d08_certified_overlap_and_restricted_admission",
            "D-09": "test_d09_physical_classes_and_distinct_phaseblind_model",
        }.items():
            row = by_key["original_45/" + case]
            role = "SEMANTIC_NEGATIVE" if case == "X-01" else "COMPILER_SOURCE"
            self.assertIn((method, role), [(c["method"], c["role"]) for c in row["control_candidates"]])
        self.assertTrue(any(t.endswith(".test_all_256_events_and_half_l1_equal_exact_tv")
                            for t in by_key["original_45/Q-03"]["positive_control_candidates"]))
        # Pin the six added negatives to their own case and to the actual
        # research test selection. A neighboring positive cannot stand in.
        expected = {
            "Q1": "CanonicalDiscount.test_q1_missing_initial_or_row_domination",
            "Q2": "CanonicalDiscount.test_q2_incomplete_image_or_one_arm_budget",
            "Q3": "CanonicalDiscount.test_q3_wrong_literal_or_nonintertwining_source",
            "M1": "MatchedTransport.test_m1_wrong_opponent_or_correlated_actions",
            "M2": "MatchedTransport.test_m2_dirac_substitution_or_missing_minimizer",
            "M3": "MatchedTransport.test_m3_changed_world_or_missing_swap_pullback",
        }
        for case, method in expected.items():
            row = by_key["later_11/" + case]
            self.assertEqual(row["negative_control_candidates"],
                             ["verification.research.test_historical_qm_controls_v2." + method])
        selected = h.read_json((ROOT / h.AREA / "qualification_scope.v2.json").read_bytes())
        methods = {"verification.research." + name for name in selected["test_methods"]["research"]}
        for case in recorded["cases"]:
            positive = set(case["positive_control_candidates"])
            negative = set(case["negative_control_candidates"])
            self.assertTrue(positive and negative and positive.isdisjoint(negative), case["case_key"])
            self.assertLessEqual(positive | negative, methods)
            self.assertLessEqual({c["test_id"] for c in case["control_candidates"]}, methods)

    def test_supplemental_controls_preserve_exact_case_method_and_role(self):
        rows = {c["case_key"]: c for c in self.dossier["cases"]}
        links = sorted((key, ref["test_id"], ref["role"])
                       for key, row in rows.items() for ref in row["control_candidates"])
        # Freeze all associations, including the 11 later cases, independently
        # of the builder. Line numbers and source digests may change.
        self.assertEqual(h.object_digest(links),
                         "b729de892edef8669f3093b3399a91b8594aa561bf83c6114791281cb21f1d6e")
        self.assertEqual((len(links), len({name for _, name, _ in links})), (235, 220))
        exact, compiler, negative = "EXACT_CHECK", "COMPILER_SOURCE", "SEMANTIC_NEGATIVE"
        required = {
            "X-02": {exact: ["test_full_x1_tables_and_occupation_targets",
                             "test_x02_literal_initial_and_successor_equations"],
                     negative: ["test_x02_unchanged_inputs_reject_bad_initial_and_successor_cells"]},
            "X-05": {negative: ["test_x05_fixed_learner_false_world_timing_live_lean"],
                     "SCOPE_BOUNDARY": ["test_new_world_learning"]},
            "Q-02": {exact: ["test_horizon_zero", "test_zero_defect", "test_exact_prefix_tv_and_bounds",
                             "test_time_varying_initial_and_row_budget"],
                     negative: ["test_initial_law_lift_is_needed"]},
            "F-01": {compiler: ["test_f01_original_swap_private_updates_and_fin3"]},
            "C11-01": {exact: ["test_01_one_state", "test_02_periodic_alternation",
                               "test_04_two_absorbers_and_transient_split"],
                       negative: ["test_C11_01_zero_dimensional_family_is_rejected"]},
            "Q-05": {compiler: ["test_actual_infinite_safety_audit"]},
            "D-07": {compiler: ["test_actual_infinite_safety_audit"]},
        }
        for cid, roles in required.items():
            row = rows["original_45/" + cid]
            for role, methods in roles.items():
                for method in methods:
                    with self.subTest(case=cid, method=method):
                        self.assertEqual([c["role"] for c in row["control_candidates"]
                                          if c["method"] == method], [role])
        declarations = rows["original_45/X-02"]["historical_required_declarations"]
        self.assertLessEqual({"table_zero", "table_step", "original_property_eq_table"},
                             {r["declaration"].split(".")[-1] for r in declarations})

    def test_supplemental_controls_reject_corrupt_associations(self):
        for action in ("omit", "duplicate", "substitute", "cross_family", "misclassify"):
            changed = copy.deepcopy(self.dossier)
            rows = {c["case_key"]: c for c in changed["cases"]}
            source = rows["original_45/X-02"]["control_candidates"]
            ref = next(c for c in source if c["method"] == "test_x02_literal_initial_and_successor_equations")
            if action == "omit":
                source.remove(ref)
            elif action == "duplicate":
                source.append(dict(ref))
            elif action == "substitute":
                ref.update(rows["original_45/X-03"]["control_candidates"][-1])
            elif action == "cross_family":
                source.remove(ref)
                rows["later_11/Q2"]["control_candidates"].append(ref)
            else:
                ref["role"] = "SEMANTIC_NEGATIVE"
            # Repair the derived lists too. A self-consistent wrong link still fails.
            for row in rows.values():
                row["positive_control_candidates"] = [
                    r["test_id"] for r in row["control_candidates"] if r["role"] in ("COMPILER_SOURCE", "EXACT_CHECK")]
                row["negative_control_candidates"] = [
                    r["test_id"] for r in row["control_candidates"] if r["role"] == "SEMANTIC_NEGATIVE"]
            with self.subTest(action=action), self.assertRaises(h.DossierError):
                h.validate_dossier(changed)

    def test_omitted_case_is_not_complete(self):  # I24.D01
        changed = copy.deepcopy(self.dossier)
        changed["cases"].pop()
        with self.assertRaises(h.DossierError):
            h.validate_dossier(changed)

    def test_dashed_original_and_later_ids_cannot_be_conflated(self):  # I24.D02
        keyed = {c["case_key"]: c for c in self.dossier["cases"]}
        self.assertNotEqual(keyed["original_45/D-08"]["criterion_sha256"],
                            keyed["later_11/D8"]["criterion_sha256"])
        changed = copy.deepcopy(self.dossier)
        later = next(c for c in changed["cases"] if c["case_key"] == "later_11/D8")
        later["case_key"] = "original_45/D-08"
        with self.assertRaises(h.DossierError):
            h.validate_dossier(changed)

    def test_source_present_cannot_be_marked_reviewed(self):  # I24.D03
        for field, value in (("independent_case_accepted", True),
                             ("effective_status", "ACCEPTED"),
                             ("detached_reviews", [{"status": "APPROVED"}])):
            changed = copy.deepcopy(self.dossier)
            changed["cases"][-1][field] = value
            with self.subTest(field=field), self.assertRaises(h.DossierError):
                h.validate_dossier(changed)
        self.assertTrue(all(r["type_and_premises"]["elaborated_type"] is None
                            for c in self.dossier["cases"] for r in c["historical_required_declarations"]))

    def test_full_kernel_probe_and_transcript_remain_unauthenticated(self):
        probe = h.make_type_probe(self.dossier)
        self.assertEqual(probe.count("#check @"), 259)
        self.assertEqual(probe.count("\n#print axioms "), 259)
        self.assertEqual(sum(line.startswith("import ") for line in probe.splitlines()), 137)
        self.assertIn("set_option pp.all true", probe)
        self.assertIn("set_option format.width 120", probe)
        self.assertNotIn("pp.maxDepth", probe)
        self.assertNotIn("pp.width", probe)
        self.assertEqual(probe.count("set_option pp.universes false in\n#print axioms "), 259)
        owners = {(r["source"], r["declaration"]) for c in self.dossier["cases"]
                  for r in c["historical_required_declarations"]}
        transcript = "".join("PERMANSSON_TYPE_BEGIN " + name + "\n" +
                             name + " : True\n'" + name + "' does not depend on any axioms\n" +
                             "PERMANSSON_TYPE_END " + name + "\n" for _, name in sorted(owners))
        parsed = h.parse_type_transcript(transcript.encode(), self.dossier)
        self.assertEqual(len(parsed["declarations"]), 259)
        self.assertFalse(parsed["kernel_execution_authenticated"])
        self.assertFalse(parsed["independent_case_accepted"])
        name = sorted(owners)[0][1]
        display = "@" + name + ".{u_1,\n    u_2} : True"
        explicit = transcript.replace(name + " : True", display, 1)
        record = h.parse_type_transcript(explicit.encode(), self.dossier)["declarations"][0]
        self.assertEqual(record["elaborated_type_display"], display)
        for mutant in (transcript.replace(" : True", " : ⋯", 1),
                       transcript.replace(name + " : True", name + "Other : True", 1),
                       explicit.replace(".{u_1,", ".{", 1).replace("u_2}", "u_2", 1),
                       transcript.replace("does not depend on any axioms", "depends on axioms: [sorryAx]", 1),
                       "error: missing module\n" + transcript,
                       transcript[:-50]):
            with self.subTest(mutant=mutant[:80]), self.assertRaises(h.DossierError):
                h.parse_type_transcript(mutant.encode(), self.dossier)


class DetachedReviewIdentity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.directory = Path(cls.temp.name)
        cls.private = cls.directory / "synthetic-private.pem"
        subprocess.run(["/usr/bin/openssl", "genpkey", "-algorithm", "ED25519", "-out", str(cls.private)],
                       env={"OPENSSL_CONF": "/dev/null"}, check=True, capture_output=True, timeout=5)
        result = subprocess.run(["/usr/bin/openssl", "pkey", "-in", str(cls.private), "-pubout", "-outform", "DER"],
                                env={"OPENSSL_CONF": "/dev/null"}, check=True, capture_output=True, timeout=5)
        if result.stdout[:12] != bytes.fromhex("302a300506032b6570032100") or len(result.stdout) != 44:
            raise AssertionError("unexpected Ed25519 public key encoding")
        cls.public = result.stdout[12:].hex()

    def fixture(self):
        scope = {"repository": "fixture/neutral-service", "pull_request": 17,
                 "run_id": 220, "run_attempt": 2, "check_run_id": 330,
                 "source_commit": "a" * 40, "source_tree": "b" * 40,
                 "case_key": "original_45/D-08", "criterion_sha256": "c" * 64,
                 "evidence_subject_sha256": "d" * 64}
        policy = {"format": "Permansson.HistoricalReviewPolicy.v2", "status": "OWNER_CONFIGURED",
                  "audience": "synthetic-receiver", "issued_at": 900, "expires_at": 1100,
                  "max_review_age_seconds": 3600,
                  "keys": {"synthetic-key": {"reviewer_id": "synthetic-reviewer", "public_key": self.public,
                           "repository": scope["repository"], "roles": ["engineering"],
                           "case_keys": [scope["case_key"]], "valid_from": 800, "valid_until": 2000,
                           "revoked": False, "independence_reviewed": True}},
                  "revoked_review_ids": [],
                  "latest_review_ids": {"synthetic-reviewer|original_45/D-08|engineering": "review-1"}}
        statement = {"format": "Permansson.HistoricalReviewDecision.v2", "algorithm": "Ed25519",
                     "purpose": "historical_case_review", "audience": "synthetic-receiver",
                     "key_id": "synthetic-key", "reviewer_id": "synthetic-reviewer", "review_id": "review-1",
                     "role": "engineering", "decision": "APPROVED", "issued_at": 950, "expires_at": 1050,
                     "scope": copy.deepcopy(scope)}
        return scope, policy, statement

    def sign(self, statement):
        message = self.directory / "synthetic-message"
        message.write_bytes(canonical_bytes(statement))
        signature = subprocess.run(["/usr/bin/openssl", "pkeyutl", "-sign", "-inkey", str(self.private),
                                    "-rawin", "-in", str(message)], env={"OPENSSL_CONF": "/dev/null"},
                                   check=True, capture_output=True, timeout=5).stdout.hex()
        return {"statement": statement, "signature": signature}

    def verify(self, scope, policy, statement, *, authors=("synthetic-author",), envelope=None, now=1000):
        raw = encoded(policy)
        return h.verify_detached_review(encoded(envelope or self.sign(statement)), policy_bytes=raw,
                                        expected_policy_sha256=h.digest(raw), expected_scope=scope,
                                        source_author_ids=authors, now=now)

    def test_real_signatures_are_role_scoped_without_promoting_acceptance(self):
        for role in sorted(h.ROLES):
            scope, policy, statement = self.fixture()
            statement["role"] = role
            policy["keys"]["synthetic-key"]["roles"] = [role]
            policy["latest_review_ids"] = {"synthetic-reviewer|original_45/D-08|" + role: "review-1"}
            result = self.verify(scope, policy, statement)
            self.assertTrue(result["current_role_approval"])
            self.assertEqual(result["role"], role)
            for name in ("independent_case_accepted", "mathematical_truth_established", "release_approved"):
                self.assertFalse(result[name])

    def test_wrong_pr_attempt_scope_or_reviewer_role_fails(self):  # I24.D04
        for field, value in (("pull_request", 18), ("run_id", 221), ("run_attempt", 3),
                             ("check_run_id", 331), ("source_commit", "e" * 40),
                             ("source_tree", "f" * 40), ("case_key", "later_11/D8"),
                             ("criterion_sha256", "e" * 64), ("evidence_subject_sha256", "f" * 64)):
            scope, policy, statement = self.fixture()
            statement["scope"][field] = value
            with self.subTest(field=field), self.assertRaises(h.DossierError):
                self.verify(scope, policy, statement)
        scope, policy, statement = self.fixture()
        statement["role"] = "mathematical"
        with self.assertRaises(h.DossierError):
            self.verify(scope, policy, statement)

    def test_self_review_and_unassessed_independence_fail(self):  # I24.D05
        scope, policy, statement = self.fixture()
        with self.assertRaises(h.DossierError):
            self.verify(scope, policy, statement, authors=("Synthetic-Reviewer",))
        policy["keys"]["synthetic-key"]["independence_reviewed"] = False
        with self.assertRaises(h.DossierError):
            self.verify(scope, policy, statement)
        with self.assertRaises(h.DossierError):
            self.verify(scope, policy, statement, authors=())

    def test_revocation_supersession_and_withdrawal_are_effective(self):  # I24.D06
        for how in ("revoked_key", "revoked_review", "newer_review"):
            scope, policy, statement = self.fixture()
            if how == "revoked_key":
                policy["keys"]["synthetic-key"]["revoked"] = True
            elif how == "revoked_review":
                policy["revoked_review_ids"] = ["review-1"]
            else:
                policy["latest_review_ids"]["synthetic-reviewer|original_45/D-08|engineering"] = "withdrawal-2"
            with self.subTest(how=how), self.assertRaises(h.DossierError):
                self.verify(scope, policy, statement)
        scope, policy, statement = self.fixture()
        statement["decision"] = "WITHDRAWN"
        result = self.verify(scope, policy, statement)
        self.assertFalse(result["current_role_approval"])
        self.assertFalse(result["independent_case_accepted"])

    def test_payload_and_receiver_policy_substitution_fail(self):
        scope, policy, statement = self.fixture()
        envelope = self.sign(statement)
        envelope["statement"]["decision"] = "CHANGES_REQUESTED"
        with self.assertRaises(h.DossierError):
            self.verify(scope, policy, statement, envelope=envelope)
        raw = encoded(policy)
        policy["keys"]["synthetic-key"]["roles"] = ["mathematical"]
        with self.assertRaises(h.DossierError):
            h.verify_detached_review(encoded(self.sign(statement)), policy_bytes=encoded(policy),
                                     expected_policy_sha256=h.digest(raw), expected_scope=scope,
                                     source_author_ids=["synthetic-author"], now=1000)

    def test_expired_policy_review_key_and_unconfigured_authority_fail(self):
        for how in ("policy", "review", "key", "unconfigured", "unknown_key", "unknown_case", "bad_role"):
            scope, policy, statement = self.fixture()
            if how == "policy": policy["expires_at"] = 999
            if how == "review": statement["expires_at"] = 999
            if how == "key": policy["keys"]["synthetic-key"]["valid_until"] = 999
            if how == "unconfigured": policy["status"] = "UNCONFIGURED"
            if how == "unknown_key": statement["key_id"] = "not-on-roster"
            if how == "unknown_case": statement["scope"]["case_key"] = "original_45/D08"
            if how == "bad_role": statement["role"] = {}
            with self.subTest(how=how), self.assertRaises(h.DossierError):
                self.verify(scope, policy, statement)

    def test_duplicate_keys_floats_boolean_ids_and_extra_fields_fail(self):
        for raw in (b'{"review":1,"review":2}', b'{"time":1.0}', b'{"time":NaN}'):
            with self.assertRaises(h.DossierError): h.read_json(raw)
        for how in ("boolean_attempt", "boolean_clock", "extra_field"):
            scope, policy, statement = self.fixture()
            if how == "boolean_attempt": statement["scope"]["run_attempt"] = True
            if how == "boolean_clock": statement["issued_at"] = True
            if how == "extra_field": statement["accepted"] = True
            with self.subTest(how=how), self.assertRaises(h.DossierError):
                self.verify(scope, policy, statement)


if __name__ == "__main__":
    unittest.main()
