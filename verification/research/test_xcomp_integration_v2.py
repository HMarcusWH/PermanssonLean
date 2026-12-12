"""I22 adversarial staging controls.

Synthetic observations below exercise binding and invalidation only. They are
never exported as native replay, kernel execution, independent review or release
evidence. The small wire-suite test separately runs actual Python methods.
"""
from copy import deepcopy
from dataclasses import replace
import io
import json
import unittest
from unittest.mock import patch

from verification.research.xcomp import qualify_v2 as q
from verification.research.locked_test_environment import run_in_locked_environment
from permansson_app.errors import AppError


def synthetic_policy(row, role_name, source, sources):
    role = row["evidence_roles"][role_name]
    pin = source if role["source_role"] == "RECEIVER" else sources[role["source_role"]]
    goal = b"synthetic receiver-owned exact goal"
    subject = b"synthetic semantic subject independent of native serialization"
    result = b'{"answer":"1/2"}'
    mode = role["mode"]
    used = {"synthetic.premise": b"actual premise fixture bytes"} if mode == "native_conditional" else {}
    policy = {"format": q.authority.POLICY, "mode": mode, "capability": "synthetic.xcomp.control.v2",
              "goal_sha256": q.digest(goal), "subject_sha256": q.digest(subject),
              "result_sha256": q.digest(result), "antecedents": {k: q.digest(v) for k, v in used.items()},
              "environment": {**{k: pin[k] for k in ("repository", "commit", "tree")},
                              "toolchain": "synthetic-control-not-execution",
                              **{k: q.digest(k.encode()) for k in ("closure_sha256", "executable_sha256",
                                                                 "verifier_sha256", "rule_registry_sha256",
                                                                 "resource_profile_sha256")}}}
    lean = None
    if mode in q.authority.LEAN_MODES:
        policy["expected_lean"] = {"declaration": "Synthetic.witness", "elaborated_type": "Nat.succ 0 = 1", "universes": []}
        policy["allowed_axioms"] = []
        lean = {**deepcopy(policy["expected_lean"]), "axioms": []}
    observation = q.authority.Observation(mode=mode, goal=goal, subject=subject, result=result,
                                         evidence=b"synthetic witness fixture", log=b"", succeeded=True,
                                         environment=deepcopy(policy["environment"]), used=used, lean=lean)
    receipt = q.authority.observed_receipt(policy, observation)
    return policy, observation, receipt


class XCompIntegrationV2Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = q.freeze(tuples=["wire-v2"])
        cls.catalog = q.load_catalog()

    def selection(self, identifiers):
        # A synthetic pre-run object, deliberately retained in controls-only
        # mode: even success here cannot qualify any candidate tuple.
        data = self.base.data()
        data["selected_tuples"] = q._closure(data["catalog"]["matrix"]["tuples"], identifiers)
        policies, events = {}, {}
        for row in data["catalog"]["matrix"]["tuples"]:
            if row["id"] in data["selected_tuples"]:
                for role in row["evidence_roles"]:
                    key = row["id"] + ":" + role
                    policy, observation, receipt = synthetic_policy(
                        row, role, data["source"], data["catalog"]["matrix"]["selected_sources"])
                    policies[key] = policy
                    events[key] = (observation, receipt)
        data["policies"] = policies
        frozen = q.FrozenSelection(q.encoded(data), q.ROOT)
        evidence = {key: q.BoundEvidence(frozen.identity, key, policies[key], observation, receipt)
                    for key, (observation, receipt) in events.items()}
        records = tuple({"test_id": name, "status": "PASS"} for name in q._required_tests(data))
        run = q.ControlRun(frozen.identity, records, b"synthetic stage-control fixture, not test execution", True)
        return frozen, run, evidence

    def report(self, frozen, controls, evidence=None):
        # Concurrent implementation writes must not turn a binding unit test
        # into a timing test. The actual runner has no such substitution.
        with patch.object(q, "source_snapshot", return_value=frozen.data()["source"]):
            return q.qualify(frozen, controls, evidence=evidence)

    def test_exact_ten_slices_thirteen_tuples_and_original_controls(self):
        self.assertEqual(len(self.catalog["matrix"]["tuples"]), 13)
        self.assertEqual({r["slice"] for r in self.catalog["matrix"]["tuples"]}, set(q.EXPECTED_SLICES))
        self.assertEqual(len(self.catalog["fixtures"]["controls"]), 73)
        portfolio = {"catalog": self.catalog, "selected_tuples": self.catalog["release"]["tuple_ids"]}
        self.assertEqual(len(q._required_tests(portfolio)), 74)
        self.assertEqual(q._closure(self.catalog["matrix"]["tuples"], ["ct-interval-v2"])[-1], "ct-interval-v2")
        self.assertIn("exp-v2", q._closure(self.catalog["matrix"]["tuples"], ["ct-interval-v2"]))

    def test_I22_D01_failed_tuple_or_previous_attempt_cannot_be_reused(self):
        frozen, run, _ = self.selection(["wire-v2"])
        records = deepcopy(list(run.records))
        records[0]["status"] = "FAIL"
        report = self.report(frozen, replace(run, records=tuple(records)))
        self.assertEqual(report["tuples"]["wire-v2"]["stages"]["S2"]["status"], "BLOCKED")
        self.assertFalse(report["portfolio_candidate_S3_qualified"])
        data = frozen.data(); data["attempt_id"] = "another-attempt"
        with self.assertRaisesRegex(ValueError, "stale control run"):
            self.report(q.FrozenSelection(q.encoded(data), q.ROOT), run)

        # Matching policy bytes do not make a prior event fresh or transferable.
        frozen, run, evidence = self.selection(["count-law-v2", "history-v2"])
        count = evidence["count-law-v2:receiving"]
        self.assertEqual(count.policy, evidence["history-v2:receiving"].policy)
        with self.assertRaisesRegex(ValueError, "another tuple role"):
            q.bind_evidence(frozen, "history-v2", "receiving", count)
        data = frozen.data()
        data["attempt_id"] = "next-attempt"
        later = q.FrozenSelection(q.encoded(data), q.ROOT)
        report = self.report(later, replace(run, selection_sha256=later.identity), evidence)
        rejected = report["tuples"]["count-law-v2"]["evidence_roles"]["receiving"]
        self.assertEqual(rejected["status"], "REJECTED")
        self.assertIn("stale evidence", rejected["reason"])

    def test_I22_D02_native_result_and_semantic_subject_have_separate_expected_hashes(self):
        frozen, _, evidence = self.selection(["arithmetic-i64"])
        key = "arithmetic-i64:native"; bound = evidence[key]
        self.assertEqual(q.bind_evidence(frozen, "arithmetic-i64", "native", bound), bound.receipt)
        for observation in (replace(bound.observation, result=b'{ "answer": "1/2" }'),
                            replace(bound.observation, subject=bound.observation.result),
                            replace(bound.observation, goal=b"different exact goal")):
            with self.subTest(observation=observation), self.assertRaises(AppError):
                q.bind_evidence(frozen, "arithmetic-i64", "native", replace(bound, observation=observation))
        policy = deepcopy(bound.policy); policy["subject_sha256"] = policy["result_sha256"]
        with self.assertRaisesRegex(ValueError, "changed after freeze"):
            q.bind_evidence(frozen, "arithmetic-i64", "native", replace(bound, policy=policy))

    def test_I22_D03_complete_actual_used_premises_and_success_are_required(self):
        frozen, _, evidence = self.selection(["conditional-v2"])
        bound = evidence["conditional-v2:native"]
        for observation in (replace(bound.observation, used={}),
                            replace(bound.observation, used={"synthetic.premise": b"another premise"}),
                            replace(bound.observation, succeeded=False)):
            with self.subTest(observation=observation), self.assertRaises(AppError):
                q.bind_evidence(frozen, "conditional-v2", "native", replace(bound, observation=observation))
        accepted = q.bind_evidence(frozen, "conditional-v2", "native", bound)
        self.assertEqual(accepted["mode"], "native_conditional")
        self.assertFalse(any(accepted["authority"].values()))

    def test_I22_D04_receiver_lock_mapping_and_transitive_consumers_invalidate(self):
        all_ids = self.catalog["release"]["tuple_ids"]
        for key in ("receiver:lock", "receiver:source", "receiver:package", "wire:permansson"):
            self.assertEqual(q.invalidate(self.catalog, [key])["invalidated_tuples"], all_ids)
        changed = q.invalidate(self.catalog, ["bridge:XC-T09"])
        self.assertIn("exp-v2", changed["invalidated_tuples"])
        self.assertIn("ct-interval-v2", changed["invalidated_tuples"])
        self.assertNotIn("wire-v2", changed["invalidated_tuples"])
        # i64 computes with E1 but replays the ZE signed-Gram consumer on E2.
        self.assertEqual(q.invalidate(self.catalog, ["source:E1"])["invalidated_tuples"], ["arithmetic-i64"])
        e2 = q.invalidate(self.catalog, ["source:E2"])
        self.assertIn("arithmetic-i64", e2["invalidated_tuples"])
        self.assertIn("zeta-signed-gram-legacy", e2["required_reverse_consumers"])
        self.assertNotIn("wire-v2", e2["invalidated_tuples"])
        unknown = q.invalidate(self.catalog, ["unregistered:closure"])
        self.assertEqual(unknown["invalidated_tuples"], all_ids)
        self.assertEqual(len(unknown["required_reverse_consumers"]), 2)
        frozen, _, evidence = self.selection(["count-law-v2"])
        bound = evidence["count-law-v2:receiving"]
        policy = deepcopy(bound.policy); policy["environment"]["tree"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "changed after freeze"):
            q.bind_evidence(frozen, "count-law-v2", "receiving", replace(bound, policy=policy))

    def test_I22_D05_reverse_native_consumer_cannot_be_replaced_by_control_success(self):
        frozen, controls, evidence = self.selection(["arithmetic-i128"])
        del evidence["arithmetic-i128:legacy_consumer"]
        report = self.report(frozen, controls, evidence)
        blockers = report["tuples"]["arithmetic-i128"]["stages"]["S3"]["blockers"]
        self.assertIn("REVERSE_NATIVE_REPLAY_NOT_OBSERVED:zeta-signed-gram-legacy", blockers)
        change = q.invalidate(self.catalog, ["source:ZE"])
        self.assertIn("zeta-signed-gram-legacy", change["required_reverse_consumers"])
        self.assertIn("conditional-v2", change["invalidated_tuples"])
        frozen, controls, evidence = self.selection(["arithmetic-i64"])
        report = self.report(frozen, controls, evidence)
        blockers = report["tuples"]["arithmetic-i64"]["stages"]["S0"]["blockers"]
        self.assertIn("EXACT_PROVIDER_SOURCE_NOT_OBSERVED:E2", blockers)
        for field, value in (("source_roles", "E2"), ("dependency_keys", "source:E2")):
            altered = deepcopy(self.catalog["matrix"])
            row = next(r for r in altered["tuples"] if r["id"] == "arithmetic-i64")
            row[field].remove(value)
            original_read = q._read_json
            def read(path):
                return altered if path.name == "acceptance_matrix.v2.json" else original_read(path)
            with self.subTest(field=field), patch.object(q, "_read_json", side_effect=read), \
                    self.assertRaisesRegex(ValueError, "reverse replay"):
                q.load_catalog()

    def test_I22_D06_removed_controls_and_missing_or_skipped_results_cannot_pass(self):
        frozen, run, _ = self.selection(["wire-v2"])
        with self.assertRaisesRegex(ValueError, "missing or duplicate"):
            self.report(frozen, replace(run, records=run.records[:-1]))
        for status in ("SKIP", "EXPECTED_FAILURE", "UNEXPECTED_SUCCESS", "MISSING", "NOT_EXECUTED"):
            records = deepcopy(list(run.records)); records[0]["status"] = status
            report = self.report(frozen, replace(run, records=tuple(records)))
            self.assertTrue(any("CONTROL_" + status in b for b in
                                report["tuples"]["wire-v2"]["stages"]["S2"]["blockers"]))
        altered = deepcopy(self.catalog["matrix"])
        altered["tuples"][0]["mandatory_controls"].pop(0)
        original_read = q._read_json
        def read(path):
            return altered if path.name == "acceptance_matrix.v2.json" else original_read(path)
        with patch.object(q, "_read_json", side_effect=read), self.assertRaisesRegex(ValueError, "mandatory control was removed"):
            q.load_catalog()

    def test_I22_D07_numeric_observation_cannot_be_relabelled_receiving_lean(self):
        frozen, _, evidence = self.selection(["count-law-v2"])
        bound = evidence["count-law-v2:receiving"]
        observation = replace(bound.observation, mode="native_numeric", lean=None)
        with self.assertRaises(AppError):
            q.bind_evidence(frozen, "count-law-v2", "receiving", replace(bound, observation=observation))
        policy = deepcopy(bound.policy); policy["mode"] = "native_numeric"
        with self.assertRaisesRegex(ValueError, "changed after freeze"):
            q.bind_evidence(frozen, "count-law-v2", "receiving", replace(bound, policy=policy))
        with self.assertRaisesRegex(ValueError, "in-memory evidence"):
            q.bind_evidence(frozen, "count-law-v2", "receiving", bound.receipt)

    def test_catalogue_cannot_remove_native_lean_containment_or_reverse_obligations(self):
        original_read = q._read_json
        for field in ("evidence_roles", "aggregate_runtime_required", "source_use"):
            altered = deepcopy(self.catalog["matrix"])
            row = next(r for r in altered["tuples"] if r["id"] == "lp-v2")
            row[field] = {"evidence_roles": {}, "aggregate_runtime_required": False,
                          "source_use": "INDEPENDENT_RECEIVING_MATHEMATICS_SOURCE_REFERENCES_ONLY"}[field]
            def read(path):
                return altered if path.name == "acceptance_matrix.v2.json" else original_read(path)
            with self.subTest(field=field), patch.object(q, "_read_json", side_effect=read), self.assertRaises(ValueError):
                q.load_catalog()
        fixtures = deepcopy(self.catalog["fixtures"])
        fixtures["reverse_consumers"].pop()
        def read(path):
            return fixtures if path.name == "fixture_manifest.v2.json" else original_read(path)
        with patch.object(q, "_read_json", side_effect=read), self.assertRaisesRegex(ValueError, "reverse consumer removed"):
            q.load_catalog()

        for change in ("alias", "swap", "kind", "reverse", "additional"):
            fixtures = deepcopy(self.catalog["fixtures"])
            matrix = deepcopy(self.catalog["matrix"])
            controls = fixtures["controls"]
            first, second = controls[:2]
            if change == "alias":
                second.update({k: first[k] for k in ("path", "test_id", "kind")})
            elif change == "swap":
                first["id"], second["id"] = second["id"], first["id"]
            elif change == "kind":
                next(c for c in controls if c["kind"] == "receiving_lean")["kind"] = "python"
            elif change == "reverse":
                gram = next(c for c in fixtures["reverse_consumers"] if c["id"] == "zeta-signed-gram-legacy")
                gram["required_test_ids"].clear()
            else:
                extra = "XC-T03:additional_1"
                fixtures["controls"] = [c for c in controls if c["id"] != extra]
                next(r for r in matrix["tuples"] if r["id"] == "count-law-v2")["mandatory_controls"].remove(extra)
            def read(path):
                if path.name == "fixture_manifest.v2.json":
                    return fixtures
                return matrix if path.name == "acceptance_matrix.v2.json" else original_read(path)
            with self.subTest(change=change), patch.object(q, "_read_json", side_effect=read), \
                    self.assertRaisesRegex(ValueError, "mandatory control assignment changed"):
                q.load_catalog()

    def test_runner_distinguishes_subtest_failure_and_unexpected_success(self):
        class Fixture(unittest.TestCase):
            def test_subtest(self):
                with self.subTest(case="bad"):
                    self.fail("synthetic failure to check result aggregation")
            @unittest.expectedFailure
            def test_unexpected(self):
                pass
        result = unittest.TextTestRunner(stream=io.StringIO(), resultclass=q._Result).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(Fixture))
        self.assertEqual(result.outcomes[Fixture("test_subtest").id()], "FAIL")
        self.assertEqual(result.outcomes[Fixture("test_unexpected").id()], "UNEXPECTED_SUCCESS")
        with self.assertRaisesRegex(ValueError, "mandatory control load failed"):
            q._load_exact_control(__name__ + ".XCompIntegrationV2Tests.test_missing_control")
        with patch.object(unittest.TestLoader, "loadTestsFromName",
                          return_value=unittest.TestSuite([Fixture("test_subtest")])):
            with self.assertRaisesRegex(ValueError, "mandatory method not uniquely discovered"):
                q._load_exact_control(__name__ + ".XCompIntegrationV2Tests.test_other_control")

    def test_actual_wire_methods_run_without_native_or_release_claim(self):
        if run_in_locked_environment(self):
            return
        frozen = q.freeze(tuples=["wire-v2"])
        controls = q.execute_controls(frozen)
        self.assertGreaterEqual(len(controls.records), 8)
        self.assertTrue(all(r["status"] == "PASS" for r in controls.records), controls.log.decode())
        report = q.qualify(frozen, controls)
        self.assertFalse(report["selected_candidate_S3_qualified"])
        self.assertFalse(report["portfolio_candidate_S3_qualified"])
        self.assertFalse(report["release_authorized"])
        self.assertFalse(report["production_registry_changed"])
        self.assertIn("CONTROLS_ONLY_NOT_CANDIDATE_QUALIFICATION",
                      report["tuples"]["wire-v2"]["stages"]["S0"]["blockers"])


if __name__ == "__main__":
    unittest.main()
