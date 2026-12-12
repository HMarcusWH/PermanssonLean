"""Operational-driver boundaries; synthetic events below are never run evidence."""
from copy import deepcopy
from dataclasses import replace
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from verification.research.xcomp import qualify_v2 as q
from verification.research.xcomp import operational_v2 as op


class ProviderCheckoutControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.git("init", "-q")
        (self.root / "source.txt").write_text("first exact source\n")
        self.git("add", "source.txt")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "fixture")
        self.pin = {"repository": "HMarcusWH/Riemann-Encabulator",
                    "commit": self.git("rev-parse", "HEAD").strip(),
                    "tree": self.git("rev-parse", "HEAD^{tree}").strip()}

    def git(self, *args):
        return subprocess.check_output(["/usr/bin/git", "-C", str(self.root), *args], text=True,
            stderr=subprocess.PIPE, env={"PATH": os.defpath, "LANG": "C.UTF-8", "GIT_CONFIG_NOSYSTEM": "1",
                                         "GIT_CONFIG_GLOBAL": os.devnull})

    def test_exact_clean_checkout_records_full_bytes(self):
        value = q.provider_snapshot(self.root, self.pin)
        self.assertEqual(value["commit"], self.pin["commit"])
        self.assertEqual(value["status"], "EXACT_GIT_COMMIT_TREE_OBSERVED")
        self.assertRegex(value["tracked_source_sha256"], "^[0-9a-f]{64}$")

    def test_available_old_commit_object_does_not_make_new_checkout_selected(self):
        (self.root / "source.txt").write_text("second exact source\n")
        self.git("add", "source.txt")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "second")
        self.assertEqual(self.git("rev-parse", self.pin["commit"] + "^{tree}").strip(), self.pin["tree"])
        with self.assertRaisesRegex(ValueError, "checkout differs"):
            q.provider_snapshot(self.root, self.pin)

    def test_dirty_and_hidden_provider_sources_rejected(self):
        (self.root / "source.txt").write_text("mutated\n")
        with self.assertRaisesRegex(ValueError, "not clean"):
            q.provider_snapshot(self.root, self.pin)
        self.git("update-index", "--assume-unchanged", "source.txt")
        with self.assertRaisesRegex(ValueError, "hidden index"):
            q.provider_snapshot(self.root, self.pin)

    def test_inherited_git_dir_cannot_redirect_provider_inspection(self):
        from verification.integrity.reports import HardeningError
        with patch.dict(os.environ, {"GIT_DIR": "/nonexistent/attacker", "GIT_WORK_TREE": "/nonexistent"}), \
             self.assertRaisesRegex(HardeningError, "redirection"):
            q.provider_snapshot(self.root, self.pin)

    def test_provider_change_is_detected_before_evidence_reuse(self):
        observed = q.provider_snapshot(self.root, self.pin)
        data = {"provider_sources": {"E1": observed}, "catalog": {"matrix": {"selected_sources": {"E1": self.pin}}}}
        self.assertEqual(q.provider_sources_unchanged(data), [])
        (self.root / "source.txt").write_text("later mutation\n")
        self.assertEqual(q.provider_sources_unchanged(data), ["E1"])

    def test_git_clean_filter_is_rejected_before_status_can_execute_it(self):
        marker = self.root / "executed-marker"
        self.git("config", "filter.operator.clean", "touch " + str(marker))
        with self.assertRaisesRegex(ValueError, "Git configuration"):
            q.provider_snapshot(self.root, self.pin)
        self.assertFalse(marker.exists())


class OperationalPlanControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = q.load_catalog()
        cls.base = q.freeze(tuples=["wire-v2"])

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def pinned(self, name, raw=b"{}"):
        (self.root / name).write_bytes(raw)
        return {"path": name, "sha256": q.digest(raw)}

    def plan(self, jobs, selected=("ct-interval-v2",)):
        path = self.root / "plan.json"
        path.write_bytes(q.encoded({"format": op.FORMAT, "jobs": jobs}))
        return op.load_plan(path, selected=q._closure(self.catalog["matrix"]["tuples"], list(selected)),
                            catalog=self.catalog)

    def frozen(self, plan, policies=None):
        data = self.base.data()
        data["selected_tuples"] = q._closure(self.catalog["matrix"]["tuples"], ["ct-interval-v2"])
        data["policies"] = policies or {}
        data["execution_plan"] = op.plan_binding(plan)
        return q.FrozenSelection(q.encoded(data), q.ROOT)

    def event(self):
        source = self.base.data()["source"]
        env = {**{k: source[k] for k in ("repository", "commit", "tree")}, "toolchain": "synthetic-driver-control",
               **{k: q.digest(k.encode()) for k in ("closure_sha256", "executable_sha256", "verifier_sha256",
                                                     "rule_registry_sha256", "resource_profile_sha256")}}
        return q.authority.Observation(mode="native_numeric", goal=b"synthetic goal", subject=b"synthetic subject",
            result=b"synthetic result", evidence=b"synthetic adapter data, not a native observation", log=b"",
            succeeded=True, environment=env, used={})

    def test_plan_rejects_observation_importer_and_arbitrary_command(self):
        for job in ({"adapter": "observation_json", "observation": {"succeeded": True}},
                    {"adapter": "receiver_candidate", "request": self.pinned("request"), "argv": ["sh", "-c", "true"]}):
            with self.subTest(job=job), self.assertRaises(ValueError):
                self.plan({"ct-interval-v2:independent": job})

    def test_local_candidate_cannot_be_native_provider(self):
        with self.assertRaisesRegex(ValueError, "cannot replace"):
            self.plan({"exp-v2:native": {"adapter": "receiver_candidate", "request": self.pinned("request")}})

    def test_stale_input_hash_and_duplicate_json_key_rejected(self):
        spec = self.pinned("request"); spec["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "differ"):
            self.plan({"ct-interval-v2:independent": {"adapter": "receiver_candidate", "request": spec}})
        path = self.root / "duplicates.json"
        path.write_text('{"format":"' + op.FORMAT + '","jobs":{},"jobs":{}}')
        with self.assertRaisesRegex(ValueError, "duplicate"):
            op.load_plan(path, selected=["wire-v2"], catalog=self.catalog)

    def test_pinned_input_change_after_load_rejected(self):
        plan = self.plan({"ct-interval-v2:independent": {"adapter": "receiver_candidate", "request": self.pinned("request")}})
        (self.root / "request").write_bytes(b'{"changed":true}')
        with self.assertRaisesRegex(ValueError, "changed after selection"):
            op.check_inputs(plan)

    def test_independent_native_requires_same_tuple_fresh_producer(self):
        with self.assertRaisesRegex(ValueError, "same-attempt"):
            self.plan({"exp-v2:independent": {"adapter": "independent_native", "native_role": "arithmetic-i64:native"}})

    def test_runtime_hash_is_checked_without_loading_binary_as_json(self):
        compiler = Path(sys.executable).resolve()
        job = {"adapter": "receiving_scope", "compiler": {"path": str(compiler), "sha256": op._hash_file(compiler)}}
        plan = self.plan({"count-law-v2:receiving": job}, selected=("count-law-v2",))
        self.assertEqual(plan.inputs, ())
        self.assertEqual(plan.job_map()["count-law-v2:receiving"]["compiler_sha256"], job["compiler"]["sha256"])
        job["compiler"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "runtime executable differs"):
            self.plan({"count-law-v2:receiving": job}, selected=("count-law-v2",))

    def test_preparation_does_not_emit_bound_accepting_evidence(self):
        key = "ct-interval-v2:independent"
        plan = self.plan({key: {"adapter": "receiver_candidate", "request": self.pinned("request")}})
        frozen = self.frozen(plan)
        with patch.object(q, "source_snapshot", return_value=frozen.data()["source"]), \
             patch.object(op, "_candidate_observation", return_value=(self.event(), None)):
            evidence, report = op.execute_plan(frozen, plan, self.root / "prepare", prepare=True)
        self.assertEqual(evidence, {})
        self.assertTrue(report["preparation_only"])
        self.assertFalse(report["release_authorized"])
        self.assertEqual(report["jobs"][key]["status"], "PREPARATION_ONLY")
        self.assertEqual(set(json.loads((self.root / "prepare/prepared_policies.json").read_bytes())), {key})

    def test_accepting_run_rebinds_pre_frozen_policy(self):
        key = "ct-interval-v2:independent"; event = self.event()
        plan = self.plan({key: {"adapter": "receiver_candidate", "request": self.pinned("request")}})
        frozen = self.frozen(plan, {key: op._policy(key, event)})
        with patch.object(q, "source_snapshot", return_value=frozen.data()["source"]), \
             patch.object(op, "_candidate_observation", return_value=(event, None)):
            evidence, report = op.execute_plan(frozen, plan, self.root / "execution")
        self.assertIsInstance(evidence[key], q.BoundEvidence)
        self.assertEqual(evidence[key].selection_sha256, frozen.identity)
        self.assertEqual(evidence[key].role_key, key)
        self.assertEqual(report["jobs"][key]["status"], "OBSERVATION_BOUND")
        self.assertFalse(any(evidence[key].receipt["authority"].values()))

    def test_changed_result_and_failed_adapter_never_get_bound_receipt(self):
        key = "ct-interval-v2:independent"; event = self.event()
        plan = self.plan({key: {"adapter": "receiver_candidate", "request": self.pinned("request")}})
        frozen = self.frozen(plan, {key: op._policy(key, event)})
        with patch.object(q, "source_snapshot", return_value=frozen.data()["source"]), \
             patch.object(op, "_candidate_observation", return_value=(replace(event, result=b"changed"), None)):
            evidence, report = op.execute_plan(frozen, plan, self.root / "execution")
        self.assertEqual(evidence, {})
        self.assertEqual(report["jobs"][key]["status"], "EXECUTION_FAILED")
        self.assertFalse((self.root / "execution/ct-interval-v2--independent/receipt.json").exists())
        self.assertTrue((self.root / "execution/ct-interval-v2--independent/failure.json").is_file())

        # A late write failure must not leak a receipt, policy or usable evidence.
        original_write = Path.write_bytes
        def fail_log(target, data):
            if target.name == "observation.log":
                raise OSError("injected observation log write failure")
            return original_write(target, data)
        for prepare in (False, True):
            output = self.root / ("failed-prepare" if prepare else "failed-execution")
            with self.subTest(prepare=prepare), patch.object(Path, "write_bytes", fail_log), \
                 patch.object(q, "source_snapshot", return_value=frozen.data()["source"]), \
                 patch.object(op, "_candidate_observation", return_value=(event, None)):
                evidence, report = op.execute_plan(frozen, plan, output, prepare=prepare)
                self.assertEqual(report["jobs"][key]["status"], "EXECUTION_FAILED")
                self.assertIn("injected observation", report["jobs"][key]["reason"])
                self.assertEqual(evidence, {})
                if prepare:
                    self.assertEqual(json.loads((output / "prepared_policies.json").read_bytes()), {})
                self.assertFalse((output / "ct-interval-v2--independent/receipt.json").exists())

        # Large literal inventories must remain intact outside the wire envelope.
        full = {"closure": {"imports": {"Fixture": "x" * (q.authority.MAX_BYTES + 1)}},
                "instance": {}, "fresh_source_compilations": {}}
        binding = op._instance_evidence(self.root, full)
        self.assertLess(len(binding), q.authority.MAX_BYTES)
        path = self.root / "instance-evidence.json"
        self.assertEqual(path.read_bytes(), q.encoded(full) + b"\n")
        self.assertEqual(json.loads(binding)["files"], {path.name: q.digest(path.read_bytes())})
        with self.assertRaises(FileExistsError):
            op._instance_evidence(self.root, full)
        with patch.object(Path, "read_bytes", return_value=b"changed"), self.assertRaisesRegex(
                ValueError, "detached instance evidence differs"):
            op._instance_evidence(output, full)

        # A detached historical replay can exceed the 1 MiB wire limit.
        # Its complete on-disk contents must still equal the live observation.
        observed = {"operation": "signed-gram", "fixture": "x" * (q.authority.MAX_BYTES + 1)}
        path = self.root / "replay/result.v2.json"
        path.parent.mkdir()
        path.write_bytes(q.encoded(observed) + b"\n")
        binding = op._replay_evidence(self.root, observed)
        self.assertLess(len(binding), q.authority.MAX_BYTES)
        self.assertEqual(json.loads(binding)["files"]["replay/result.v2.json"], q.digest(path.read_bytes()))
        path.write_bytes(q.encoded(observed))
        with self.assertRaisesRegex(ValueError, "detached replay result differs"):
            op._replay_evidence(self.root, observed)

        # The independent probe supplies actual level names for the pinned
        # OPICA declarations. Never infer them from the old seven-field audit.
        row = {"declaration": "Fixture.poly", "type": "type", "proof": "proof",
               "axioms": ["propext"], "universes": ["u", "v"]}
        expected = [{"declaration": row["declaration"], "type_sha256": q.digest(b"type"),
                     "proof_sha256": q.digest(b"proof"), "axioms": row["axioms"]}]
        def export(record):
            return op._opica_exports("XCOMP_OPICA " + json.dumps(record), expected)
        self.assertEqual(export(row), [row])
        for bad in (dict(row, declaration="Fixture.other"), dict(row, type="changed"),
                    dict(row, proof="changed"), dict(row, axioms=[]), dict(row, universes=None),
                    dict(row, universes=["u", "u"]), {k: v for k, v in row.items() if k != "universes"}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                export(bad)

    def test_changed_plan_is_rejected_before_adapter(self):
        key = "ct-interval-v2:independent"
        plan = self.plan({key: {"adapter": "receiver_candidate", "request": self.pinned("request")}})
        frozen = self.frozen(plan)
        altered = replace(plan, payload=b'{"different":"plan"}')
        with self.assertRaisesRegex(ValueError, "differs from pre-run"):
            op.execute_plan(frozen, altered, self.root / "execution")

    def test_actual_single_worker_interval_observation_stays_narrow(self):
        examples = q._read_json(q.APP / "src/permansson_app/data/successor_candidate_examples.v2.json")["cases"]
        request = next(r for r in examples.values() if r["profile"] == "ct_uniformization" and r["mode"] == "interval_numeric")
        key = "ct-interval-v2:independent"
        plan = self.plan({key: {"adapter": "receiver_candidate", "request": self.pinned("request", q.encoded(request))}})
        frozen = self.frozen(plan); folder = self.root / "actual"; folder.mkdir()
        observation, native = op._candidate_observation(frozen, key, plan.job_map()[key], folder, plan)
        self.assertIsNone(native)
        self.assertEqual(observation.mode, "native_numeric")
        self.assertIsNone(observation.lean)
        self.assertTrue(observation.succeeded)
        receipt = q.authority.observed_receipt(op._policy(key, observation), observation)
        self.assertFalse(any(receipt["authority"].values()))
        self.assertEqual(json.loads(observation.evidence)["enforcement"], "single_worker_no_fork")

    def test_native_profile_hooks_match_registered_provider_profiles(self):
        from permansson_app.federation.registered_pipeline_v2 import PROFILES
        self.assertLessEqual(set(op.NATIVE_PROFILES.values()), set(PROFILES))

    def test_same_attempt_matrix_candidate_gets_actual_separate_numeric_check(self):
        from permansson_app.federation.registered_pipeline_v2 import PipelineRun
        request = q.encoded({"format": "Permansson.App.ExternalArithmeticRequest.v2", "operation": "matrix_product",
                             "profile": "i128", "left": [["2"]], "right": [["3"]]})
        candidate = q.encoded({"matrix": [["6"]]})
        # This native record is a synthetic fixture. Only the receiver checker
        # below actually executes; this test cannot qualify a provider tuple.
        native = PipelineRun("encabulator-v2-i128", request, candidate, "native_numeric", request, request,
                             candidate, b"synthetic-native-fixture", b"", {}, {}, {})
        key = "arithmetic-i128:independent"; folder = self.root / "checker"; folder.mkdir()
        observation, _ = op._independent_observation(self.base, key,
            {"native_role": "arithmetic-i128:native"}, folder, {"arithmetic-i128:native": native})
        self.assertEqual(json.loads(observation.result)["result"]["matrix"], [["6"]])
        self.assertEqual(observation.environment["repository"], q.authority.RECEIVER)
        self.assertIsNone(observation.lean)

    def test_conditional_reference_binds_actual_goal_premises_and_source_identity(self):
        from permansson_app.federation.registered_pipeline_v2 import PipelineRun
        proof, policy = b'{"steps":[]}', b'{"policy":"synthetic-only"}'
        goal = q.encoded({"antecedents": [{"P": 1}], "consequent": {"Q": 2}})
        common = {"status": "conditional", "statement": {"Q": 2}, "usedAssumptions": [{"P": 1}],
                  "usedAntecedentIndices": [0], "proofSha256": q.digest(proof), "goalSha256": q.digest(goal),
                  "policySha256": q.digest(policy)}
        result = q.encoded({"format": "riemann-encabulator/conditional-receipt-v1", **common})
        reference = q.encoded({"format": "riemann-encabulator/conditional-python-replay-v1", **common})
        env = self.event().environment.copy()
        env.update(self.catalog["matrix"]["selected_sources"]["E2"])
        execution = {"mode": "SEPARATE_REFERENCE_PROGRAM", "result_sha256": q.digest(reference),
                     "closure_sha256": "1" * 64, "executable_sha256": "2" * 64,
                     "script_path": "provider/reference.py", "script_sha256": "3" * 64}
        native = PipelineRun("encabulator-v2-native-conditional", goal, proof, "native_conditional", goal, goal,
            result, proof, b"synthetic-reference-fixture", env, {"antecedent_0": q.encoded({"P": 1})}, {},
            reference, policy, execution)
        observed = op._conditional_reference_observation(self.base, "conditional-v2:independent", native)
        self.assertEqual(json.loads(observed.result)["status"], "conditional")
        self.assertEqual(json.loads(observed.evidence)["reference_source"]["repository"], "HMarcusWH/Riemann-Encabulator-2")
        self.assertFalse(json.loads(observed.evidence)["premise_discharge_claimed"])
        with self.assertRaises(Exception):
            op._conditional_reference_observation(self.base, "conditional-v2:independent",
                                                   replace(native, goal=goal + b" "))

    def test_mandatory_lean_controls_cannot_use_an_ambient_compiler(self):
        plan = self.plan({"ct-interval-v2:independent": {"adapter": "receiver_candidate", "request": self.pinned("request")}})
        with self.assertRaisesRegex(ValueError, "explicit pinned receiving compiler"):
            with op.controls_environment(self.frozen(plan), plan):
                self.fail("must not execute mandatory Lean control using an ambient tool")


class OperationalCliControls(unittest.TestCase):
    def test_candidate_blocked_exit_differs_from_controls_success(self):
        base = q.freeze(tuples=["wire-v2"])
        controls = q.ControlRun(base.identity, tuple({"test_id": name, "status": "PASS"}
                                    for name in q._required_tests(base.data())), b"synthetic CLI routing", True)
        report = {"tuples": {"wire-v2": {}}, "selected_candidate_S3_qualified": False,
                  "portfolio_candidate_S3_qualified": False}
        with tempfile.TemporaryDirectory() as temporary, patch.object(q, "freeze", return_value=base), \
             patch.object(q, "execute_controls", return_value=controls), patch.object(q, "qualify", return_value=report), \
             patch("sys.stdout", new_callable=io.StringIO):
            output = Path(temporary)
            self.assertEqual(q.main(["--mode", "candidate", "--tuple", "wire-v2", "--output", str(output / "candidate")]), 2)
            self.assertEqual(q.main(["--mode", "python-controls", "--tuple", "wire-v2", "--output", str(output / "controls")]), 0)
            report["selected_candidate_S3_qualified"] = True
            self.assertEqual(q.main(["--mode", "candidate", "--tuple", "wire-v2", "--output", str(output / "wire")]), 0)

        # Exercise the report itself in memory, independent of the CLI mocks.
        data = base.data()
        data["mode"] = "candidate"
        data["source"]["clean"] = True
        data["platform"] = data["catalog"]["matrix"]["platforms"][0]
        candidate = q.FrozenSelection(q.encoded(data), q.ROOT)
        with patch.object(q, "source_snapshot", return_value=data["source"]):
            report = q.qualify(candidate, replace(controls, selection_sha256=candidate.identity))
        self.assertTrue(report["selected_candidate_S3_qualified"])
        self.assertFalse(report["portfolio_candidate_S3_qualified"])
        self.assertFalse(report["release_authorized"])

    def test_provider_roots_and_policies_reach_freeze(self):
        base = q.freeze(tuples=["wire-v2"])
        controls = q.ControlRun(base.identity, (), b"synthetic CLI plumbing", True)
        report = {"tuples": {}, "selected_candidate_S3_qualified": False, "portfolio_candidate_S3_qualified": False}
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary); policies = root / "policies.json"; policies.write_text("{}")
            with patch.object(q, "freeze", return_value=base) as freeze, \
                 patch.object(q, "execute_controls", return_value=controls), patch.object(q, "qualify", return_value=report), \
                 patch("sys.stdout", new_callable=io.StringIO):
                q.main(["--policies", str(policies), "--provider-root", "E1=" + str(root / "provider"),
                        "--output", str(root / "output")])
            self.assertEqual(freeze.call_args.kwargs["policies"], {})
            self.assertEqual(freeze.call_args.kwargs["provider_roots"], {"E1": root / "provider"})

            # Exercise __main__ with a real operational plan. An in-process
            # call to q.main alone misses duplicate FrozenSelection classes.
            plan_path = root / "wire-plan.json"
            plan_path.write_bytes(q.encoded({"format": op.FORMAT, "jobs": {}}))
            plan = op.load_plan(plan_path, selected=["wire-v2"], catalog=q.load_catalog())
            selection = q.freeze(tuples=["wire-v2"], execution_plan=op.plan_binding(plan))
            argv = [str(q.__file__), "--mode", "candidate", "--tuple", "wire-v2",
                    "--execution-plan", str(plan_path), "--prepare-policies",
                    "--output", str(root / "cli")]
            with patch.object(sys, "argv", argv), patch.object(q, "freeze", return_value=selection), \
                 patch("sys.stdout", new_callable=io.StringIO), self.assertRaises(SystemExit) as result:
                runpy.run_path(str(q.__file__), run_name="__main__")
            self.assertEqual(result.exception.code, 0)
            prepared = json.loads((root / "cli/preparation/execution.json").read_bytes())
            self.assertTrue(prepared["preparation_only"])
            self.assertEqual(prepared["selection_sha256"], selection.identity)
            self.assertFalse(prepared["release_authorized"])

    def test_output_inside_source_and_duplicate_roots_rejected(self):
        with self.assertRaisesRegex(ValueError, "outside receiver source"):
            q.main(["--output", str(q.ROOT / "should-not-exist-xcomp-output")])
        with tempfile.TemporaryDirectory() as temporary, self.assertRaisesRegex(ValueError, "duplicate"):
            q.main(["--provider-root", "E1=/a", "--provider-root", "E1=/b", "--output", str(Path(temporary) / "out")])


if __name__ == "__main__":
    unittest.main()
