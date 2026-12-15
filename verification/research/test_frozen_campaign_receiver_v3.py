"""Synthetic end-to-end format controls; mocked process/Git checks grant no evidence."""
from collections import Counter
from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

try:
    from . import unified_segmented_method_evidence_v3 as s
except ImportError:
    import unified_segmented_method_evidence_v3 as s


@contextmanager
def fixture(mutate=None, *, offline=False):
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        source = {"commit": "a" * 40, "tree": "b" * 40}
        runner, harness = root / "runner.py", root / "harness.py"
        runner.write_bytes(b"synthetic runner only\n")
        harness.write_bytes(b"synthetic fixture only\n")
        methods = sorted(["test_alpha.Unit.test_a", *s.EXPECTED_SKIPS])
        python = {"python": "/venv/bin/python", "python_binary": "/runtime/bin/python3.13",
            "python_sha256": "a" * 64, "python_prefix": "/venv", "python_base_prefix": "/runtime",
            "python_venv_config_sha256": "b" * 64, "python_version": "synthetic version"}
        full = {**python, "format": "Permansson.UnifiedReceivingRuntime.v2", "compiler": "/runtime/bin/lean"}
        authority = {"independent_acceptance": False, "release_authorized": False,
                     "production_qualified": False, "publication_authorized": False}
        policy = {"test_methods": {"research": methods, "application": ["test_app.Unit.test_x"]}}
        (root / "qualification_scope.v2.json").write_bytes(s.canonical(policy))
        frozen = {"source": source, "sources": {"fixture.py": "d" * 64},
            "scope_sha256": s.digest(s.canonical(policy)), "test_methods": policy["test_methods"],
            "runtime": full, "compiled_closure_sha256": "e" * 64}
        freeze_raw = s.canonical(frozen)
        freeze_pin = s.digest(freeze_raw)
        binding = {"source": source, "sources_sha256": s.digest(s.canonical(frozen["sources"])),
            "python_identity": python, "original_runner_sha256": s.digest(runner.read_bytes()),
            "observation_harness_sha256": s.digest(harness.read_bytes()), "supervisor_sha256": s.SUPERVISOR_SHA256,
            "compiler_observation_performed": False, "full_v2_runtime_verified": True,
            "full_runtime": full, "full_runtime_sha256": s.digest(s.canonical(full)),
            "compiled_closure_sha256": frozen["compiled_closure_sha256"], "scope_sha256": frozen["scope_sha256"]}
        locations = {"origin_output": "/observations", "origin_repo": "/source", "harness_path": "/harness.py",
                     "supervisor_path": "/supervisor.py", "wrapper_argv": ["/venv/bin/python", "-B", "/harness.py", "run"]}
        base = {"PATH": "/runtime/bin:/venv/bin:/usr/bin:/bin"}
        extension = {"TMPDIR": "/observations/temporary"}
        provisioning_files, provisioning = {}, None
        if offline:
            config = b"[global]\nno-index = true\nfind-links = /selected-wheelhouse\n"
            wheels = s.canonical({"format": "Permansson.OfflineWheelhouseManifest.v1",
                "files": {"example-1.0-py3-none-any.whl": {"sha256": "f" * 64, "bytes": 123}}})
            provisioning = {"format": "Permansson.OfflinePipProvisioning.v1",
                "config_path": "/observations/provisioning/pip.conf", "config_sha256": s.digest(config),
                "wheelhouse_path": "/selected-wheelhouse", "wheelhouse_manifest_sha256": s.digest(wheels)}
            binding["offline_provisioning"] = provisioning
            extension["PIP_CONFIG_FILE"] = provisioning["config_path"]
            provisioning_files = {"provisioning/pip.conf": config,
                                  "provisioning/wheelhouse_manifest.json": wheels}
        expected = {m: "SKIPPED" if m in s.EXPECTED_SKIPS else "PASS" for m in methods}
        plan = {"format": "Permansson.FrozenSegmentPlan.v3", "area": "research",
            "origin_freeze_sha256": freeze_pin, "binding": binding, "authority": authority,
            "qualification_promotion": False, "original_v2_verdict_preserved": True,
            "execution": "SEQUENTIAL_FRESH_PROCESSES_WHOLE_MODULES", "full_area_methods": methods,
            "selected_methods": methods, "selected_modules": sorted({m.split('.')[0] for m in methods}),
            "not_selected_methods": [], "carried_pass_methods": [], "carried_pass_modules": [],
            "expected_local_skips": s.EXPECTED_SKIPS, "environment_base": base,
            "environment_extension": extension, "environment": {**base, **extension},
            "segments": [{"id": "P001", "modules": sorted({m.split('.')[0] for m in methods}),
                          "methods": methods, "timeout_seconds": 7200}]}
        if provisioning is not None:
            plan["offline_provisioning"] = provisioning
        files = {"freeze.json": freeze_raw, "plan.json": s.canonical(plan),
                 "P001/run.log": b"synthetic fixture log", "P001/cleanup.json": b"{}",
                 "calibration.json": b"{}", "postcheck.json": s.canonical(binding),
                 "P001/precheck.json": s.canonical(binding), "P001/postcheck.json": s.canonical(binding),
                 "P001/discovery.json": s.canonical({"area": "research", "methods": methods}),
                 "P001/methods.json": s.canonical({"format": "Permansson.UnifiedTestMethods.v2",
                     "discovered": methods, "outcomes": expected, "errors": []})}
        files.update(provisioning_files)
        events = []
        for name in methods:
            events.extend([{"event": "START", "method": name, "utc": "2026-12-14T10:00:00+00:00"},
                           {"event": "STOP", "method": name, "utc": "2026-12-14T10:00:01+00:00",
                            "outcome": expected[name], "elapsed_seconds": 0.1}])
        files["P001/events.jsonl"] = b"".join(s.canonical(row) + b"\n" for row in events)
        pin = lambda name: s.digest(files[name])
        worker = {"format": "Permansson.FrozenSegmentWorker.v3", "area": "research", "segment_id": "P001",
            "origin_freeze_sha256": freeze_pin, "plan_sha256": pin("plan.json"), "complete": True,
            "all_selected_methods_passed": False, "locally_expected_outcomes": True, "expected_outcomes": expected,
            "source_runtime_unchanged": True, "counts": dict(Counter(expected.values())), "skips": s.EXPECTED_SKIPS,
            "timings_seconds": {m: 0.1 for m in methods}, "duration_seconds": 1,
            "compiler_observation_performed": False, "full_v2_runtime_verified": True,
            "qualification_promotion": False, "authority": authority}
        for name in ("methods", "events", "discovery", "precheck", "postcheck"):
            worker[name + "_sha256"] = pin("P001/" + name + (".jsonl" if name == "events" else ".json"))
        files["P001/worker.json"] = s.canonical(worker)
        files["P001/invocation.json"] = s.canonical({"exit_code": 0, "wall_seconds": 2})
        ref = {"id": "P001", "worker_sha256": pin("P001/worker.json"),
            "invocation_sha256": pin("P001/invocation.json"), "cleanup_sha256": pin("P001/cleanup.json"),
            "log_sha256": pin("P001/run.log"), "exit_code": 0, "timed_out": False,
            "command_status": "PASS", "actual_process_returncode": 0, "cleanup_verified": True}
        files["launch.json"] = s.canonical({"format": "Permansson.FrozenSegmentLaunch.v3",
            "wrapper_argv": locations["wrapper_argv"], "cwd": "/source", "plan_sha256": pin("plan.json"),
            "origin_freeze_sha256": freeze_pin, "binding": binding, "worker_environment": plan["environment"]})
        files["observation.json"] = s.canonical({"format": "Permansson.FrozenSegmentsObservation.v3",
            "area": "research", "plan_sha256": pin("plan.json"), "origin_freeze_sha256": freeze_pin,
            "binding": binding, "authority": authority, "full_research_qualified": False,
            "local_complete": False, "release_complete": False, "original_v2_verdict_preserved": True,
            "full_v2_runtime_verified": True, "postcheck_sha256": pin("postcheck.json"), "source_runtime_unchanged": True,
            "invocations": [ref], "observed_outcomes": expected, "counts": dict(Counter(expected.values())),
            "validated_local_pass_methods": [m for m in methods if expected[m] == "PASS"],
            "validated_local_observed_methods": methods, "all_selected_local_methods_observed": True,
            "missing_selected_methods": [], "not_selected_methods": []})
        files["progress.json"] = s.canonical({"format": "Permansson.FrozenSegmentProgress.v3",
            "terminal_campaign": False, "qualification_promotion": False, "plan_sha256": pin("plan.json"),
            "origin_freeze_sha256": freeze_pin, "invocations": [ref], "observed_counts": dict(Counter(expected.values()))})
        if mutate:
            mutate(files)
        manifest = {"files": {name: {"sha256": s.digest(raw), "bytes": len(raw)} for name, raw in files.items()}}
        for name, raw in files.items():
            path = root / "bundle" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        manifest_raw = s.canonical(manifest)
        (root / "bundle/MANIFEST.json").write_bytes(manifest_raw)
        bundle = s.EvidenceBundle(root / "bundle", s.digest(manifest_raw))
        q = SimpleNamespace(AREA=root, ROOT=root, __file__=runner, AUTHORITY=authority, canonical=s.canonical,
            clean_source=lambda *args: source, source_inventory=lambda *args: frozen["sources"],
            verify_freeze=lambda value, **kw: value, digest=lambda path: s.digest(Path(path).read_bytes()),
            runtime_environment=lambda runtime: base)
        class FakeCleanup:
            def __init__(self, *args):
                self.audit = SimpleNamespace(_owner=lambda value, methods: {"kind": "METHOD"})
            def calibration(self, runtime):
                return {"supervisor_process": {"cwd": "/source"}}
            def cleanup(self, *args):
                return {"command_result": {"exit_code": 0, "actual_process_returncode": 0,
                         "status": "PASS", "timed_out": False}}
        with patch.object(s, "CleanupVerifier", FakeCleanup):
            yield (bundle, frozen, freeze_pin, locations, root / "unused-auditor", root / "unused-supervisor",
                   harness, s.digest(harness.read_bytes()), q)


class FrozenProtocolFormatControls(unittest.TestCase):
    def test_complete_segment_keeps_literal_skips_and_never_awards_qualification(self):
        with fixture() as args:
            result = s.verify_frozen_campaign(*args)
        self.assertTrue(result["complete_v2_runtime_bound"])
        self.assertTrue(result["terminal_campaign_observed"])
        self.assertFalse(result["full_source_qualification_complete"])
        self.assertEqual(len(result["supported_pass_methods"]), 1)
        for name in s.EXPECTED_SKIPS:
            self.assertEqual(result["method_evidence"][name]["local_outcome"], "SKIPPED")
            self.assertTrue(result["method_evidence"][name]["method_observation_supported"])

    def test_real_progress_schema_does_not_create_terminal_campaign(self):
        with fixture() as args:
            result = s.verify_frozen_terminal_prefix(*args)
        self.assertEqual(result["status"], "FROZEN_RUNTIME_TERMINAL_PREFIX_RECONCILED")
        self.assertFalse(result["terminal_campaign_observed"])
        self.assertFalse(result["full_source_qualification_complete"])
        # A capture can contain tail files after the last actual controller
        # progress update.  Preserve their bytes as history without inferring
        # a terminal invocation or method observations from their file names.
        def unfinished(files):
            progress = s.parse(files["progress.json"])
            progress.update(invocations=[], observed_counts={})
            files["progress.json"] = s.canonical(progress)
        with fixture(unfinished) as args:
            result = s.verify_frozen_terminal_prefix(*args)
        self.assertEqual(result["method_evidence"], {})
        self.assertEqual(result["attempt_history"]["P001"]["accepted_methods"], [])
        self.assertIn("P001/worker.json", result["attempt_history"]["P001"]["raw_partial_artifacts"])
        self.assertEqual(result["unobserved_planned_segments"][0]["status"],
                         "NO_TERMINAL_INVOCATION_IN_SELECTED_CAPTURE")
        def inconsistent(files):
            progress = s.parse(files["progress.json"])
            progress["observed_counts"] = {}
            files["progress.json"] = s.canonical(progress)
        with fixture(inconsistent) as args, self.assertRaises(ValueError):
            s.verify_frozen_terminal_prefix(*args)

    def test_missing_full_discovery_receipt_rejected(self):
        with fixture(lambda files: files.pop("P001/discovery.json")) as args:
            with self.assertRaises(ValueError):
                s.verify_frozen_campaign(*args)

    def test_frozen_bytes_must_match_actual_selected_freeze(self):
        with fixture(lambda files: files.update({"freeze.json": b"{}"})) as args:
            with self.assertRaises(ValueError):
                s.verify_frozen_campaign(*args)

    def test_missing_worker_post_runtime_verification_is_rejected(self):
        with fixture(lambda files: files.pop("P001/postcheck.json")) as args:
            with self.assertRaises(ValueError):
                s.verify_frozen_campaign(*args)

    def test_source_only_schema_cannot_enter_full_runtime_receiver(self):
        with fixture() as args:
            with self.assertRaises(ValueError):
                s.verify_sourcebound_campaign(*args)

    def test_offline_provisioning_is_separate_pinned_policy(self):
        with fixture(offline=True) as args:
            result = s.verify_frozen_campaign(*args)
            prefix = s.verify_frozen_terminal_prefix(*args)
        policy = result["offline_provisioning"]
        self.assertEqual(policy["format"], "Permansson.OfflinePipProvisioning.v1")
        self.assertEqual(prefix["offline_provisioning"], policy)
        self.assertNotIn("offline_provisioning", result["actual_runtime"])
        self.assertFalse(result["full_source_qualification_complete"])
        self.assertTrue(all(row["offline_provisioning_sha256"] == s.digest(s.canonical(policy))
                            for row in result["method_evidence"].values()))

    def test_offline_config_or_manifest_tampering_is_rejected(self):
        for name in ("provisioning/pip.conf", "provisioning/wheelhouse_manifest.json"):
            for missing in (False, True):
                def mutate(files):
                    if missing:
                        files.pop(name)
                    else:
                        files[name] += b" "
                with self.subTest(name=name, missing=missing), fixture(mutate, offline=True) as args:
                    with self.assertRaises(ValueError):
                        s.verify_frozen_campaign(*args)

    def test_offline_policy_refuses_network_global_and_escaping_inputs(self):
        def altered(config=None, wheelhouse=None, config_path=None, manifest=None):
            def mutate(files):
                plan = s.parse(files["plan.json"])
                policy = plan["offline_provisioning"]
                if config is not None:
                    files["provisioning/pip.conf"] = config
                    policy["config_sha256"] = s.digest(config)
                if wheelhouse is not None:
                    policy["wheelhouse_path"] = wheelhouse
                if config_path is not None:
                    policy["config_path"] = config_path
                if manifest is not None:
                    raw = s.canonical(manifest)
                    files["provisioning/wheelhouse_manifest.json"] = raw
                    policy["wheelhouse_manifest_sha256"] = s.digest(raw)
                plan["binding"]["offline_provisioning"] = deepcopy(policy)
                files["plan.json"] = s.canonical(plan)
            return mutate
        mutations = [altered(config=b"[global]\nno-index = false\nfind-links = /selected-wheelhouse\n"),
            altered(config=b"[global]\nno-index = true\nfind-links = /selected-wheelhouse\ntrusted-host = example.invalid\n"),
            altered(wheelhouse="https://example.invalid/wheels"), altered(wheelhouse="/selected/../other"),
            altered(config_path="/etc/pip.conf"),
            altered(manifest={"format": "Permansson.OfflineWheelhouseManifest.v1", "files": {
                "../outside.whl": {"sha256": "f" * 64, "bytes": 123}}}),
            altered(manifest={"format": "Permansson.OfflineWheelhouseManifest.v1", "files": {
                "example.whl": {"sha256": "f" * 64, "bytes": True}}})]
        for index, mutate in enumerate(mutations):
            with self.subTest(index=index), fixture(mutate, offline=True) as args:
                plan = args[0].json("plan.json")
                with self.assertRaises(ValueError):
                    s.offline_provisioning(args[0], plan, plan["binding"], "/observations")

    def test_offline_extension_rejects_unreviewed_environment_and_postchange(self):
        def injected(files):
            plan = s.parse(files["plan.json"])
            plan["environment_extension"]["GITHUB_ACTIONS"] = "true"
            plan["environment"]["GITHUB_ACTIONS"] = "true"
            files["plan.json"] = s.canonical(plan)
        def missing_binding(files):
            plan = s.parse(files["plan.json"])
            del plan["binding"]["offline_provisioning"]
            files["plan.json"] = s.canonical(plan)
        def postchange(files):
            binding = s.parse(files["P001/postcheck.json"])
            binding["offline_provisioning"]["wheelhouse_manifest_sha256"] = "e" * 64
            files["P001/postcheck.json"] = s.canonical(binding)
            worker = s.parse(files["P001/worker.json"])
            worker["postcheck_sha256"] = s.digest(files["P001/postcheck.json"])
            files["P001/worker.json"] = s.canonical(worker)
            for name in ("observation.json", "progress.json"):
                aggregate = s.parse(files[name])
                aggregate["invocations"][0]["worker_sha256"] = s.digest(files["P001/worker.json"])
                files[name] = s.canonical(aggregate)
        for mutate in (injected, missing_binding, postchange):
            with self.subTest(mutation=mutate.__name__), fixture(mutate, offline=True) as args:
                with self.assertRaises(ValueError):
                    s.verify_frozen_campaign(*args)


if __name__ == "__main__":
    unittest.main()
