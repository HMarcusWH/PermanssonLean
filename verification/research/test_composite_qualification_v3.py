"""Synthetic adversarial controls; no real qualification or review is minted."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

try:
    from . import unified_composite_compiler_evidence_v3 as c
    from . import unified_segmented_method_evidence_v3 as s
    from . import unified_composite_qualification_v3 as v
except ImportError:
    import unified_composite_compiler_evidence_v3 as c
    import unified_segmented_method_evidence_v3 as s
    import unified_composite_qualification_v3 as v

M1, M2, M3 = "test_alpha.One.test_a", "test_alpha.One.test_b", "test_beta.Two.test_c"


def event(kind, method, outcome="PASS", **extra):
    row = {"event": kind, "utc": "2026-12-14T10:00:00+00:00", "method": method}
    if kind == "STOP":
        row.update(outcome=outcome, elapsed_seconds=0.1)
    row.update(extra)
    return row


def journal(rows):
    return b"".join(c.canonical(row) + b"\n" for row in rows)


class MethodJournalControls(unittest.TestCase):
    def test_exact_complete_literal_vector(self):
        raw = journal([event("START", M1), event("STOP", M1), event("START", M2), event("STOP", M2, "FAIL")])
        actual = s.inspect_journal(raw, [M1, M2], complete=True)
        self.assertEqual(actual["outcomes"], {M1: "PASS", M2: "FAIL"})

    def test_start_does_not_imply_pass(self):
        result = s.inspect_journal(journal([event("START", M1)]), [M1], complete=False)
        self.assertEqual(result["outcomes"], {})
        with self.assertRaises(ValueError):
            s.inspect_journal(journal([event("START", M1)]), [M1], complete=True)

    def test_fixture_failure_before_any_start_is_retained_as_empty_journal(self):
        self.assertEqual(s.inspect_journal(b"", [M1], complete=False)["outcomes"], {})
        with self.assertRaises(ValueError):
            s.inspect_journal(b"", [M1], complete=True)

    def test_missing_duplicate_foreign_and_boolean_duration(self):
        cases = [[event("STOP", M1)], [event("START", M1), event("START", M1)],
                 [event("START", M3)], [event("START", M1), event("STOP", M1, elapsed_seconds=True)],
                 [event("START", M1), event("STOP", M1, "INVENTED")]]
        for rows in cases:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                s.inspect_journal(journal(rows), [M1], complete=False)

    def test_module_reentry_is_not_fixture_completion(self):
        rows = [event("START", M1), event("STOP", M1), event("START", M3), event("STOP", M3),
                event("START", M2), event("STOP", M2)]
        with self.assertRaises(ValueError):
            s.inspect_journal(journal(rows), [M1, M2, M3], complete=True)

    def test_partial_tail_exclusion_and_complete_tail_refusal(self):
        raw = journal([event("START", M1), event("STOP", M1)]) + b'{"event":'
        self.assertTrue(s.inspect_journal(raw, [M1], complete=False)["tail_excluded"])
        with self.assertRaises(ValueError):
            s.inspect_journal(raw, [M1], complete=True)

    def test_whole_module_selection_rejects_split(self):
        s.module_selection([M1, M2, M3], [M1, M2], ["test_alpha"])
        with self.assertRaises(ValueError):
            s.module_selection([M1, M2, M3], [M1], ["test_alpha"])

    def test_duplicate_json_and_nonfinite_never_parse(self):
        for raw in (b'{"a":1,"a":2}', b'{"a":NaN}', b'{"a":Infinity}', b'{"a":1e999}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                c.parse(raw)


def metadata_fixture():
    ident = {"pid": 101, "start_ticks": 9000, "pid_namespace": "pid:[12345]"}
    runtime = {"python_binary": "/runtime/bin/python3.13"}
    argv = ["/venv/bin/python", "-B", "/runner.py", "worker"]
    initial = {**ident, "ppid": 80, "session": 101, "process_group": 101,
               "exe": runtime["python_binary"], "cwd": "/source", "state": "R", "argv": []}
    observed = {**initial, "argv": argv}
    terminal = {**initial, "state": "Z", "exe": None, "cwd": None}
    row = {"identity": ident, "initial": initial, "ownership": "DIRECT_POPEN_CHILD", "label": "COMMAND",
           "pidfd_opened": True, "exited": True, "pidfd_closed_after_exit": True, "reaped_returncode": 0,
           "metadata_observations_total": 3,
           "observations": [{**initial, "utc": "2026-12-14T10:00:00.01+00:00"},
                            {**observed, "utc": "2026-12-14T10:00:00.02+00:00"},
                            {**terminal, "utc": "2026-12-14T10:00:09+00:00"}]}
    receipt = {"command_process": initial, "tracked_processes": [row],
        "supervisor_process": {"pid": 80, "pid_namespace": ident["pid_namespace"]},
        "started_utc": "2026-12-14T10:00:00+00:00", "completed_utc": "2026-12-14T10:00:10+00:00"}
    return receipt, runtime, argv, "/source", "2026-12-14T10:00:02+00:00"


class ObservedMetadataControls(unittest.TestCase):
    def test_explicit_projection_preserves_raw_receipt(self):
        args = metadata_fixture()
        before = deepcopy(args[0])
        view, proof = s.observed_command_view(*args)
        self.assertEqual(args[0], before)
        self.assertEqual(view["command_process"]["argv"], args[2])
        self.assertEqual(proof["selected_observation_index"], 1)
        self.assertFalse(proof["raw_receipt_modified"])
        self.assertFalse(proof["requested_argv_substituted"])

    def altered(self, mutate):
        args = metadata_fixture()
        mutate(args[0])
        with self.assertRaises(ValueError):
            s.observed_command_view(*args)

    def test_pid_reuse(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(start_ticks=9001))

    def test_foreign_namespace(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(pid_namespace="pid:[99]"))

    def test_foreign_owner(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(ppid=79))

    def test_argv_substitution(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(argv=["/other", "worker"]))

    def test_actual_argv_after_first_test_is_not_enough(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(utc="2026-12-14T10:00:03+00:00"))

    def test_no_actual_argv(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(argv=[]))

    def test_missing_pidfd_terminal_proof(self):
        self.altered(lambda r: r["tracked_processes"][0].update(pidfd_closed_after_exit=False))

    def test_history_truncation(self):
        self.altered(lambda r: r["tracked_processes"][0].update(metadata_observations_total=100))

    def test_contradictory_later_live_metadata(self):
        def mutate(receipt):
            row = receipt["tracked_processes"][0]
            row["observations"].insert(2, {**row["observations"][1], "argv": ["/different"],
                                         "utc": "2026-12-14T10:00:04+00:00"})
            row["metadata_observations_total"] += 1
        self.altered(mutate)

    def test_runtime_substitution(self):
        self.altered(lambda r: r["tracked_processes"][0]["observations"][1].update(exe="/unrelated/python"))


class PinnedBytesControls(unittest.TestCase):
    def test_manifest_digest_content_and_symlink(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "item.json").write_bytes(b'{"status":"PASS"}')
            raw = c.canonical({"files": {"item.json": {"sha256": c.digest((root / "item.json").read_bytes()),
                                                     "bytes": (root / "item.json").stat().st_size}}})
            (root / "MANIFEST.json").write_bytes(raw)
            bundle = c.EvidenceBundle(root, c.digest(raw))
            self.assertEqual(bundle.json("item.json"), {"status": "PASS"})
            (root / "item.json").write_bytes(b'{"status":"FAIL"}')
            with self.assertRaises(ValueError):
                bundle.read("item.json")
            with self.assertRaises(ValueError):
                c.EvidenceBundle(root, "a" * 64)
            (root / "link.json").symlink_to(root / "item.json")
            with self.assertRaises(ValueError):
                c.read_regular(root / "link.json")

    def test_paths_reject_escape_and_noncanonical(self):
        for name in ("../x", "/x", "x/../y", "x//y", "x\\y", "./x", "C:x"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                c.relative_name(name)


def origin_fixture():
    research = [M1, M2, *v.method.HOSTED]
    app = ["test_app.App.test_a"]
    policy = {"test_methods": {"research": research, "application": app}}
    packets = {}
    choices = {}
    for area, ids in policy["test_methods"].items():
        packet_id = "origin_" + area
        choices[area] = {m.split(".")[0]: packet_id for m in ids}
        packets[packet_id] = {"area": area, "method_evidence": {m: {
            "local_outcome": "SKIPPED" if m in v.method.HOSTED else "PASS",
            "skip_reason": s.EXPECTED_SKIPS.get(m), "origin": "SYNTHETIC_TEST_FIXTURE_ONLY",
            "method_observation_supported": True, "complete_v2_runtime_bound": True,
            "terminal_execution_supported": True, "runtime_sha256": "b" * 64,
            "origin_freeze_sha256": "a" * 64} for m in ids}}
    hosted = {"hosted_pass_methods": sorted(v.method.HOSTED)}
    compiler = {"freeze_sha256": "a" * 64, "runtime_sha256": "b" * 64}
    return policy, packets, choices, hosted, compiler


class OriginControls(unittest.TestCase):
    def test_literal_skips_preserved_and_runtime_gate_separate(self):
        args = origin_fixture()
        result = v.reconcile_origins(*args)
        self.assertTrue(result["method_observation_complete"])
        self.assertTrue(result["complete_frozen_runtime_binding"])
        for key in v.method.HOSTED:
            self.assertEqual(result["method_evidence"]["research"][key]["local_outcome"], "SKIPPED")
        args[1]["origin_research"]["method_evidence"][M1]["complete_v2_runtime_bound"] = False
        result = v.reconcile_origins(*args)
        self.assertTrue(result["method_observation_complete"])
        self.assertFalse(result["complete_frozen_runtime_binding"])

    def test_no_fake_hosted_local_pass(self):
        args = origin_fixture()
        args[1]["origin_research"]["method_evidence"][next(iter(v.method.HOSTED))]["local_outcome"] = "PASS"
        self.assertFalse(v.reconcile_origins(*args)["method_observation_complete"])

    def test_skip_reason_is_required(self):
        args = origin_fixture()
        args[1]["origin_research"]["method_evidence"][next(iter(v.method.HOSTED))]["skip_reason"] = "other"
        self.assertFalse(v.reconcile_origins(*args)["method_observation_complete"])

    def test_hosted_pass_cannot_replace_ordinary_local_pass(self):
        args = origin_fixture()
        args[1]["origin_research"]["method_evidence"][M1]["local_outcome"] = "FAIL"
        self.assertFalse(v.reconcile_origins(*args)["method_observation_complete"])

    def test_runtime_freeze_substitution_fails_gate(self):
        args = origin_fixture()
        args[1]["origin_research"]["method_evidence"][M1]["origin_freeze_sha256"] = "b" * 64
        self.assertFalse(v.reconcile_origins(*args)["complete_frozen_runtime_binding"])

    def test_explicit_separate_verified_origins_do_not_relabel_completed_application(self):
        args = origin_fixture()
        for row in args[1]["origin_research"]["method_evidence"].values():
            row.update(origin_freeze_sha256="c" * 64, runtime_sha256="d" * 64)
        origins = {"a" * 64: {"runtime_sha256": "b" * 64}, "c" * 64: {"runtime_sha256": "d" * 64}}
        result = v.reconcile_origins(*args, frozen_origins=origins)
        self.assertTrue(result["complete_frozen_runtime_binding"])
        self.assertEqual(result["method_evidence"]["application"]["test_app.App.test_a"]["origin_freeze_sha256"], "a" * 64)
        del origins["c" * 64]
        self.assertFalse(v.reconcile_origins(*args, frozen_origins=origins)["complete_frozen_runtime_binding"])

    def test_split_module_and_cross_area_refused(self):
        args = origin_fixture()
        del args[1]["origin_research"]["method_evidence"][M2]
        with self.assertRaises(ValueError):
            v.reconcile_origins(*args)
        args = origin_fixture()
        args[1]["origin_research"]["area"] = "application"
        with self.assertRaises(ValueError):
            v.reconcile_origins(*args)

    def test_omitted_module_is_missing_not_pass(self):
        args = origin_fixture()
        del args[2]["research"]["test_alpha"]
        result = v.reconcile_origins(*args)
        self.assertFalse(result["method_observation_complete"])
        self.assertEqual(len(result["missing_methods"]), 2)

    def test_complete_runtime_boolean_must_be_boolean(self):
        args = origin_fixture()
        args[1]["origin_research"]["method_evidence"][M1]["complete_v2_runtime_bound"] = 1
        self.assertFalse(v.reconcile_origins(*args)["complete_frozen_runtime_binding"])


class MandatoryControlGates(unittest.TestCase):
    def fixture(self):
        rows = [{"id": f"I00.D{i:03}", "package": "I00", "scope": "synthetic", "requirement": "synthetic",
                 "status": "MAPPED", "actual_tests": [{"area": "research", "method": M1, "path": "test_alpha.py"}],
                 "supporting_tests": []} for i in range(186)]
        rows[1]["status"] = "PARTIAL_AUTOMATED_CONTROL_WITH_SEPARATE_REVIEW"
        policy = {"control_ids": [r["id"] for r in rows], "control_crosswalk_sha256": "f" * 64}
        matrix = {"research": {M1: {"local_outcome": "PASS", "required_observation_supported": True}}}
        return policy, matrix, rows

    def test_all_186_keep_real_kernel_and_independent_review_gates(self):
        policy, matrix, rows = self.fixture()
        result = v.control_dispositions(policy, matrix, rows=rows, kernel_ids=[rows[0]["id"]])
        self.assertEqual(len(result["rows"]), 186)
        self.assertEqual(result["rows"][0]["status"], "REAL_KERNEL_OBSERVATION_REQUIRED")
        self.assertEqual(result["rows"][1]["status"], "PARTIAL_METHODS_OBSERVED_REVIEW_REQUIRED")
        self.assertTrue(all(r["independent_acceptance"] is False for r in result["rows"]))

    def test_missing_control_and_missing_method_are_distinct(self):
        policy, matrix, rows = self.fixture()
        with self.assertRaises(ValueError):
            v.control_dispositions(policy, matrix, rows=rows[:-1], kernel_ids=[])
        result = v.control_dispositions(policy, {}, rows=rows, kernel_ids=[rows[0]["id"]])
        self.assertEqual(result["rows"][0]["status"], "REQUIRED_METHOD_OBSERVATIONS_MISSING")
        self.assertEqual(result["rows"][0]["separate_gate"], "REAL_KERNEL_OBSERVATION_REQUIRED")


class MergedIntakeGate(unittest.TestCase):
    def fixture(self):
        source = {"commit": "a" * 40, "tree": "b" * 40}
        return source, {"format": v.FORMAT, "lane": "ACTUAL_MERGED_MAIN", "source": source,
            "full_source_qualification_complete": True, "historical_case_intake_eligible": True,
            "method_observation_complete": True, "complete_frozen_runtime_binding": True,
            "release_complete": False, "authority": dict(v.AUTHORITY), "original_v2_verdict_preserved": True,
            "hosted_evidence": {"contexts": {"push": {"context": "synthetic fixture only"}}}}

    def test_rejects_pr_head_incomplete_released_and_missing_actual_push(self):
        source, fixture = self.fixture()
        for key, value in (("lane", "PR_HEAD"), ("full_source_qualification_complete", False),
                           ("complete_frozen_runtime_binding", False), ("release_complete", True),
                           ("historical_case_intake_eligible", 1), ("original_v2_verdict_preserved", False)):
            result = deepcopy(fixture)
            result[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                v.require_complete_merged(result, source)
        fixture["hosted_evidence"]["contexts"]["push"] = None
        with self.assertRaises(ValueError):
            v.require_complete_merged(fixture, source)


class CompositeLaneSelectionControls(unittest.TestCase):
    def fixture(self):
        return {"format": v.SELECTION, "repository": v.method.REPOSITORY, "lane": "PR_HEAD",
            "pull_request": 163, "head_sha": "a" * 40, "base_sha": "b" * 40,
            "synthetic_sha": "c" * 40, "source_commit": "a" * 40, "source_tree": "d" * 40,
            "pr_run": {"run_id": 55, "run_attempt": 1, "check_run_id": 66}, "push_run": None,
            "source_author_ids": ["author"], "qualification_sha256": "e" * 64,
            "local_manifest_sha256": "f" * 64, "method_sources": {},
            "method_origin_selection": {"research": {}, "application": {}}, "retained_prefix_history": None}

    def selected(self, value):
        raw = c.canonical(value)
        return v.select(raw, c.digest(raw))

    def test_explicit_head_and_actual_merge_lanes(self):
        selected = self.fixture()
        self.assertEqual(self.selected(selected)["lane"], "PR_HEAD")
        selected.update(lane="ACTUAL_MERGED_MAIN", source_commit="9" * 40,
                        push_run={"run_id": 77, "run_attempt": 1, "check_run_id": 88})
        self.assertEqual(self.selected(selected)["lane"], "ACTUAL_MERGED_MAIN")

    def test_head_or_synthetic_cannot_be_substituted_for_actual_merge(self):
        for field in ("head_sha", "synthetic_sha"):
            selected = self.fixture()
            selected.update(lane="ACTUAL_MERGED_MAIN", source_commit=selected[field],
                            push_run={"run_id": 77, "run_attempt": 1, "check_run_id": 88})
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.selected(selected)

    def test_boolean_attempt_and_foreign_repository(self):
        selected = self.fixture()
        selected["pr_run"]["run_attempt"] = True
        with self.assertRaises(ValueError):
            self.selected(selected)
        selected = self.fixture()
        selected["repository"] = "foreign/repository"
        with self.assertRaises(ValueError):
            self.selected(selected)

    def test_pr_lane_rejects_push_context_and_source_change(self):
        for changes in ({"push_run": {"run_id": 77, "run_attempt": 1, "check_run_id": 88}},
                        {"source_commit": "9" * 40}):
            selected = self.fixture()
            selected.update(changes)
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.selected(selected)

    def test_merged_lane_rejects_shared_pr_and_push_check(self):
        selected = self.fixture()
        selected.update(lane="ACTUAL_MERGED_MAIN", source_commit="9" * 40,
                        push_run={"run_id": 77, "run_attempt": 1, "check_run_id": 66})
        with self.assertRaises(ValueError):
            self.selected(selected)

    def test_unpinned_frozen_campaign_is_rejected(self):
        for kind in sorted(v.FROZEN_ORIGINS):
            selected = self.fixture()
            source = {"kind": kind, "manifest_sha256": "a" * 64,
                "manifest_name": "seal.json", "cleanup_locations": {}, "harness_sha256": "b" * 64}
            selected["method_sources"]["fresh"] = source
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                self.selected(selected)
            source.update(freeze_manifest_sha256="c" * 64, freeze_sha256="d" * 64)
            self.assertEqual(self.selected(selected)["method_sources"]["fresh"]["kind"], kind)


if __name__ == "__main__":
    unittest.main()
