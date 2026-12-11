"""Independent I19 controls for exact rows, clocks, roles and evidence boundaries."""
from __future__ import annotations

from copy import deepcopy
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / "src"))
from permansson_app.domain.bundle import open_bundle
from permansson_app.domain.lineage_v2 import (
    assess_lineage, import_with_lineage, parse_table, verify_bundle_lineage,
)
from permansson_app.domain.registry import PROFILES
from permansson_app.domain.transform_manifest_v2 import parse_manifest, validate_manifest
from permansson_app.errors import AppError

FIELDS = ["record_id", "revision", "supersedes", "event_at", "known_at",
          "value", "unit", "censoring"]


def observation(**changes):
    row = {
        "record_id": "pump_a", "revision": "0", "supersedes": "",
        "event_at": "2026-01-02T09:00:00Z",
        "known_at": "2026-01-02T09:05:00Z",
        "value": "0", "unit": "litres", "censoring": "none",
    }
    row.update(changes)
    return row


def exact_hash(row):
    # Independent specification of the scalar-row encoding, not the checker helper.
    return sha256(json.dumps(row, sort_keys=True, ensure_ascii=False,
                             separators=(",", ":"), allow_nan=False).encode()).hexdigest()


def case(rows=None, *, parser="csv_strings.v1", member="readings.csv"):
    rows = [observation()] if rows is None else rows
    if parser == "csv_strings.v1":
        stream = StringIO(newline="")
        writer = csv.DictWriter(stream, FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
        raw = stream.getvalue().encode()
    else:
        raw = json.dumps(rows, separators=(",", ":"), ensure_ascii=False).encode()
    manifest = {
        "format": "Permansson.App.SourceLineage.v2",
        "transform": {"name": "select_identity_cells", "version": 1},
        "selection": {
            "cutoff": "2026-01-31T23:59:59Z", "lane": "retrospective",
            "spec_frozen_at": None, "evaluation_start": None,
            "duplicate_policy": "reject",
        },
        "sources": [{
            "id": "meters", "member": member, "sha256": sha256(raw).hexdigest(),
            "parser": parser, "role": "measurement", "rights": "REFERENCE_ONLY",
            "columns": {field: field for field in FIELDS},
        }],
        "rows": [{"source_id": "meters", "row_index": i, "row_sha256": exact_hash(row)}
                 for i, row in enumerate(rows)],
    }
    return manifest, {"meters": raw}


def check(manifest, sources):
    return assess_lineage(manifest, sources, expected_roles={"meters": "measurement"})


class DomainLineageV2Tests(unittest.TestCase):
    def test_exact_zero_missing_and_censoring_are_distinct(self):
        manifest, sources = case([
            observation(), observation(record_id="pump_b", value="", censoring="unknown"),
            observation(record_id="pump_c", value="10", censoring="left"),
        ])
        result = check(manifest, sources)
        rows = result["records"]
        self.assertEqual([r["value"] for r in rows], ["0", "", "10"])
        self.assertEqual([r["value_missing"] for r in rows], [False, True, False])
        self.assertEqual([r["censoring"] for r in rows], ["none", "unknown", "left"])
        self.assertEqual(result["scope"], "SELECTED_ROWS_ONLY")
        self.assertEqual(result["selected_records"], 3)
        self.assertFalse(any(result["authority"].values()))

    def test_future_and_unresolved_known_at_never_selected(self):
        manifest, sources = case([
            observation(known_at="2026-02-01T00:00:00Z"),
            observation(record_id="pump_b", known_at=""),
        ])
        result = check(manifest, sources)
        self.assertEqual(result["selected_records"], 0)
        self.assertEqual([r["eligibility"] for r in result["records"]],
                         ["EXCLUDED_FUTURE_KNOWLEDGE", "UNRESOLVED_KNOWN_AT"])
        self.assertFalse(result["prospective_chronology_consistent"])

    def test_timezone_is_explicit_and_offsets_compare_as_instants(self):
        manifest, sources = case([observation(known_at="2026-02-01T00:30:00+01:00")])
        self.assertEqual(check(manifest, sources)["selected_records"], 1)
        manifest, sources = case([observation(known_at="2026-01-02T09:05:00")])
        with self.assertRaises(AppError):
            check(manifest, sources)

    def test_future_revision_does_not_replace_available_revision(self):
        manifest, sources = case([
            observation(),
            observation(revision="1", supersedes="0", known_at="2026-02-01T00:00:00Z", value="12"),
        ])
        manifest["selection"]["duplicate_policy"] = "latest_available_revision"
        result = check(manifest, sources)
        self.assertEqual([r["revision"] for r in result["records"] if r["selected"]], [0])
        manifest["selection"]["cutoff"] = "2026-02-02T00:00:00Z"
        result = check(manifest, sources)
        self.assertEqual([r["revision"] for r in result["records"] if r["selected"]], [1])
        self.assertEqual(result["records"][0]["eligibility"], "SUPERSEDED_AVAILABLE_REVISION")

    def test_unknown_predecessor_cannot_become_known_by_revision(self):
        manifest, sources = case([
            observation(known_at=""),
            observation(revision="1", supersedes="0", value="12"),
        ])
        manifest["selection"]["duplicate_policy"] = "latest_available_revision"
        result = check(manifest, sources)
        self.assertEqual(result["selected_records"], 0)
        self.assertEqual(result["records"][1]["eligibility"], "UNRESOLVED_PREDECESSOR_KNOWLEDGE")

    def test_duplicate_rows_and_record_versions_fail(self):
        manifest, sources = case()
        manifest["rows"].append(deepcopy(manifest["rows"][0]))
        with self.assertRaises(AppError):
            check(manifest, sources)
        manifest, sources = case([observation(), observation(value="99")])
        with self.assertRaises(AppError):
            check(manifest, sources)

    def test_missing_backward_and_relabelled_revisions_fail(self):
        for rows in (
            [observation(revision="1", supersedes="0")],
            [observation(), observation(revision="1", supersedes="1")],
            [observation(), observation(revision="1", supersedes="0",
                                       known_at="2026-01-01T00:00:00Z")],
        ):
            manifest, sources = case(rows)
            manifest["selection"]["duplicate_policy"] = "latest_available_revision"
            with self.subTest(rows=rows), self.assertRaises(AppError):
                check(manifest, sources)

    def test_revisions_require_explicit_duplicate_policy(self):
        manifest, sources = case([observation(), observation(revision="1", supersedes="0")])
        with self.assertRaises(AppError):
            check(manifest, sources)

    def test_branching_revisions_do_not_invent_a_single_latest_chain(self):
        manifest, sources = case([
            observation(),
            observation(revision="1", supersedes="0", value="10"),
            observation(revision="2", supersedes="0", value="20"),
        ])
        manifest["selection"]["duplicate_policy"] = "latest_available_revision"
        with self.assertRaises(AppError) as rejected:
            check(manifest, sources)
        self.assertEqual(rejected.exception.code, "LINEAGE_REVISION")

    def test_source_and_full_row_digests_are_separate(self):
        manifest, sources = case()
        with self.assertRaises(AppError):
            check(manifest, {"meters": sources["meters"].replace(b"litres", b"minutes")})
        changed = deepcopy(manifest)
        changed["rows"][0]["row_sha256"] = "0" * 64
        with self.assertRaises(AppError):
            check(changed, sources)
        changed = deepcopy(manifest)
        changed["rows"][0]["known_at"] = "2000-01-01T00:00:00Z"
        with self.assertRaises(AppError):
            check(changed, sources)

    def test_receiver_roles_are_mandatory_and_exact(self):
        manifest, sources = case()
        for roles in ({}, {"meters": "support"}, {"meters": "measurement", "extra": "source"}):
            with self.subTest(roles=roles), self.assertRaises(AppError):
                assess_lineage(manifest, sources, expected_roles=roles)
        manifest["sources"][0]["role"] = "support"
        with self.assertRaises(AppError):
            check(manifest, sources)

    def test_prospective_lane_requires_prior_freeze_and_actual_event_scope(self):
        manifest, sources = case()
        manifest["selection"].update(lane="prospective",
                                     spec_frozen_at="2025-12-30T00:00:00Z",
                                     evaluation_start="2026-01-01T00:00:00Z")
        result = check(manifest, sources)
        self.assertTrue(result["prospective_chronology_consistent"])
        self.assertFalse(result["authority"]["prospective_design_authenticated"])
        for changes in (
            {"spec_frozen_at": None},
            {"spec_frozen_at": "2026-01-02T00:00:00Z"},
            {"evaluation_start": "2026-01-03T00:00:00Z"},
        ):
            changed = deepcopy(manifest)
            changed["selection"].update(changes)
            with self.subTest(changes=changes), self.assertRaises(AppError):
                check(changed, sources)

    def test_unknown_units_and_censoring_remain_unresolved(self):
        manifest, sources = case()
        manifest["sources"][0]["columns"]["unit"] = None
        manifest["sources"][0]["columns"]["censoring"] = None
        result = check(manifest, sources)
        self.assertIsNone(result["records"][0]["unit"])
        self.assertEqual(result["records"][0]["censoring"], "unknown")
        self.assertEqual(result["unresolved"][0]["fields"], ["unit", "censoring"])

    def test_no_code_transform_or_parser_from_manifest(self):
        manifest, sources = case()
        for field, value in (("transform", {"name": "__import__('os')", "version": 1}),
                             ("format", "identified-model")):
            changed = deepcopy(manifest)
            changed[field] = value
            with self.subTest(field=field), self.assertRaises(AppError):
                check(changed, sources)
        changed = deepcopy(manifest)
        changed["sources"][0]["parser"] = "python"
        with self.assertRaises(AppError):
            check(changed, sources)
        changed = deepcopy(manifest)
        changed["sources"][0]["member"] = "../script.py"
        with self.assertRaises(AppError):
            check(changed, sources)

    def test_json_scalar_types_and_duplicate_keys(self):
        row = observation(revision=0, supersedes=None, value=0)
        manifest, sources = case([row], parser="json_scalar_rows.v1", member="readings.json")
        result = check(manifest, sources)
        self.assertEqual(result["records"][0]["value"], 0)
        self.assertFalse(result["records"][0]["value_missing"])
        for raw in (b'[{"value":1,"value":2}]', b'[{"value":0.5}]',
                    b'[{"value":NaN}]', b'[{"value":{"nested":1}}]'):
            with self.subTest(raw=raw), self.assertRaises(AppError):
                parse_table(raw, "json_scalar_rows.v1")
        manifest, sources = case([observation(revision=False)],
                                 parser="json_scalar_rows.v1", member="readings.json")
        with self.assertRaises(AppError):
            check(manifest, sources)

    def test_csv_shape_and_aggregate_input_bounds(self):
        for raw in (b"a,a\n1,2\n", b"a,b\n1\n", b"a\n\xff\n"):
            with self.subTest(raw=raw), self.assertRaises(AppError):
                parse_table(raw, "csv_strings.v1")
        with self.assertRaises(AppError):
            parse_table(b"x" * 2_000_001, "csv_strings.v1")
        manifest, sources = case()
        for index in (True, -1, 10_000):
            changed = deepcopy(manifest)
            changed["rows"][0]["row_index"] = index
            with self.subTest(index=index), self.assertRaises(AppError):
                check(changed, sources)

    def test_manifest_strict_json_and_exact_transform_version(self):
        manifest, _ = case()
        self.assertEqual(parse_manifest(json.dumps(manifest).encode()), manifest)
        with self.assertRaises(AppError):
            parse_manifest(b'{"format":"one","format":"two"}')
        manifest["transform"]["version"] = True
        with self.assertRaises(AppError):
            validate_manifest(manifest)

    def test_bundle_rechecks_selected_bytes_and_never_executes_members(self):
        manifest, sources = case()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "readings.csv").write_bytes(sources["meters"])
            (root / "do_not_run.py").write_text("raise RuntimeError('must never execute')\n")
            index = open_bundle(root)
            result = verify_bundle_lineage(index, manifest, expected_roles={"meters": "measurement"})
            self.assertEqual(result["selected_records"], 1)
            (root / "readings.csv").write_bytes(b"changed")
            with self.assertRaises(AppError):
                verify_bundle_lineage(index, manifest, expected_roles={"meters": "measurement"})

    def test_all_six_existing_importers_remain_evidence_only(self):
        self.assertEqual(len(PROFILES), 6)
        for profile in PROFILES.values():
            with self.subTest(profile=profile.name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                selected_member = next(p for p in profile.required_suffixes if p.endswith(".csv"))
                manifest, sources = case(member=selected_member)
                for name in profile.required_suffixes:
                    path = root / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(sources["meters"] if name == selected_member else
                                     b"{}\n" if name.endswith(".json") else b"label\nsynthetic\n")
                index = open_bundle(root)
                result = import_with_lineage(index, profile, manifest,
                                             expected_roles={"meters": "measurement"})
                self.assertEqual(result["legacy_import"]["missing_required"], [])
                self.assertFalse(result["causal_alpha_P_U_identified"])
                self.assertFalse(result["scientific_claims_verified"])
                self.assertEqual(result["legacy_import"]["lean_status"], "NOT_EXECUTED")
                self.assertFalse(any(result["lineage"]["authority"].values()))


if __name__ == "__main__":
    unittest.main()
