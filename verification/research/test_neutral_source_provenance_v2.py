"""Neutral multi-source I19 lineage integration and bounded-intake controls."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.domain.lineage_v2 import assess_lineage
from permansson_app.errors import AppError


def fixture():
    rows = [
        {"id": "meter_a", "value": "0", "unit": "litres",
         "event": "2026-01-02T00:00:00Z", "known": "2026-01-02T00:01:00Z"},
        {"id": "meter_b", "value": None, "unit": "litres",
         "event": "2026-01-02T00:00:00Z", "known": "2026-01-02T00:01:00Z"},
        {"id": "meter_c", "value": "på", "unit": "state",
         "event": "2026-01-02T00:00:00Z", "known": "2026-01-02T00:01:00Z"},
    ]
    raw = json.dumps(rows, ensure_ascii=False).encode()
    manifest = {
        "format": "Permansson.App.SourceLineage.v2",
        "transform": {"name": "select_identity_cells", "version": 1},
        "selection": {"cutoff": "2026-01-03T00:00:00Z", "lane": "retrospective",
                      "spec_frozen_at": None, "evaluation_start": None,
                      "duplicate_policy": "reject"},
        "sources": [{
            "id": "meters", "member": "readings.json", "sha256": sha256(raw).hexdigest(),
            "parser": "json_scalar_rows.v1", "role": "measurement", "rights": "UNRESOLVED",
            "columns": {"record_id": "id", "value": "value", "unit": "unit",
                        "event_at": "event", "known_at": "known", "revision": None,
                        "supersedes": None, "censoring": None},
        }],
        "rows": [{
            "source_id": "meters", "row_index": 2,
            "row_sha256": sha256(json.dumps(rows[2], sort_keys=True, ensure_ascii=False,
                                           separators=(",", ":")).encode()).hexdigest(),
        }],
    }
    return manifest, {"meters": raw}


class NeutralSourceProvenanceV2Tests(unittest.TestCase):
    def test_selected_slice_and_unresolved_rights_remain_explicit(self):
        manifest, sources = fixture()
        result = assess_lineage(manifest, sources, expected_roles={"meters": "measurement"})
        self.assertEqual(result["scope"], "SELECTED_ROWS_ONLY")
        self.assertEqual(result["source_scope"][0]["parsed_rows"], 3)
        self.assertEqual(result["source_scope"][0]["selected_row_references"], 1)
        self.assertEqual(result["records"][0]["value"], "på")
        self.assertEqual(result["source_scope"][0]["rights_declaration"], "UNRESOLVED")
        self.assertFalse(any(result["authority"].values()))

    def test_cross_source_substitution_fails_literal_row_binding(self):
        manifest, sources = fixture()
        second = deepcopy(manifest["sources"][0])
        second.update(id="other", member="other.json")
        raw = sources["meters"].replace(b'"litres"', b'"minutes"')
        second["sha256"] = sha256(raw).hexdigest()
        manifest["sources"].append(second)
        bad = deepcopy(manifest["rows"][0])
        bad.update(source_id="other", row_index=0)
        manifest["rows"].append(bad)
        sources["other"] = raw
        with self.assertRaises(AppError) as rejected:
            assess_lineage(manifest, sources,
                           expected_roles={"meters": "measurement", "other": "measurement"})
        self.assertEqual(rejected.exception.code, "LINEAGE_DIGEST")

    def test_total_byte_limit_precedes_any_table_parse(self):
        manifest, _ = fixture()
        template = manifest["sources"][0]
        manifest["sources"], manifest["rows"] = [], []
        sources, roles = {}, {}
        raw = b" " * 2_000_000
        for i in range(5):
            sid = "source_" + str(i)
            source = deepcopy(template)
            source.update(id=sid, member=sid + ".json", sha256=sha256(raw).hexdigest())
            manifest["sources"].append(source)
            manifest["rows"].append({"source_id": sid, "row_index": 0, "row_sha256": "0" * 64})
            sources[sid], roles[sid] = raw, "measurement"
        with self.assertRaises(AppError) as rejected:
            assess_lineage(manifest, sources, expected_roles=roles)
        self.assertEqual(rejected.exception.code, "LINEAGE_LIMIT")


if __name__ == "__main__":
    unittest.main()
