"""Schema checks on the application dependency lane; runtime is stricter."""
import json
from pathlib import Path
import sys
import unittest
from jsonschema import Draft202012Validator, ValidationError

APP=Path(__file__).resolve().parents[1]/"src"
sys.path.insert(0,str(APP))
from permansson_app.domain.transform_manifest_v2 import FORMAT, FIELDS, validate_manifest
from permansson_app.errors import AppError


class LineageSchemaTests(unittest.TestCase):
    def test_schema_modes_and_runtime_chronology(self):
        schema=json.loads((APP/"permansson_app/data/schemas/source_lineage.v2.schema.json").read_text())
        Draft202012Validator.check_schema(schema);v=Draft202012Validator(schema)
        m=dict(format=FORMAT,transform="neutral-observations.v2",source=dict(archive_sha256="a"*64,member="neutral.json",member_sha256="b"*64,role="observation",scope="neutral_synthetic",rights="RECEIVER_SELECTED_SYNTHETIC_FIXTURE"),parser=dict(format="json_rows.v2",columns=list(FIELDS),timezone="explicit-offset-v1"),unit="unit",chronology=dict(lane="prospective",frozen_spec_at="2026-01-01T09:00:00Z",evaluation_start="2026-01-01T10:00:00Z",cutoff="2026-01-01T12:00:00Z"),duplicate_policy="reject_duplicate_row_revision")
        v.validate(m);validate_manifest(m)
        with self.assertRaises(ValidationError):v.validate(dict(m,scientific_claims_verified=True))
        bad=dict(m,chronology=dict(m["chronology"],cutoff="2026-01-01T08:00:00Z"))
        v.validate(bad)
        with self.assertRaises(AppError):validate_manifest(bad)
        h=dict(m,transform="member-metadata.v2",source=dict(m["source"],scope="historical_provenance",rights="UNRESOLVED",role="audit"),parser=dict(format="opaque_bytes.v2",columns=[],timezone=None),unit=None,chronology=dict(lane="retrospective",frozen_spec_at=None,evaluation_start=None,cutoff=None),duplicate_policy=None)
        v.validate(h);validate_manifest(h)
        with self.assertRaises(ValidationError):v.validate(dict(h,unit="unit"))
