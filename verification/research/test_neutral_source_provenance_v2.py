"""I19: literal neutral records and ZIP provenance, not empirical identification."""
from copy import deepcopy
import csv
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.errors import AppError
from permansson_app.domain.bundle import open_bundle
from permansson_app.domain.lineage_v2 import transform_member, verify_transform
from permansson_app.domain.semantic_v2 import read_lineage, verify_lineage
from permansson_app.domain.transform_manifest_v2 import FORMAT, FIELDS, manifest_identity, validate_manifest
from permansson_app.federation.typed_exchange_v2 import hash_bytes


def row(**changes):
    return dict(row_id="r0",revision="0",event_at="2026-01-01T10:00:00Z",known_at="2026-01-01T11:00:00Z",
                unit="dimensionless",missingness="observed",value="1/3",lower=None,upper=None,**{}) | changes


def rows_bytes(rows, parser="json_rows.v2"):
    if parser == "json_rows.v2":
        return json.dumps(rows,ensure_ascii=False).encode()
    buf=StringIO(newline="")
    writer=csv.DictWriter(buf,fieldnames=FIELDS)
    writer.writeheader(); writer.writerows(rows)
    return buf.getvalue().encode()


def manifest(raw,parser="json_rows.v2",member=None):
    return {"format":FORMAT,"transform":"neutral-observations.v2",
            "source":dict(archive_sha256="a"*64,member=member or ("neutral.csv" if parser=="csv_utf8.v2" else "neutral.json"),
                          member_sha256=hash_bytes(raw),role="observation",scope="neutral_synthetic",rights="RECEIVER_SELECTED_SYNTHETIC_FIXTURE"),
            "parser":dict(format=parser,columns=list(FIELDS),timezone="explicit-offset-v1"),"unit":"dimensionless",
            "chronology":dict(lane="prospective",frozen_spec_at="2026-01-01T09:00:00Z",evaluation_start="2026-01-01T10:00:00Z",cutoff="2026-01-01T12:00:00Z"),
            "duplicate_policy":"reject_duplicate_row_revision"}


def metadata(raw):
    m=manifest(raw,member="historical.bin")
    m.update(transform="member-metadata.v2",parser=dict(format="opaque_bytes.v2",columns=[],timezone=None),unit=None,
             chronology=dict(lane="retrospective",frozen_spec_at=None,evaluation_start=None,cutoff=None),duplicate_policy=None)
    m["source"].update(role="audit",scope="historical_provenance",rights="UNRESOLVED")
    return m


def zip_fixture(path,member,raw):
    with zipfile.ZipFile(path,"w") as z:z.writestr(member,raw)
    return open_bundle(path)


class NeutralLineageTests(unittest.TestCase):
    def evaluate(self,rows,parser="json_rows.v2",**changes):
        raw=rows_bytes(rows,parser)
        m=manifest(raw,parser)|changes
        return transform_member(m,raw)

    def test_literal_event_known_cutoff_and_offsets(self):
        out=self.evaluate([row(),row(row_id="r1",known_at="2026-01-01T14:00:00+01:00"),row(row_id="r2",known_at=None),row(row_id="r3",event_at=None)])
        self.assertEqual([x["availability"] for x in out["rows"]], ["AVAILABLE_AT_DECLARED_CUTOFF","EXCLUDED_FUTURE_KNOWLEDGE","UNKNOWN_KNOWN_AT","UNKNOWN_EVENT_AT"])
        self.assertEqual([x["source_ordinal"] for x in out["rows"]],[1,2,3,4])
        self.assertEqual(out["rows"][1]["row"]["known_at"],"2026-01-01T14:00:00+01:00")
        self.assertEqual(out["availability_counts"],{x["availability"]:1 for x in out["rows"]})

    def test_ambiguous_clock_and_event_order_rejected(self):
        for r in (row(known_at="2026-01-01T11:00:00"),row(known_at="2026-01-01T11:00:00+1"),row(event_at="2026-01-01T12:00:00Z")):
            with self.subTest(r=r),self.assertRaises(AppError): self.evaluate([r])
        raw=rows_bytes([row()]);m=manifest(raw)
        for field,value in (("cutoff",None),("frozen_spec_at","2026-01-01T13:00:00Z"),("evaluation_start","2026-01-02T00:00:00Z")):
            bad=deepcopy(m);bad["chronology"][field]=value
            with self.assertRaises(AppError):transform_member(bad,raw)

    def test_duplicate_revision_and_wrong_role(self):
        with self.assertRaises(AppError): self.evaluate([row(),row(value="2")])
        raw=rows_bytes([row()]);m=manifest(raw)
        for role in ("classification","support","counterfactual","audit","identified"):
            bad=deepcopy(m);bad["source"]["role"]=role
            with self.assertRaises(AppError):transform_member(bad,raw)

    def test_revision_chronology_retains_raw_order(self):
        values=[row(revision="1",known_at="2026-01-01T14:00:00Z",value="1/2"),row()]
        got=self.evaluate(values)
        self.assertEqual([x["row"] for x in got["rows"]],values)
        self.assertEqual([x["availability"] for x in got["rows"]],["EXCLUDED_FUTURE_KNOWLEDGE","AVAILABLE_AT_DECLARED_CUTOFF"])
        with self.assertRaises(AppError):self.evaluate([row(),row(revision="1",known_at="2026-01-01T10:30:00Z")])

    def test_member_bytes_and_receipt_replay(self):
        raw=rows_bytes([row()]);m=manifest(raw);receipt=transform_member(m,raw)
        self.assertEqual(verify_transform(m,raw,receipt),receipt)
        self.assertEqual(receipt["manifest_sha256"],manifest_identity(m))
        self.assertFalse(receipt["archive_verified_by_this_transform"])
        with self.assertRaises(AppError):verify_transform(m,raw+b" ",receipt)
        for field,value in (("member_sha256","b"*64),("archive_verified_by_this_transform",True),("scientific_claims_verified",True)):
            with self.assertRaises(AppError):verify_transform(m,raw,dict(receipt,**{field:value}))

    def test_missingness_and_zero_not_interchangeable(self):
        good=[row(value="0"),row(row_id="r1",missingness="missing",value=None),row(row_id="r2",missingness="left_censored",value=None,upper="0"),row(row_id="r3",missingness="right_censored",value=None,lower="1/2"),row(row_id="r4",missingness="interval_censored",value=None,lower="-1",upper="1/3")]
        self.assertEqual([x["row"] for x in self.evaluate(good)["rows"]],good)
        for bad in (row(missingness="missing",value="0"),row(value=None),row(missingness="interval_censored",value=None,lower="1",upper="0"),row(value="2/4"),row(unit="different")):
            with self.assertRaises(AppError):self.evaluate([bad])

    def test_csv_and_json_bind_parser_and_exact_bytes(self):
        data=[row(),row(row_id="r1",value=None,missingness="missing")]
        a=self.evaluate(data);b=self.evaluate(data,"csv_utf8.v2")
        self.assertEqual([x["row"] for x in a["rows"]],[x["row"] for x in b["rows"]])
        self.assertNotEqual(a["member_sha256"],b["member_sha256"])
        self.assertNotEqual(a["rows"][1]["parsed_row_sha256"],b["rows"][1]["parsed_row_sha256"])
        raw=rows_bytes(data,"csv_utf8.v2");m=manifest(raw,"csv_utf8.v2")
        bad=raw.replace(b"row_id,revision",b"revision,row_id",1)
        m["source"]["member_sha256"]=hash_bytes(bad)
        with self.assertRaises(AppError):transform_member(m,bad)

    def test_retrospective_and_hindcast_never_promoted(self):
        raw=rows_bytes([row()]);m=manifest(raw)
        for lane in ("retrospective","hindcast"):
            m["chronology"]["lane"]=lane
            out=transform_member(m,raw)
            self.assertEqual(out["rows"][0]["availability"],"DESCRIPTIVE_LANE_ONLY")
            self.assertFalse(out["prospective_claim_certified"])

    def test_historical_metadata_only_and_rights_unverified(self):
        raw=b"opaque\x00data\xff";m=metadata(raw)
        out=transform_member(m,raw)
        self.assertEqual(out["rows"],[]);self.assertIsNone(out["row_count"])
        self.assertFalse(out["redistribution_authorized"])
        self.assertEqual(out["status"],"HISTORICAL_METADATA_ONLY_RIGHTS_UNVERIFIED")
        bad=deepcopy(m);bad["source"]["rights"]="AUTHORIZED"
        with self.assertRaises(AppError):transform_member(bad,raw)
        bad=deepcopy(m);bad["chronology"]["lane"]="prospective"
        with self.assertRaises(AppError):transform_member(bad,raw)

    def test_descriptive_evidence_no_model_identification(self):
        raw=rows_bytes([row()]);m=manifest(raw);out=transform_member(m,raw)
        for field in ("causal_alpha_P_U_identified","empirical_exact_GR_PR_certified","scientific_claims_verified","prospective_claim_certified","origin_authenticated","redistribution_authorized"):
            self.assertIs(out[field],False)
            with self.assertRaises(AppError):verify_transform(m,raw,dict(out,**{field:True}))
        self.assertEqual(out["lean_status"],"NOT_EXECUTED")
        with self.assertRaises(AppError):transform_member(dict(m,identified_model={}),raw)

    def test_real_zip_and_changed_archive(self):
        raw=rows_bytes([row()]);m=manifest(raw)
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/"neutral.zip";idx=zip_fixture(p,m["source"]["member"],raw)
            m["source"]["archive_sha256"]=idx.original_bundle_sha256
            receipt=read_lineage(idx,m)
            self.assertTrue(receipt["archive_verified_by_this_transform"])
            self.assertEqual(verify_lineage(idx,m,receipt),receipt)
            with zipfile.ZipFile(p,"a") as z:z.writestr("unselected.bin",b"changed")
            with self.assertRaises(AppError):verify_lineage(idx,m,receipt)

    def test_zip_path_role_and_scope_guard(self):
        raw=rows_bytes([row()]);m=manifest(raw)
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/"neutral.zip";idx=zip_fixture(p,m["source"]["member"],raw)
            with self.assertRaises(AppError):read_lineage(idx,m)
            m["source"]["archive_sha256"]=idx.original_bundle_sha256
            m["source"]["member"]="../neutral.json"
            with self.assertRaises(AppError):read_lineage(idx,m)
            d=Path(td)/"dir";d.mkdir();(d/"neutral.json").write_bytes(raw)
            m["source"]["member"]="neutral.json"
            with self.assertRaises(AppError):read_lineage(open_bundle(d),m)

    def test_invalid_json_shape_and_extra_columns(self):
        for raw in (b'{"row_id":"x"}',b'[{"row_id":"x","row_id":"y"}]',rows_bytes([row(extra="x")])):
            with self.assertRaises(AppError):transform_member(manifest(raw),raw)
        self.assertEqual(self.evaluate([])["row_count"],0)

if __name__ == "__main__":unittest.main()
