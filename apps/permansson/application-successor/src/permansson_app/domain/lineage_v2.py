"""Bounded neutral row lineage and explicit availability; never identifies a model.

The archive and raw member identity are checked by the separate ZIP adapter.
A row digest identifies the parser's exact record (not a byte-range hash). Raw
member bytes plus parser version and one-based ordinal retain the original
source route. Missing or censored values are never silently imputed.
"""
from __future__ import annotations

import csv
from io import StringIO
import re
from ..errors import AppError
from ..federation.typed_exchange_v2 import (bounded, exact, hash_bytes, load, native_bytes, PERMANSSON,
    rational, require, text)
from .transform_manifest_v2 import FIELDS, clock, manifest_identity, validate_manifest

FORMAT = "Permansson.App.SourceLineageReceipt.v2"
MAX_MEMBER_BYTES = 1_048_576
MAX_ROWS = 1024
NULLABLE = {"event_at", "known_at", "value", "lower", "upper"}


def parsed_rows(raw, parser):
    require(type(raw) is bytes and len(raw) <= MAX_MEMBER_BYTES, "lineage member byte limit")
    if parser == "json_rows.v2":
        data = load(raw)
        bounded(data)
        require(type(data) is list and len(data) <= MAX_ROWS, "bounded JSON row array required")
        for row in data:
            exact(row, FIELDS, "JSON observation row")
            yield dict(row), dict(row)
    elif parser == "csv_utf8.v2":
        try:
            reader = csv.reader(StringIO(raw.decode("utf-8", "strict"), newline=""), strict=True)
            require(next(reader, None) == list(FIELDS), "CSV header differs from selected parser")
            for i, values in enumerate(reader, 1):
                require(i <= MAX_ROWS and len(values) == len(FIELDS), "CSV row count or width differs")
                record = dict(zip(FIELDS, values))
                yield record, {k: (None if k in NULLABLE and v == "" else v) for k, v in record.items()}
        except (UnicodeError, csv.Error) as exc:
            raise AppError("LINEAGE_PARSE_V2", "invalid selected CSV bytes") from exc
    else:
        require(False, "unsupported row parser")


def validate_row(row, manifest):
    bounded(row)
    exact(row, FIELDS, "observation row")
    text(row["row_id"], max_length=96)
    require(type(row["revision"]) is str and re.fullmatch(r"0|[1-9][0-9]{0,8}", row["revision"]), "invalid explicit revision")
    require(row["unit"] == manifest["unit"], "row changes declared unit")
    event, known = clock(row["event_at"], "event_at"), clock(row["known_at"], "known_at")
    require(event is None or known is None or event <= known, "observation known before its event")
    kind = row["missingness"]
    require(type(kind) is str and kind in ("observed", "missing", "left_censored", "right_censored", "interval_censored"), "unknown missingness")
    actual = tuple(row[k] is not None for k in ("value", "lower", "upper"))
    expected = {"observed":(True,False,False),"missing":(False,False,False),"left_censored":(False,False,True),
                "right_censored":(False,True,False),"interval_censored":(False,True,True)}[kind]
    require(actual == expected, "missingness/censoring does not match explicit values")
    for key in ("value", "lower", "upper"):
        if row[key] is not None:
            rational(row[key])
    if kind == "interval_censored":
        require(rational(row["lower"]) <= rational(row["upper"]), "reversed censoring bounds")
    return event, known


def _status(event, known, cutoff, lane):
    if known is None:
        return "UNKNOWN_KNOWN_AT"
    if cutoff is not None and known > cutoff:
        return "EXCLUDED_FUTURE_KNOWLEDGE"
    if lane != "prospective":
        return "DESCRIPTIVE_LANE_ONLY"
    if event is None:
        return "UNKNOWN_EVENT_AT"
    return "AVAILABLE_AT_DECLARED_CUTOFF"


def transform_member(manifest, raw):
    """Replay the selected transform on actual member bytes. No external I/O."""
    validate_manifest(manifest)
    require(type(raw) is bytes and len(raw) <= MAX_MEMBER_BYTES and
            hash_bytes(raw) == manifest["source"]["member_sha256"], "literal selected member bytes differ or exceed limit")
    c = manifest["chronology"]
    result = {"format":FORMAT, "manifest_sha256":manifest_identity(manifest),
              "archive_sha256":manifest["source"]["archive_sha256"], "member":manifest["source"]["member"],
              "member_sha256":hash_bytes(raw), "member_size_bytes":len(raw), "source_role":manifest["source"]["role"],
              "transform":manifest["transform"], "parser":manifest["parser"]["format"], "lane":c["lane"],
              "archive_verified_by_this_transform":False, "origin_authenticated":False, "redistribution_authorized":False,
              "scientific_claims_verified":False, "causal_alpha_P_U_identified":False,
              "empirical_exact_GR_PR_certified":False, "prospective_claim_certified":False,
              "lean_status":"NOT_EXECUTED", "rows":[]}
    if manifest["transform"] == "member-metadata.v2":
        result.update(status="HISTORICAL_METADATA_ONLY_RIGHTS_UNVERIFIED", row_count=None, availability_counts=None)
        return result
    cutoff = clock(c["cutoff"], "cutoff")
    seen, histories, counts = set(), {}, {}
    for ordinal, (parsed,row) in enumerate(parsed_rows(raw,manifest["parser"]["format"]),1):
        event, known = validate_row(row,manifest)
        key = (row["row_id"], int(row["revision"]))
        require(key not in seen,"duplicate row revision")
        seen.add(key)
        histories.setdefault(key[0],[]).append((key[1],known))
        status = _status(event,known,cutoff,c["lane"])
        counts[status] = counts.get(status,0) + 1
        result["rows"].append({"source_ordinal":ordinal, "parsed_row_sha256":hash_bytes(native_bytes(PERMANSSON, parsed)),
                               "row":dict(row), "availability":status})
    for revisions in histories.values():
        known_revisions = [known for _,known in sorted(revisions) if known is not None]
        require(all(a <= b for a,b in zip(known_revisions,known_revisions[1:])), "revision availability contradicts revision order")
    result.update(status="NEUTRAL_EVIDENCE_LINEAGE_ONLY",row_count=len(result["rows"]),availability_counts=counts)
    # Enforce the same output byte/shape budget used by detached replay.
    native_bytes(PERMANSSON,result)
    return result


def verify_transform(manifest, actual_member, receipt):
    """Consumer obtains actual member separately; deterministic replay, not an origin check."""
    derived = transform_member(manifest,actual_member)
    require(type(receipt) is dict and native_bytes(PERMANSSON,receipt) == native_bytes(PERMANSSON,derived), "lineage receipt differs from selected transform")
    return derived
