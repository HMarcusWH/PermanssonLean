"""Read-only, byte-bound lineage for selected neutral evidence rows.

Only a registered identity-cell projection runs. Source timestamps, revisions,
units and censoring are read from explicitly mapped source columns. Caller
metadata never replaces those cells. No causal kernel, estimate or policy is
constructed and no source program is executed.
"""
from __future__ import annotations

from collections import defaultdict
import csv
from hashlib import sha256
from io import StringIO
import re

from ..errors import AppError
from ..provenance import instant
from ..strict_json import strict_loads
from .bundle import BundleIndex, read_member
from .importer import import_domain
from .roles import validate_role
from .transform_manifest_v2 import (
    MAX_CELL_CHARS, MAX_COLUMNS, MAX_PARSED_ROWS, MAX_SOURCE_BYTES,
    MAX_TOTAL_SOURCE_BYTES, ROW_DIGEST_PROFILE, canonical_bytes, identifier, require, row_digest,
    validate_manifest,
)

RESULT_FORMAT = "Permansson.App.SourceLineageAssessment.v2"
_REVISION = re.compile(r"(?:0|[1-9][0-9]{0,8})\Z")
_CENSORING = frozenset(("none", "left", "right", "interval", "unknown"))


def _scalar(value: object) -> bool:
    if value is None or type(value) is bool:
        return True
    if type(value) is int:
        return value.bit_length() <= 256
    return (type(value) is str and len(value) <= MAX_CELL_CHARS and
            not any(0xD800 <= ord(c) <= 0xDFFF for c in value))


def parse_table(raw: bytes, parser: str) -> list[dict]:
    require(type(raw) is bytes and len(raw) <= MAX_SOURCE_BYTES,
            "LINEAGE_LIMIT", "source must be bounded bytes")
    if parser == "csv_strings.v1":
        try:
            reader = csv.reader(StringIO(raw.decode("utf-8-sig"), newline=""), strict=True)
            header = next(reader, None)
            require(header is not None and 1 <= len(header) <= MAX_COLUMNS and
                    len(set(header)) == len(header) and all(
                        type(c) is str and 0 < len(c) <= 128 and
                        all(ord(x) >= 32 for x in c) for c in header),
                    "LINEAGE_COLUMNS", "invalid or duplicate CSV columns")
            rows = []
            for cells in reader:
                require(len(rows) < MAX_PARSED_ROWS,
                        "LINEAGE_LIMIT", "too many parsed rows")
                require(len(cells) == len(header), "LINEAGE_ROW", "ragged CSV row")
                require(all(_scalar(c) for c in cells),
                        "LINEAGE_CELL", "CSV cell exceeds the supported bound")
                rows.append(dict(zip(header, cells)))
            return rows
        except (UnicodeError, csv.Error) as exc:
            raise AppError("LINEAGE_PARSE", "invalid UTF-8 CSV source") from exc
    require(parser == "json_scalar_rows.v1", "LINEAGE_PARSER", "unsupported data parser")
    try:
        rows = strict_loads(raw, max_bytes=MAX_SOURCE_BYTES)
    except RecursionError as exc:
        raise AppError("LINEAGE_LIMIT", "source nesting exceeds parser limit") from exc
    require(type(rows) is list and len(rows) <= MAX_PARSED_ROWS,
            "LINEAGE_ROW", "JSON source must be a bounded row array")
    for row in rows:
        require(type(row) is dict and 1 <= len(row) <= MAX_COLUMNS and all(
                    type(c) is str and 0 < len(c) <= 128 and
                    all(ord(x) >= 32 for x in c) for c in row),
                "LINEAGE_COLUMNS", "JSON row must have bounded named columns")
        require(all(_scalar(v) for v in row.values()),
                "LINEAGE_CELL", "JSON cells must be bounded scalars without floats")
    return rows


def _empty(value: object) -> bool:
    return value is None or (type(value) is str and value == "")


def _revision(value: object, field: str) -> int:
    if type(value) is int:
        require(0 <= value <= 999_999_999, "LINEAGE_REVISION", "invalid " + field)
        return value
    require(type(value) is str and _REVISION.fullmatch(value) is not None,
            "LINEAGE_REVISION", field + " must be a canonical nonnegative integer")
    return int(value)


def _cell(row: dict, columns: dict, field: str):
    column = columns[field]
    if column is None:
        return None
    require(column in row, "LINEAGE_COLUMNS", "mapped column absent: " + column)
    return row[column]


def _clock(value: object, field: str) -> str | None:
    if _empty(value):
        return None
    require(type(value) is str, "LINEAGE_CLOCK", field + " must be source text")
    instant(value, field)
    return value


def _record(source: dict, selector: dict, row: dict, cutoff, selection: dict) -> dict:
    columns = source["columns"]
    record_id = identifier(_cell(row, columns, "record_id"), "source record_id")
    revision = (0 if columns["revision"] is None else
                _revision(_cell(row, columns, "revision"), "revision"))
    parent_value = _cell(row, columns, "supersedes")
    supersedes = None if _empty(parent_value) else _revision(parent_value, "supersedes")
    require((revision == 0 and supersedes is None) or
            (revision > 0 and supersedes is not None and supersedes < revision),
            "LINEAGE_REVISION", "revision needs an earlier explicit predecessor")
    event = _clock(_cell(row, columns, "event_at"), "event_at")
    known = _clock(_cell(row, columns, "known_at"), "known_at")
    value = _cell(row, columns, "value")
    unit_value = _cell(row, columns, "unit")
    unit = None if _empty(unit_value) else unit_value
    require(unit is None or (type(unit) is str and 0 < len(unit) <= 160 and
                            all(ord(c) >= 32 for c in unit)),
            "LINEAGE_UNIT", "unit must be explicit bounded source text")
    censor_value = _cell(row, columns, "censoring")
    censoring = "unknown" if _empty(censor_value) else censor_value
    require(type(censoring) is str and censoring in _CENSORING,
            "LINEAGE_CENSORING", "unsupported explicit censoring label")
    if selection["lane"] == "prospective" and event is not None:
        require(instant(event, "event_at") >= instant(
                    selection["evaluation_start"], "evaluation_start"),
                "LINEAGE_FREEZE", "historical event cannot be relabelled prospective")
    eligibility = "AVAILABLE"
    if known is None:
        eligibility = "UNRESOLVED_KNOWN_AT"
    elif instant(known, "known_at") > cutoff:
        eligibility = "EXCLUDED_FUTURE_KNOWLEDGE"
    return {
        "source_id": source["id"], "member": source["member"],
        "source_sha256": source["sha256"],
        "row_index": selector["row_index"], "row_sha256": selector["row_sha256"],
        "record_id": record_id, "revision": revision, "supersedes": supersedes,
        "revision_declared": columns["revision"] is not None,
        "event_at": event, "known_at": known,
        "value": value, "value_missing": _empty(value), "unit": unit,
        "censoring": censoring, "role": source["role"],
        "eligibility": eligibility, "selected": False,
    }


def assess_lineage(manifest: object, source_bytes: dict, *, expected_roles: dict) -> dict:
    """Check selected rows against independently chosen source-role expectations.

    The role expectation is receiver input, never a field that the manifest
    author can self-approve. Even a consistent result authenticates no origin,
    clock, rights statement, prospective registration or scientific conclusion.
    """
    parsed = validate_manifest(manifest)
    sources = {source["id"]: source for source in parsed["sources"]}
    require(type(source_bytes) is dict and set(source_bytes) == set(sources),
            "LINEAGE_SOURCE", "exact selected source-byte mapping required")
    require(type(expected_roles) is dict and set(expected_roles) == set(sources),
            "LINEAGE_ROLE", "receiver must select every source role")
    for sid, source in sources.items():
        validate_role(expected_roles[sid])
        require(source["role"] == expected_roles[sid],
                "LINEAGE_ROLE", "source role differs from receiver expectation")
    total_bytes = sum(len(raw) for raw in source_bytes.values() if type(raw) is bytes)
    require(all(type(raw) is bytes for raw in source_bytes.values()) and
            total_bytes <= MAX_TOTAL_SOURCE_BYTES,
            "LINEAGE_LIMIT", "aggregate source byte budget exceeded")
    tables, parsed_count = {}, 0
    for sid, source in sources.items():
        raw = source_bytes[sid]
        require(sha256(raw).hexdigest() == source["sha256"],
                "LINEAGE_DIGEST", "source bytes differ from selected digest")
        rows = parse_table(raw, source["parser"])
        parsed_count += len(rows)
        require(parsed_count <= MAX_PARSED_ROWS,
                "LINEAGE_LIMIT", "aggregate parsed-row budget exceeded")
        tables[sid] = rows
    selection = parsed["selection"]
    cutoff = instant(selection["cutoff"], "cutoff")
    records, versions, groups = [], {}, defaultdict(list)
    for selector in parsed["rows"]:
        sid, number = selector["source_id"], selector["row_index"]
        require(number < len(tables[sid]), "LINEAGE_ROW", "selected row does not exist")
        row = tables[sid][number]
        require(row_digest(row) == selector["row_sha256"],
                "LINEAGE_DIGEST", "selected row bytes or parser interpretation changed")
        record = _record(sources[sid], selector, row, cutoff, selection)
        key = (sid, record["record_id"], record["revision"])
        require(key not in versions, "LINEAGE_DUPLICATE",
                "duplicate record revision under different source rows")
        versions[key] = record
        groups[(sid, record["record_id"])].append(record)
        records.append(record)
    for record in sorted(records, key=lambda r: r["revision"]):
        if record["supersedes"] is None:
            continue
        key = (record["source_id"], record["record_id"], record["supersedes"])
        require(key in versions, "LINEAGE_REVISION",
                "revision predecessor is missing from selected evidence")
        parent = versions[key]
        if parent["known_at"] is not None and record["known_at"] is not None:
            require(instant(parent["known_at"], "parent known_at") <=
                    instant(record["known_at"], "known_at"),
                    "LINEAGE_REVISION", "revision was known before its predecessor")
        if record["eligibility"] == "AVAILABLE" and parent["eligibility"] != "AVAILABLE":
            record["eligibility"] = "UNRESOLVED_PREDECESSOR_KNOWLEDGE"
    for group in groups.values():
        ordered = sorted(group, key=lambda r: r["revision"])
        require(all(child["supersedes"] == parent["revision"]
                    for parent, child in zip(ordered, ordered[1:])),
                "LINEAGE_REVISION", "branching revisions do not define a single latest chain")
        require(selection["duplicate_policy"] != "reject" or len(group) == 1,
                "LINEAGE_DUPLICATE", "multiple revisions require an explicit selection policy")
        eligible = [r for r in group if r["eligibility"] == "AVAILABLE"]
        if eligible:
            selected = max(eligible, key=lambda r: r["revision"])
            selected["selected"] = True
            for record in eligible:
                if record is not selected:
                    record["eligibility"] = "SUPERSEDED_AVAILABLE_REVISION"
    unresolved = []
    for record in records:
        fields = [field for field in ("event_at", "known_at", "unit")
                  if record[field] is None]
        if record["censoring"] == "unknown":
            fields.append("censoring")
        if fields:
            unresolved.append({"source_id": record["source_id"],
                               "record_id": record["record_id"],
                               "revision": record["revision"], "fields": fields})
    selected = [r for r in records if r["selected"]]
    report = {
        "format": RESULT_FORMAT,
        "status": "CONSISTENT_EVIDENCE_ONLY_NOT_CAUSALLY_IDENTIFIED",
        "scope": "SELECTED_ROWS_ONLY",
        "manifest_sha256": sha256(canonical_bytes(parsed)).hexdigest(),
        "receiver_roles_sha256": sha256(canonical_bytes(expected_roles)).hexdigest(),
        "row_digest_profile": ROW_DIGEST_PROFILE,
        "transform": parsed["transform"], "selection": selection,
        "source_scope": [
            {"id": sid, "member": source["member"], "sha256": source["sha256"],
             "parser": source["parser"], "role": source["role"],
             "rights_declaration": source["rights"],
             "parsed_rows": len(tables[sid]),
             "selected_row_references": sum(r["source_id"] == sid for r in records)}
            for sid, source in sources.items()
        ],
        "records": records, "selected_records": len(selected),
        "unresolved": unresolved,
        "prospective_chronology_consistent": (
            selection["lane"] == "prospective" and bool(selected) and
            all(r["event_at"] is not None and r["known_at"] is not None for r in selected)
        ),
        "authority": {
            "origin_authenticated": False, "source_clocks_authenticated": False,
            "prospective_design_authenticated": False, "packaging_authorized": False,
            "causal_alpha_P_U_identified": False,
            "empirical_exact_GR_PR_certified": False,
            "scientific_claims_verified": False, "kernel_checked_proof": False,
            "independent_acceptance": False, "release_authorized": False,
        },
    }
    return report


def verify_bundle_lineage(index: BundleIndex, manifest: object, *, expected_roles: dict) -> dict:
    """Read only members already accepted by the bounded evidence-bundle reader."""
    require(type(index) is BundleIndex, "LINEAGE_SOURCE", "indexed evidence bundle required")
    parsed = validate_manifest(manifest)
    members = [source["member"] for source in parsed["sources"]]
    require(all(member in index.sizes and type(index.sizes[member]) is int and
                0 <= index.sizes[member] <= MAX_SOURCE_BYTES for member in members),
            "LINEAGE_LIMIT", "indexed selected member exceeds parser budget")
    require(sum(index.sizes[member] for member in members) <= MAX_TOTAL_SOURCE_BYTES,
            "LINEAGE_LIMIT", "indexed selected members exceed aggregate byte budget")
    raw = {source["id"]: read_member(index, source["member"])
           for source in parsed["sources"]}
    report = assess_lineage(parsed, raw, expected_roles=expected_roles)
    report["bundle_sha256"] = index.original_bundle_sha256
    report["bundle_kind"] = "zip" if index.is_zip else "directory"
    return report


def import_with_lineage(index: BundleIndex, profile, manifest: object,
                        *, expected_roles: dict) -> dict:
    """Compose the six existing read-only importers with selected row lineage.

    Legacy adapter results and inferred artifact roles stay separate. This does
    not make an incomplete companion complete or infer transition probabilities.
    """
    parsed = validate_manifest(manifest)
    legacy = import_domain(index, profile,
                           cutoff=instant(parsed["selection"]["cutoff"], "cutoff"))
    selected = set(legacy.selected_artifacts)
    require(all(source["member"] in selected for source in parsed["sources"]),
            "LINEAGE_SOURCE", "lineage member is outside this adapter's selected artifacts")
    return {
        "format": "Permansson.App.DomainImportWithLineage.v2",
        "legacy_import": legacy.to_dict(),
        "lineage": verify_bundle_lineage(index, parsed, expected_roles=expected_roles),
        "causal_alpha_P_U_identified": False,
        "empirical_exact_GR_PR_certified": False,
        "scientific_claims_verified": False,
        "release_authorized": False,
    }
