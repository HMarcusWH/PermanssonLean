"""Receiver-selected, bounded manifests for read-only identity-cell lineage.

A manifest describes selection and source-column correspondence. It never names
an executable parser, Python object, expression, command, or arbitrary transform.
Hashes prove byte consistency. They do not authenticate the source or its rights.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
import re

from ..errors import AppError
from ..provenance import instant
from ..strict_json import strict_loads
from .bundle import safe_member
from .roles import validate_role

FORMAT = "Permansson.App.SourceLineage.v2"
ROW_DIGEST_PROFILE = "utf8-json-sorted-scalar-map.v1"
MAX_MANIFEST_BYTES = 1_048_576
MAX_SOURCES = 32
MAX_SELECTED_ROWS = 10_000
MAX_SOURCE_BYTES = 2_000_000
MAX_TOTAL_SOURCE_BYTES = 8_000_000
MAX_PARSED_ROWS = 10_000
MAX_COLUMNS = 128
MAX_CELL_CHARS = 4096
PARSERS = frozenset(("csv_strings.v1", "json_scalar_rows.v1"))
COLUMNS = frozenset(("record_id", "revision", "supersedes", "event_at",
                     "known_at", "value", "unit", "censoring"))
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}\Z")
_HEX = re.compile(r"[0-9a-f]{64}\Z")


def require(ok: bool, code: str, message: str) -> None:
    if not ok:
        raise AppError(code, message)


def identifier(value: object, field: str) -> str:
    require(type(value) is str and _ID.fullmatch(value) is not None,
            "LINEAGE_ID", field + " must be a bounded canonical identifier")
    return value


def digest_value(value: object, field: str) -> str:
    require(type(value) is str and _HEX.fullmatch(value) is not None,
            "LINEAGE_DIGEST", field + " must be lowercase SHA-256")
    return value


def exact_keys(obj: object, keys: set[str] | frozenset[str], field: str) -> dict:
    require(type(obj) is dict and set(obj) == keys,
            "LINEAGE_SHAPE", field + " has missing or extra fields")
    return obj


def canonical_bytes(obj: object) -> bytes:
    """Versioned JSON encoding of already validated scalar rows/manifests."""
    try:
        return json.dumps(obj, sort_keys=True, ensure_ascii=False,
                          separators=(",", ":"), allow_nan=False).encode("utf-8")
    except (ValueError, TypeError, UnicodeError, RecursionError) as exc:
        raise AppError("LINEAGE_ENCODING", "cannot encode canonical lineage data") from exc


def row_digest(row: dict) -> str:
    return sha256(canonical_bytes(row)).hexdigest()


def validate_manifest(obj: object) -> dict:
    exact_keys(obj, {"format", "transform", "selection", "sources", "rows"}, "manifest")
    require(obj["format"] == FORMAT, "LINEAGE_FORMAT", "unsupported lineage format")
    transform = exact_keys(obj["transform"], {"name", "version"}, "transform")
    require(transform["name"] == "select_identity_cells" and
            type(transform["version"]) is int and transform["version"] == 1,
            "LINEAGE_TRANSFORM", "only identity-cell selection version 1 is supported")
    selection = exact_keys(obj["selection"],
                           {"cutoff", "lane", "spec_frozen_at", "evaluation_start",
                            "duplicate_policy"}, "selection")
    instant(selection["cutoff"], "cutoff")
    require(type(selection["lane"]) is str and
            selection["lane"] in ("retrospective", "hindcast", "prospective"),
            "LINEAGE_CLOCK", "unsupported chronology lane")
    require(type(selection["duplicate_policy"]) is str and
            selection["duplicate_policy"] in ("reject", "latest_available_revision"),
            "LINEAGE_DUPLICATE", "unsupported duplicate policy")
    freeze, start = selection["spec_frozen_at"], selection["evaluation_start"]
    for field in ("spec_frozen_at", "evaluation_start"):
        if selection[field] is not None:
            instant(selection[field], field)
    if selection["lane"] == "prospective":
        require(freeze is not None and start is not None,
                "LINEAGE_FREEZE", "prospective chronology needs both declared clocks")
        require(instant(freeze, "spec_frozen_at") <= instant(start, "evaluation_start"),
                "LINEAGE_FREEZE", "specification was frozen after evaluation began")
    sources = obj["sources"]
    require(type(sources) is list and 1 <= len(sources) <= MAX_SOURCES,
            "LINEAGE_LIMIT", "bounded nonempty source list required")
    ids, members = set(), set()
    for source in sources:
        exact_keys(source, {"id", "member", "sha256", "parser", "role",
                            "rights", "columns"}, "source")
        sid = identifier(source["id"], "source id")
        require(sid not in ids, "LINEAGE_DUPLICATE", "duplicate source id")
        ids.add(sid)
        member = safe_member(source["member"])
        require(member.casefold() not in members,
                "LINEAGE_DUPLICATE", "source member selected more than once")
        members.add(member.casefold())
        digest_value(source["sha256"], "source sha256")
        require(type(source["parser"]) is str and source["parser"] in PARSERS,
                "LINEAGE_PARSER", "unsupported data parser")
        validate_role(source["role"])
        require(source["rights"] in ("REFERENCE_ONLY", "UNRESOLVED") and
                type(source["rights"]) is str,
                "LINEAGE_RIGHTS", "rights declaration cannot grant packaging authority")
        columns = exact_keys(source["columns"], COLUMNS, "column map")
        for field, column in columns.items():
            require(column is None or (type(column) is str and 0 < len(column) <= 128 and
                    all(ord(c) >= 32 and not 0xD800 <= ord(c) <= 0xDFFF for c in column)),
                    "LINEAGE_COLUMNS", "invalid source column for " + field)
        require(columns["record_id"] is not None and columns["value"] is not None,
                "LINEAGE_COLUMNS", "record_id and value need actual source columns")
        selected_columns = [c for c in columns.values() if c is not None]
        require(len(selected_columns) == len(set(selected_columns)),
                "LINEAGE_COLUMNS", "semantic fields cannot alias the same source column")
    rows = obj["rows"]
    require(type(rows) is list and 1 <= len(rows) <= MAX_SELECTED_ROWS,
            "LINEAGE_LIMIT", "bounded nonempty selected-row list required")
    seen, used = set(), set()
    for row in rows:
        exact_keys(row, {"source_id", "row_index", "row_sha256"}, "row selector")
        sid = identifier(row["source_id"], "row source id")
        require(sid in ids, "LINEAGE_SOURCE", "row refers to unknown source")
        number = row["row_index"]
        require(type(number) is int and 0 <= number < MAX_PARSED_ROWS,
                "LINEAGE_ROW", "row_index must be a bounded zero-based integer")
        require((sid, number) not in seen,
                "LINEAGE_DUPLICATE", "same source row selected twice")
        seen.add((sid, number))
        used.add(sid)
        digest_value(row["row_sha256"], "row sha256")
    require(used == ids, "LINEAGE_SOURCE", "source without selected rows")
    require(len(canonical_bytes(obj)) <= MAX_MANIFEST_BYTES,
            "LINEAGE_LIMIT", "manifest exceeds byte budget")
    return deepcopy(obj)


def parse_manifest(raw: bytes) -> dict:
    try:
        obj = strict_loads(raw, max_bytes=MAX_MANIFEST_BYTES)
    except RecursionError as exc:
        raise AppError("LINEAGE_LIMIT", "manifest nesting exceeds parser limit") from exc
    return validate_manifest(obj)
