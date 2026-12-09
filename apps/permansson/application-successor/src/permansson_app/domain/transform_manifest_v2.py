"""Receiver-owned source and transform selection; no inferred scientific roles."""
from __future__ import annotations

import re

from .bundle import safe_member
from .roles import validate_role
from ..federation.typed_exchange_v2 import bounded, exact, hash_bytes, require, text
from ..identity import canonical_bytes
from ..provenance import instant
from ..versioning import sha256 as digest

FORMAT = "Permansson.App.SourceLineageManifest.v2"
FIELDS = ("row_id", "revision", "event_at", "known_at", "unit", "missingness", "value", "lower", "upper")
TRANSFORMS = {"neutral-observations.v2", "member-metadata.v2"}
LANES = {"retrospective", "hindcast", "prospective"}


def clock(value, name):
    if value is None:
        return None
    require(type(value) is str and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?(?:Z|[+-][0-9]{2}:[0-9]{2})", value),
            name + " requires an explicit ISO 8601 offset")
    return instant(value, name)


def validate_manifest(manifest):
    bounded(manifest)
    exact(manifest, ("format", "transform", "source", "parser", "unit", "chronology", "duplicate_policy"), "source lineage manifest")
    require(manifest["format"] == FORMAT and type(manifest["transform"]) is str and
            manifest["transform"] in TRANSFORMS, "unsupported transform")
    s = exact(manifest["source"], ("archive_sha256", "member", "member_sha256", "role", "scope", "rights"), "selected source")
    digest(s["archive_sha256"]); digest(s["member_sha256"]); safe_member(s["member"]); validate_role(s["role"])
    p = exact(manifest["parser"], ("format", "columns", "timezone"), "selected parser")
    c = exact(manifest["chronology"], ("lane", "frozen_spec_at", "evaluation_start", "cutoff"), "chronology")
    require(type(c["lane"]) is str and c["lane"] in LANES, "unknown chronology lane")
    frozen, start, cutoff = (clock(c[k], k) for k in ("frozen_spec_at", "evaluation_start", "cutoff"))
    if c["lane"] == "prospective":
        require(frozen is not None and start is not None and cutoff is not None and frozen <= start <= cutoff,
                "prospective lane requires ordered freeze, start and cutoff")
    elif frozen is not None and start is not None:
        require(frozen <= start, "declared freeze is after evaluation start")
    if start is not None and cutoff is not None:
        require(start <= cutoff, "cutoff precedes evaluation start")
    if manifest["transform"] == "neutral-observations.v2":
        require(s["scope"] == "neutral_synthetic" and s["rights"] == "RECEIVER_SELECTED_SYNTHETIC_FIXTURE" and
                s["role"] in ("observation", "measurement"), "row transform is restricted to neutral declared evidence")
        require(p["format"] in ("csv_utf8.v2", "json_rows.v2") and p["columns"] == list(FIELDS) and
                p["timezone"] == "explicit-offset-v1", "unsupported row parser or chronology convention")
        require(s["member"].endswith(".csv" if p["format"] == "csv_utf8.v2" else ".json"), "member and parser differ")
        text(manifest["unit"])
        require(manifest["duplicate_policy"] == "reject_duplicate_row_revision", "unsupported duplicate policy")
    else:
        require(s["scope"] == "historical_provenance" and s["rights"] in ("UNRESOLVED", "RECEIVER_CLAIMED_PERMISSION_NOT_VERIFIED"),
                "historical metadata rights boundary differs")
        require(p == {"format":"opaque_bytes.v2","columns":[],"timezone":None} and manifest["unit"] is None and
                manifest["duplicate_policy"] is None and c == {"lane":"retrospective","frozen_spec_at":None,"evaluation_start":None,"cutoff":None},
                "historical provenance may only retain artifact metadata")
    return manifest


def manifest_identity(manifest):
    validate_manifest(manifest)
    return hash_bytes(canonical_bytes({"domain": FORMAT, "manifest": manifest}))
