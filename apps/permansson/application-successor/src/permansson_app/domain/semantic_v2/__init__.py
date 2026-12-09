"""Read-only ZIP-backed neutral lineage; historical sources stay metadata only."""
from __future__ import annotations

from ..bundle import BundleIndex, open_bundle, read_member
from ..lineage_v2 import transform_member
from ..transform_manifest_v2 import validate_manifest
from ...federation.typed_exchange_v2 import native_bytes, PERMANSSON, require


def read_lineage(index, manifest):
    validate_manifest(manifest)
    source = manifest["source"]
    require(type(index) is BundleIndex and index.is_zip and index.original_bundle_sha256 == source["archive_sha256"],
            "selected profile requires the exact indexed ZIP archive")
    require(index.sha256_by_member.get(source["member"]) == source["member_sha256"], "selected member identity differs")
    # Reopen through the existing safe archive indexer. No executable member is read
    # as a program and no extraction is performed. Directory race semantics are
    # deliberately outside this v2 profile.
    checked = open_bundle(index.path,index.limits)
    require(checked.is_zip and checked.original_bundle_sha256 == index.original_bundle_sha256 and
            checked.members == index.members and checked.sizes == index.sizes and checked.sha256_by_member == index.sha256_by_member,
            "archive changed after initial inventory")
    raw = read_member(checked,source["member"])
    result = transform_member(manifest,raw)
    result["archive_verified_by_this_transform"] = True
    return result


def verify_lineage(index, manifest, receipt):
    observed = read_lineage(index,manifest)
    require(type(receipt) is dict and native_bytes(PERMANSSON,receipt) == native_bytes(PERMANSSON,observed), "ZIP lineage receipt differs")
    return observed
