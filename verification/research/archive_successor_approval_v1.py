"""Owner-approved installed workflow changes from the archive successor policy.

The PR #113 staged-migration checks require the 25 installed workflows to be
the original preactivation bytes. The owner-engineering archive successor
contract v1 changes one of them, `research-integrity.yml`, in a recorded way.
Those checks call this module, with the committed policy bytes read at the
head they inspect, to accept exactly that change: from exactly its original
preactivation blob to exactly the approved blob. Any other difference is still
a silent alteration.

Policy v2 (`archive_successor_policy_v2.json`) keeps that change and adds
workflows the owner approved, each at exactly one blob (the application
release workflow). `approved_added_workflows` reads them for the staged
checks, which accept those files, and only those, as installed additions.

Standard library only, so it can be imported wherever the staged checks run.
This is an owner engineering decision, not an independent security review.
"""
from __future__ import annotations

import json
import re

POLICY_PATH = "verification/research/archive_successor_policy_v1.json"
POLICY_V2_PATH = "verification/research/archive_successor_policy_v2.json"
POLICY_V3_PATH = "verification/research/archive_successor_policy_v3.json"
FORMAT = "Permansson.ArchiveSuccessor.OwnerEngineeringPolicy.v1"
FORMAT_V2 = "Permansson.ArchiveSuccessor.OwnerEngineeringPolicy.v2"
FORMAT_V3 = "Permansson.ArchiveSuccessor.OwnerEngineeringPolicy.v3"
ADDED = re.compile(r"^\.github/workflows/[a-z0-9-]+\.yml$")
PREACTIVATION_25_HEAD = "5189f0c4a0db7535d57a9ff2a7aef6a3e76191b6"
WORKFLOW = ".github/workflows/research-integrity.yml"
SHA40 = re.compile(r"^[0-9a-f]{40}$")


class ApprovalError(ValueError):
    pass


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ApprovalError("duplicate key in archive successor policy: " + key)
        result[key] = value
    return result


def _load(raw: bytes) -> object:
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_unique)
    except (UnicodeError, ValueError) as exc:
        raise ApprovalError("archive successor policy is not strict JSON") from exc


def approved_workflow_changes(raw: bytes) -> dict[str, tuple[str, str]]:
    """{workflow file name: (preactivation blob, approved blob)}; exactly one entry."""
    policy = _load(raw)
    rows = policy.get("approved_workflow_changes") if isinstance(policy, dict) else None
    if not (isinstance(policy, dict) and policy.get("format") in (FORMAT, FORMAT_V2, FORMAT_V3)
            and policy.get("authority") == "OWNER_ENGINEERING_POLICY"
            and policy.get("independent_security_review") is False
            and policy.get("preactivation_25_head") == PREACTIVATION_25_HEAD
            and isinstance(rows, list) and len(rows) == 1 and isinstance(rows[0], dict)
            and set(rows[0]) == {"path", "preactivation_blob", "approved_blob"}
            and rows[0]["path"] == WORKFLOW
            and all(isinstance(rows[0][k], str) and SHA40.fullmatch(rows[0][k])
                    for k in ("preactivation_blob", "approved_blob"))
            and rows[0]["preactivation_blob"] != rows[0]["approved_blob"]):
        raise ApprovalError("archive successor policy does not describe one owner-approved workflow change")
    return {WORKFLOW.removeprefix(".github/workflows/"): (rows[0]["preactivation_blob"], rows[0]["approved_blob"])}


def approved_added_workflows(raw: bytes) -> dict[str, str]:
    """{workflow file name: approved blob} of a v2/v3 policy; at least one entry."""
    policy = _load(raw)
    rows = policy.get("approved_added_workflows") if isinstance(policy, dict) else None
    if not (isinstance(policy, dict) and policy.get("format") in (FORMAT_V2, FORMAT_V3)
            and policy.get("authority") == "OWNER_ENGINEERING_POLICY"
            and policy.get("independent_security_review") is False
            and isinstance(rows, list) and rows
            and all(isinstance(row, dict) and set(row) == {"path", "approved_blob"}
                    and isinstance(row["path"], str) and ADDED.fullmatch(row["path"]) and row["path"] != WORKFLOW
                    and isinstance(row["approved_blob"], str) and SHA40.fullmatch(row["approved_blob"])
                    for row in rows)
            and len({row["path"] for row in rows}) == len(rows)
            and policy.get("workflow_count") == 25 + len(rows)):
        raise ApprovalError("archive successor policy v2 does not describe owner-approved added workflows")
    return {row["path"].removeprefix(".github/workflows/"): row["approved_blob"] for row in rows}


def additions_policy(read):
    """Use the newest policy present at the inspected source, never a runtime override.

    Parsing occurs after selection, so malformed v3 bytes cannot fall back to
    an older, more permissive record. Old commits still select their v2 file.
    """
    for path in (POLICY_V3_PATH, POLICY_V2_PATH):
        try:
            raw = read(path)
        except Exception:
            continue
        approved_added_workflows(raw)
        return raw
    raise ApprovalError("no committed owner policy for added workflows")
