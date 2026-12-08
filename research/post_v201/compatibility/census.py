"""Recheck immutable source identities in supplied local git object databases."""

import hashlib
import json
from pathlib import Path
import re
import subprocess

INVENTORY = Path(__file__).with_name("source_inventory.v1.json")


def _git(repo, *args):
    return subprocess.run(["git", "--no-replace-objects", "-C", str(repo), *args],
                          check=True, stdout=subprocess.PIPE).stdout


def verify_snapshot(snapshot, checkout):
    commit = snapshot["commit"]
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("commit must be pinned")
    tree = _git(checkout, "rev-parse", "--verify", commit + "^{tree}").decode().strip()
    if tree != snapshot["tree"]:
        raise ValueError("tree differs from pinned source")
    entries = snapshot["sources"] + snapshot["environment_files"]
    for entry in entries:
        blob = _git(checkout, "rev-parse", "--verify", commit + ":" + entry["path"]).decode().strip()
        if blob != entry["blob"]:
            raise ValueError("Git blob mismatch for " + entry["path"])
        raw = _git(checkout, "cat-file", "blob", blob)
        if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("raw content mismatch for " + entry["path"])
    return {"commit": commit, "tree": tree, "checked_records": len(entries)}


def inventory():
    return json.loads(INVENTORY.read_text(encoding="utf-8"))["snapshots"]
