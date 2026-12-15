"""Write a read-only documentation census and two path comparisons to stdout."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PR165 = "399623db9407083eb9edebc9df31f9c349efe479"
INDEX = "docs/DOCUMENTATION_INVENTORY.json"
DATA = {".csv", ".json", ".jsonl", ".tsv"}


def git(*args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "--no-replace-objects", *args],
        cwd=ROOT, env=dict(os.environ, GIT_NO_LAZY_FETCH="1")
    )


def group(path, extensions):
    suffix = Path(path).suffix.lower()
    if suffix in extensions:
        return "documents"
    if suffix == ".zip":
        return "archives"
    if path.startswith("docs/") and suffix in DATA:
        return "supplemental_data"
    return None


def snapshot(ref, extensions):
    commit = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    tree = git("rev-parse", commit + "^{tree}").decode().strip()
    files = {}
    for item in git("ls-tree", "-rz", tree).decode().split("\0")[:-1]:
        info, path = item.split("\t", 1)
        if group(path, extensions):
            mode, kind, oid = info.split()
            if kind != "blob":
                raise ValueError(f"Expected a blob at {commit}:{path}")
            files[path] = {"mode": mode, "git_blob": oid}
    return {"commit": commit, "tree": tree}, files


def worktree(extensions):
    files = {}
    for path in git("ls-files", "-coz", "--exclude-standard").decode().split("\0")[:-1]:
        if not group(path, extensions):
            continue
        file = ROOT / path
        try:
            bits = file.lstat().st_mode
        except (FileNotFoundError, NotADirectoryError):
            continue
        if stat.S_ISLNK(bits):
            mode, data = "120000", os.fsencode(os.readlink(file))
        elif stat.S_ISREG(bits):
            mode = "100755" if bits & stat.S_IXUSR else "100644"
            data = file.read_bytes()
        elif stat.S_ISDIR(bits):
            continue  # Tracked file replaced by a directory.
        else:
            raise ValueError(f"Unexpected file type at {path}")
        oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        files[path] = {"mode": mode, "git_blob": oid}
    return {"worktree_at_head": git("rev-parse", "HEAD").decode().strip()}, files


def category(path, curated, baseline):
    if path in curated:
        return curated[path]["category"]
    if path not in baseline:
        if path == "docs/research/EMPIRICAL_GUIDE.md":
            return "current_reader_guidance"
        return "archive_guidance" if path.startswith("docs/archive/") else "new_document_for_review"
    if path.startswith(("paper2/v2.1.0/", "docs/reference/v2.1.0/")):
        if path.endswith(("/README.md", "/EDITORIAL_CHANGES.md")):
            return "edition_scoped_publication_guidance"
        return "publication_artifact_or_authoring_source"
    if path.startswith("release/unified-v2.1.0/"):
        return "release_guidance"
    return {
        "apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE_0_2_0.md": "dated_historical_record",
        "docs/DOCUMENTATION_REVIEW_2026-12-15.md": "dated_historical_record",
        "docs/CURRENT_FORMALIZATION_MAP.md": "current_reader_guidance",
        "docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V3.md": "portfolio_candidate_or_operational_reference",
    }[path]


def archive_role(path):
    if path.endswith("-c10.zip"):
        return "c10_evidence"
    if path.startswith("archival/v0.2.0/publication-candidate/"):
        return "archival_supplement_candidate"
    if path.startswith("paper2/v2.0.1/"):
        return "reviewed_source_and_concordance"
    if path.startswith("paper2/v2.1.0/"):
        return "publication_source_companion"
    if path == "release/Permansson_v0.2.0_research-kit.zip":
        return "research_kit"
    return "archive_for_review"


def change(before, after):
    if before is None:
        return "added" if after is not None else "absent"
    if after is None:
        return "removed"
    return "unchanged" if before == after else "changed"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--ref", default="HEAD", help="commit or local ref (default HEAD)")
    source.add_argument("--worktree", action="store_true", help="include nonignored untracked files")
    args = parser.parse_args()
    index = json.loads(git("cat-file", "blob", f"{PR165}:{INDEX}"))
    extensions = index["scope"]["extensions"]
    curated = {row["path"]: row for row in index["documents"]}
    old_id, old = snapshot(index["baseline"]["commit"], extensions)
    base_id, base = snapshot(PR165, extensions)
    old_docs = {p: v for p, v in old.items() if group(p, extensions) == "documents"}
    recorded = {p: {k: row[k] for k in ("mode", "git_blob")} for p, row in curated.items()}
    if old_id != index["baseline"] or old_docs != recorded or len(curated) != len(index["documents"]):
        raise SystemExit("PR #164 tree and preserved inventory disagree")
    target_id, target = worktree(extensions) if args.worktree else snapshot(args.ref, extensions)
    report = {
        "format": "Permansson.DocumentationComparison.v1",
        "sources": {"pr164": old_id, "pr165": base_id, "selected": target_id},
        "document_extensions": extensions,
        "documents": [], "archives": [], "supplemental_data": [],
    }
    for path in sorted(old.keys() | base.keys() | target.keys()):
        scope = group(path, extensions)
        first, second, current = old.get(path), base.get(path), target.get(path)
        row = {
            "path": path, "pr164": first, "pr165": second, "selected": current,
            "pr164_to_pr165": change(first, second),
            "pr165_to_selected": change(second, current),
        }
        if scope == "documents":
            row["extension"] = Path(path).suffix.lower()
            row["category"] = category(path, curated, base)
        elif scope == "archives":
            row["category"] = archive_role(path) if second else "archive_for_review"
        report[scope].append(row)

    docs = report["documents"]
    report["summary"] = {
        key: Counter(row[key] for row in docs if row[key] != "absent")
        for key in ("pr164_to_pr165", "pr165_to_selected")
    }
    for key in ("pr164", "pr165", "selected"):
        active = [row for row in docs if row[key]]
        report["summary"][key] = {
            "documents": len(active),
            "by_category": Counter(row["category"] for row in active),
            "by_extension": Counter(row["extension"] for row in active),
            "archives": sum(bool(row[key]) for row in report["archives"]),
            "supplemental_data": sum(bool(row[key]) for row in report["supplemental_data"]),
        }
    json.dump(report, sys.stdout, indent=2, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
