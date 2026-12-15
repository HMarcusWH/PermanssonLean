"""Read the November source index in place. Never extract files or fetch a revision."""

import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SNAPSHOTS = (
    "399623db9407083eb9edebc9df31f9c349efe479",
    "c5a36cd6189e2a249d5f4bc11f31698917dc8b10",
    "f0dee1c11a20f96c9a11b380e942b9252e6ebe44",
)
BASE = "https://github.com/HMarcusWH/PermanssonLean/blob/"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(*args):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    return subprocess.check_output(["git", *args], cwd=ROOT, env=env)


def files(history):
    with (HERE / "source-files.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require(len({r["record"] for r in rows}) == len({r["sha256"] for r in rows}) == len(rows),
            "Duplicate record or digest")
    for row in rows:
        digest, path, pin = row["sha256"], row["path"], row["commit"]
        if row["access"] == "checkout":
            require(sha256((ROOT / path).read_bytes()).hexdigest() == digest, path)
        if history and row["access"] != "supplied":
            require(sha256(git("cat-file", "blob", f"{pin}:{path}")).hexdigest() == digest, path)
            require(git("show", "-s", "--format=%cs", pin).decode().strip() == row["commit_date"], pin)
    counts = Counter(r["access"] for r in rows)
    require(counts == {"checkout": 34, "history": 9, "supplied": 40}, "Unexpected file counts")
    print(f"Verified {counts['checkout']} checkout files" + (" and all 43 Git pins." if history else "."))
    return rows


def inventory(rows):
    path = next(r["path"] for r in rows if r["record"] == "source-2.0.1")
    with ZipFile(ROOT / path) as archive:
        def read(name):
            return json.loads(archive.read(f"Permansson_Regimes_v2_0_1/coverage/inventory/{name}.json"))
        occurrences = read("earlier_source_occurrences")["sources"]
        documents = read("earlier_paper_coverage")["documents"]
        summary = read("earlier_paper_coverage_summary")["record"]

    groups = defaultdict(list)
    for r in occurrences:
        groups[r["sha256"]].append(r)
    require(len({r["source_id"] for r in occurrences}) == len(occurrences) == 1158, "Occurrences")
    require(len(groups) == len(documents) == 683, "Content count")
    require(Counter(d["family"] for d in documents) == summary["family_documents"], "Family counts")
    require(summary["source_occurrences"] == len(occurrences) and
            summary["distinct_content_sources"] == len(documents), "Inventory summary")
    index = {}
    for d in documents:
        h, key = d["sha256"], d["canonical_source_id"]
        hits = groups[h]
        require(h not in index and hits and d["content_id"] == "DOC-" + h[:16], key)
        require({r["source_id"] for r in hits} == {key, *d["aliases"]}, key)
        first = next(r for r in hits if r["source_id"] == key)
        require(first["family"] == d["family"] and first["locator"] == d["canonical_locator"], key)
        for r in hits:
            require(r["content_id"] == d["content_id"] and r["bytes"] == first["bytes"], key)
            require(r["same_bytes_as_source_id"] == (None if r is first else key), key)
            require(r["hash_identity"] == first["hash_identity"], key)
            require(r["original_file_sha256"] == (h if r["hash_identity"] == "original_file_bytes" else None), key)
            require(r["locator"].count("!/") == len(r["ancestor_archive_sha256"]), key)
        index[h] = first
    originals = sum(bool(r["original_file_sha256"]) for r in index.values())
    require(len(summary["family_documents"]) == 25 and originals == 580, "Family or original count")
    print("25 families, 1,158 occurrences, 475 aliases, 683 distinct records (580 originals, 103 text).")
    return index, groups


def public_matches(index):
    """Match complete blob bytes by digest, including old paths and renamed files."""
    sizes = {r["bytes"] for r in index.values() if r["original_file_sha256"]}
    seen, links = set(), {}
    for revision, expected in zip(SNAPSHOTS, (221, 279, 280)):
        for entry in git("ls-tree", "-rlz", revision).split(b"\0")[:-1]:
            metadata, path = entry.split(b"\t", 1)
            _, kind, oid, size = metadata.split()
            if kind != b"blob" or int(size) not in sizes or oid in seen:
                continue
            seen.add(oid)
            h = sha256(git("cat-file", "blob", oid.decode())).hexdigest()
            if h in index and index[h]["original_file_sha256"]:
                links[h] = f"{BASE}{revision}/{path.decode()}"
        require(len(links) == expected, f"Unexpected public match count at {revision}")
    return links


def review_matches(rows, index, groups):
    supplied = {r["sha256"] for r in rows if r["access"] == "supplied"}
    with (HERE / "guide-editions.csv").open(encoding="utf-8", newline="") as stream:
        guides = {r["SHA-256"]: r["November guide family content ID"]
                  for r in csv.DictReader(stream) if r["November guide family content ID"].startswith("DOC-")}
    require(guides == {h: r["content_id"] for h, r in index.items()
                       if r["family"] == "mathematical_reference_guide_editions" and r["original_file_sha256"]},
            "Guide original identities")
    known = set(index)
    for hits in groups.values():
        for r in hits:
            known.update(r["ancestor_archive_sha256"])
    require(supplied <= known, "Supplied digest absent from the source inventory")
    supplied.update(guides)
    matches = set()
    for h, hits in groups.items():
        for r in hits:
            ancestors = r["ancestor_archive_sha256"]
            if h in supplied or (ancestors and ancestors[0] in supplied):
                matches.add(h)
                break
    return matches


def report(rows, index, groups, history, query):
    links = public_matches(index) if history else {}
    supplied = review_matches(rows, index, groups)
    selected = 0
    family_rows = defaultdict(Counter)
    for h, first in index.items():
        counts = family_rows[first["family"]]
        counts["distinct"] += 1
        hits = groups[h]
        for r in hits:
            family_rows[r["family"]]["occurrences"] += 1
        if h in links:
            label = links[h]
            counts["public"] += 1
        elif not first["original_file_sha256"]:
            label = "retrieved text"
            counts["text"] += 1
        elif not history:
            label = "original (use --history for access)"
        elif h in supplied:
            label = "supplied at review"
            counts["supplied"] += 1
        else:
            label = "original unlocated"
            counts["unlocated"] += 1
        if not query or not (h.startswith(query) or query == first["content_id"] or
                             any(query in (r["source_id"], r["family"], r["title"]) for r in hits)):
            continue
        selected += 1
        print(first["content_id"], first["family"], first["title"], h, label, sep="\t")
        for r in hits:
            # Omit private hosting URLs and the path outside the outer archive.
            print(r["source_id"], r["same_bytes_as_source_id"] or "canonical", r["family"],
                  "!/".join(r["ancestor_archive_sha256"]), r["locator"].partition("!/")[2], sep="\t")
    if history:
        fields = ("occurrences", "distinct", "public", "supplied", "unlocated", "text")
        totals = sum(family_rows.values(), Counter())
        require(tuple(totals[k] for k in fields) == (1158, 683, 280, 189, 111, 103), "Availability counts")
        lines = (HERE / "SOURCES.md").read_text(encoding="utf-8").splitlines()
        for family, counts in family_rows.items():
            cells = " | ".join(str(counts[k]) for k in fields)
            require(f"| `{family}` | {cells} |" in lines, f"Source table mismatch for {family}")
        print("280 original hashes verified in Git. Review records identify 189 supplied and 111 unlocated.")
    require(not query or selected, "No matching November record")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", action="store_true", help="verify public revisions in a full Git clone")
    parser.add_argument("--find", help="November SHA-256 prefix, DOC or SRC identifier, exact family or title")
    args = parser.parse_args()
    rows = files(args.history)
    index, groups = inventory(rows)
    report(rows, index, groups, args.history, args.find)


if __name__ == "__main__":
    main()
