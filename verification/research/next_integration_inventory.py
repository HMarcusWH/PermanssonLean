"""Reproduce the merged source census or compare a selected checkout to its protected trees."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from verification.integrity.ci_context import capture_context
from verification.integrity.git_objects import GitRepo

SCOPE = ROOT/"research/post_v201/next_integration"
BASE = "05f9d4896bb37397ac4515c65e75cf73fe148d44"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_context(context, checked_sha, checked_tree):
    require(context.checked_sha == checked_sha, "checkout moved from the requested commit")
    require(context.checked_tree == checked_tree, "checkout has a different source tree")


def verify_receipt(source, run):
    require(run["head_sha"] == source and run["event"] == "push", "stale workflow receipt")
    require(run["status"] == "completed" and run["conclusion"] == "success", "workflow did not pass")


def verify_protected(repo, head, manifest):
    require(repo.commit(BASE).tree == manifest["merged_tree"] and manifest["merged"] == BASE,
            "baseline identity mismatch")
    repo.run("merge-base","--is-ancestor",BASE,head)
    for path, oid in manifest["protected"].items():
        require(repo.run("rev-parse",BASE+":"+path).decode().strip() == oid,
                "unexpected baseline object: "+path)
        require(repo.run("rev-parse",head+":"+path).decode().strip() == oid,
                "protected source changed: "+path)


def lean_code(text):
    """Mask nested comments and strings while preserving declaration line boundaries."""
    parts, depth, string, line, i = [], 0, False, False, 0
    while i < len(text):
        c, pair = text[i], text[i:i+2]
        if c == "\n":
            line = False
            parts.append(c)
        elif line:
            parts.append(" ")
        elif not string and pair == "/-":
            depth += 1
            parts.append("  ")
            i += 1
        elif depth and pair == "-/":
            depth -= 1
            parts.append("  ")
            i += 1
        elif depth:
            parts.append(" ")
        elif not string and pair == "--":
            line = True
            parts.append("  ")
            i += 1
        elif string and c == chr(92):
            parts.append("  ")
            i += 1
        elif c == '"':
            string = not string
            parts.append(" ")
        else:
            parts.append(" " if string else c)
        i += 1
    return "".join(parts)


def census(repo, commit):
    # Source-level index. The qualification runner records compiler declarations separately.
    entries = repo.run("ls-tree","-r","-z",commit,"PermanssonResearch","PermanssonResearch.lean")
    names = [(s.split(b"\t",1)[1].decode(),s.split(b"\t",1)[0].split()[2].decode())
             for s in entries.split(b"\0") if s.endswith(b".lean")]
    records = {}
    batch = repo.run("cat-file","--batch",input=("".join(oid+"\n" for _,oid in names)).encode(),
                     limit=100*1024*1024)
    import io
    stream = io.BytesIO(batch)
    for path,oid in names:
        ident,kind,size = stream.readline().split()
        raw = stream.read(int(size))
        require(kind == b"blob" and ident.decode() == oid and stream.read(1)==b"\n","incomplete census")
        source = lean_code(raw.decode())
        records[path] = {"blob":oid,"imports":re.findall(r"^import\s+([\w.]+)",source,re.M),
                         "lexical_declarations":re.findall(r"^(?:(?:noncomputable|private|protected|unsafe)\s+)*(?:theorem|lemma|def|structure|class|inductive|abbrev)\s+([^\s({:]+)",source,re.M)}
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head",required=True)
    parser.add_argument("--tree",required=True)
    parser.add_argument("--census",action="store_true")
    args = parser.parse_args()
    repo = GitRepo(ROOT)
    try:
        import os
        ctx = capture_context(repo,args.head,os.getenv("GITHUB_EVENT_PATH"))
        verify_context(ctx,args.head,args.tree)
        verify_protected(repo,args.head,json.loads((SCOPE/"source_baseline.v1.json").read_text()))
        require(not repo.run("status","--porcelain","--untracked-files=all"),"working source differs from Git tree")
        result = {"source":asdict(ctx),"baseline":BASE,"protection":"checked"}
        if args.census:
            result["baseline_census"] = census(repo,BASE)
        print(json.dumps(result,sort_keys=True))
    finally:
        repo.close()


if __name__ == "__main__":
    main()
