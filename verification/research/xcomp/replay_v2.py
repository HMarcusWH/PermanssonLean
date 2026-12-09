"""Operator-only successor replay gate. Never imports foreign compiled proofs.

The original PR153 runner owns fresh compilation in its selected environments.
This wrapper freezes its source and reference, checks canonical checkouts and
rechecks actual compiler inventories and raw artifacts before publishing an
*external* candidate receipt. It is not a request-driven native backend.
"""
from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import platform
import re
import sys

from .closure_audit_v2 import (STANDARD, hash_file, plain, read_json, require,
                              parse_inventory, verify_command, verify_exports, verify_objects)

ROOT = Path(__file__).resolve().parents[3]
DIR = ROOT / "research/post_v201/compatibility"
PINNED = {"source_inventory.v1.json": "53ad97ffcacdc3cd40ef72bde461eebe6f16ff8b",
          "toolchain_matrix.v1.json": "1a1b8773ea0f884b1e68aaab9c26785afe3a8092",
          "provider_replay_reference.v1.json": "7e413978c7d717317cf5a975c1df44ef370a8015",
          "provider_assurance.v1.json": "dd94ec4488d1551a6ea5a9bf88fd2fadf75f30b7"}
RUNNERS = {"verification/research/xcomp/provider_replay.py": "a0a75c980102ab54433b86b68d3f5e8026d8cf1c",
           "verification/research/assurance_provider_run.py": "af713b27d50f2760013fe6add8c6b3385c67835b"}
SOURCE_INVENTORY_V2 = "fa4c2376f0411679b2792da5b9a14c0d5beda768"
VERSIONS = {"ffbbp": "leanprover/lean4:v4.35.0", "opica": "leanprover/lean4:v4.34.0",
            "signed-gram": "leanprover/lean4:v4.33.0-rc2"}
OPS = {"ffbbp": (("source",), ("F_REPLAY40",), "ffbbp"),
       "opica": (("source", "host"), ("ZP", "Z"), "opica"),
       "signed-gram": (("source", "host"), ("ZE", "E2"), "signed-gram"),
       "portable-linear": (("source", "host"), ("ZE", "E2"), "signed-gram"),
       "encabulator-native": (("v1", "v2"), ("E1", "E2"), None)}


def blob_id(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def pinned(path, oid):
    path = plain(path)
    require(path.is_file() and path.stat().st_size <= 32*1024*1024, "missing pinned source")
    raw = path.read_bytes()
    require(blob_id(raw) == oid, "pinned predecessor bytes changed: " + str(path))
    return raw


def validate_selection(matrix, tools, inventory, legacy=None):
    require(matrix["format"] == "Permansson.Research.ProviderReplayMatrix.v2" and
            tools["format"] == "Permansson.Research.IsolatedToolchainMatrix.v2", "wrong replay policy format")
    require(tools["legacy_git_blobs"] == PINNED and tools["runner_blobs"] == RUNNERS, "historical replay pin changed")
    require(tools["authority"] == {"native_replay_qualified":False, "foreign_olean_import_allowed":False,
                                  "production_activation":False}, "toolchain policy promoted")
    require(set(matrix["operations"]) == set(OPS) and set(tools["profiles"]) == set(VERSIONS), "wrong replay inventory")
    for key in ("new_ffbbp_theorem_admission", "redistribution_authorized", "production_activation"):
        require(matrix[key] is False, "unapproved authority change")
    for op, (fields, roles, profile) in OPS.items():
        entry = matrix["operations"][op]
        pins = inventory["selected_replays"][op]
        require(set(entry["roots"]) == set(fields) and tuple(p["role"] for p in pins) == roles and
                entry["roots"] == dict(zip(fields, pins, strict=True)), "selected historical roles changed: " + op)
        require(entry["environment"] == profile and entry["historical_reference"] == op and
                entry["mode"] == ("external_source_replay_candidate" if profile else "native_exact_candidate") and
                entry["receiver_proof_required_for_local_authority"] is True and entry["new_replay_qualified"] is False,
                "replay scope promoted: " + op)
    for name, version in VERSIONS.items():
        p = tools["profiles"][name]
        require(p == {"legacy_profile":name, "lean":version, "allowed_axioms":sorted(STANDARD) if name != "ffbbp" else []}, "toolchain/axiom scope changed")
        if legacy is not None:
            require(legacy["profiles"][name]["toolchain"] == version, "legacy compiler profile disagrees")
    require(matrix["receiving_count"] == {"module":"PermanssonResearch.Compatibility.FFBBPSelectedCounts",
              "probe":"verification/research/xcomp/ReceiverCountAudit.lean", "authority":"SEPARATE_RECEIVING_PROOF_REQUIRED",
              "qualified":False}, "receiving proof scope promoted")
    return matrix


def load_policy(root=ROOT):
    from .closure_audit_v2 import strict_json
    c = root / "research/post_v201/compatibility"
    legacy = {name: strict_json(pinned(c / name, oid)) for name, oid in PINNED.items()}
    for name, oid in RUNNERS.items():
        pinned(root / name, oid)
    inventory = strict_json(pinned(c / "source_inventory.v2.json", SOURCE_INVENTORY_V2))
    matrix = read_json(c / "provider_replay_matrix.v2.json")
    tools = read_json(c / "toolchain_matrix.v2.json")
    validate_selection(matrix, tools, inventory, legacy["toolchain_matrix.v1.json"])
    return matrix, tools, legacy


def separate_roots(inputs, receiver, output):
    result = {k: plain(v) for k, v in inputs.items()}
    roots = [*result.values(), plain(receiver), plain(output)]
    require(len(roots) == len(set(roots)), "aliased replay roots")
    require(not any(a != b and a.is_relative_to(b) for a in roots for b in roots), "nested replay roots")
    require(all(p.is_dir() for p in roots[:-1]) and not roots[-1].exists() and roots[-1].parent.is_dir(), "missing input or nonfresh output")
    return result


def checkout(root, pin, repo_factory=None):
    # Use the repository's canonical object reader rather than trusting a Git
    # string or the source paths reported by a foreign provider.
    if repo_factory is None:
        from verification.integrity.git_objects import GitRepo as repo_factory
    require(re.fullmatch(r"[0-9a-f]{40}", pin["commit"]) and re.fullmatch(r"[0-9a-f]{40}", pin["tree"]), "mutable source pin")
    repo = repo_factory(root)
    try:
        require(repo.run("rev-parse", "HEAD").decode().strip() == pin["commit"] and repo.commit(pin["commit"]).tree == pin["tree"], "wrong canonical provider checkout")
        repo.tree(pin["commit"])
        require(not repo.run("status", "--porcelain=v1", "--untracked-files=all") and
                all(x.startswith(b"H ") for x in repo.run("ls-files", "-v", "-z").split(b"\0") if x), "dirty or hidden provider source")
    finally:
        repo.close()


def validate_toolchain(prefix, source, profile):
    require((plain(source / "lean-toolchain")).read_text().strip() == profile["toolchain"], "source toolchain alias differs")
    require(hash_file(source / "lake-manifest.json") == profile["lock_sha256"], "dependency lock differs")
    require({"bin/lean", "bin/lake"} <= set(profile["linux_x86_64_binaries"]), "incomplete executable policy")
    for name, digest in profile["linux_x86_64_binaries"].items():
        require(hash_file(prefix / name) == digest, "compiler or sysroot binary changed: " + name)
    return profile["linux_x86_64_version"]


def check_native_receipts(payload, expected):
    for key in ("v1", "v2"):
        require(payload["provenance"][key] == expected["provenance"][key], "native generation pin changed")
    for label, ref in expected["typed_receipts"].items():
        row = payload[label]
        for field in ("format", "status", "goalSha256", "proofSha256", "registrySha256", "policySha256"):
            require(row.get(field) == ref[field], "native receipt changed: " + label + ":" + field)
        require(row.get("usedAntecedentIndices", []) == ref["used_antecedents"], "native dependencies changed")
    require(payload["conditional_binding"]["used"] == expected["conditional_used"], "conditional premise bytes changed")
    return {"scope":"NATIVE_EXACT_AND_CONDITIONAL_ONLY", "native_receipts":len(expected["typed_receipts"])}


def audit_lean(op, inputs, directory, entry, tools, legacy, result):
    profile = legacy["toolchain_matrix.v1.json"]["profiles"][entry["environment"]]
    native = directory / "native"
    prefix, source = inputs["toolchain"], inputs["source"]
    version = validate_toolchain(prefix, source, profile)
    expected_source = entry["roots"]["source"]
    require(result["schema"] == "Permansson.SelectedProviderReplay.v1" and result["operation"] == op and
            result["source_commit"] == expected_source["commit"] and result["source_tree"] == expected_source["tree"] and
            result["compiler"] == version and result["toolchain"] == profile["linux_x86_64_binaries"] and
            result["policy_sha256"] == hash_file(DIR / "toolchain_matrix.v1.json"), "wrong actual native replay identity")
    require(result["host_commit"] == (entry["roots"]["host"]["commit"] if "host" in entry["roots"] else None), "wrong host replay identity")
    for name in ("lean-version", "lean-prefix"):
        verify_command(native, name, prefix / "bin/lean")
    require((native / "lean-version.stdout").read_text().strip() == version and
            Path((native / "lean-prefix.stdout").read_text().strip()) == prefix, "wrong compiler banner or prefix")
    # The existing replay routine independently resolves locked package paths.
    # Re-derive them from the selected source, rather than trust the receipt.
    from .provider_replay import package_paths
    packages = package_paths(source, profile["lock_sha256"])
    require(result["package_roots"] == {k:str(v) for k,v in packages.items()}, "unexpected package roots")
    evidence = result["evidence"]
    expected = next(r for r in legacy["provider_replay_reference.v1.json"]["records"] if r["operation"] == op)
    require(evidence["scope"] == expected["scope"], "native proof scope changed")
    require(not set(packages) & {"sysroot","fresh","consumer"}, "reserved import-root role")
    roots = {**packages, "sysroot":prefix/"lib/lean"}
    if op == "opica":
        observed = read_json(native / "verify/result.json")
        acceptance = read_json(native / "verify/acceptance.json")
        require(acceptance == evidence["receipt"] and hash_file(native / "verify/acceptance.json") == evidence["acceptance_sha256"], "OPICA acceptance bytes changed")
        require(acceptance["status"] == "ADMITTED_SELECTED_APIS_ONLY" and acceptance["mode"] == "POLICY_ADAPTER_ONLY" and
                acceptance["model_optimality"] == "NOT_ESTABLISHED" and acceptance["host_theorem_authority"] is False and
                acceptance["RH"] == acceptance["Step4"] == "OPEN" and acceptance["selected_apis"] == expected["selected_apis"], "OPICA historical claim escalated")
        # Original independently replayed report retains exact expressions. Check
        # both provider and consumer axiom closures, not a purported local theorem.
        rows = [dict(declaration=r["declaration"], type=r["type_expression"], proof=r["proof_value_expression"],
                     axioms=r["axioms"]) for r in observed["audits"]]
        require(all(set(r["consumer_axioms"]) <= STANDARD for r in observed["audits"]), "unapproved OPICA consumer axiom")
        # Read the original independent compiler probe, not just its JSON projection.
        from .closure_audit_v2 import strict_json
        record = observed["commands"][-1]
        require(record["stdout"] == "consumers.stdout.log" and record["stderr"] == "consumers.stderr.log" and
                record["returncode"] == 0 and record["timeout"] is False and record["argv"][0] == str(prefix/"bin/lean"),
                "OPICA independent compiler command differs")
        for stream in ("stdout", "stderr"):
            require(hash_file(native/"verify"/record[stream]) == record[stream+"_sha256"], "OPICA independent raw log changed")
        log = (native/"verify"/record["stdout"]).read_text(encoding="utf-8")
        raw_rows = [strict_json(x.split("\t",1)[1]) for x in log.splitlines() if x.startswith("OPICA_PROVIDER\t")]
        inv = [strict_json(x.split("\t",1)[1]) for x in log.splitlines() if x.startswith("OPICA_PROVIDER_MODULES\t")]
        require(raw_rows == observed["audits"] and len(inv) == 1 and set(inv[0]) == set(observed["imported_objects"]),
                "OPICA raw compiler export differs")
        names = inv[0]
        roots["fresh"] = native / "verify/objects"
        own = ("PermanssonLean.", "PermanssonResearch.")
    else:
        label = {"ffbbp":"audit", "signed-gram":"gram-audit", "portable-linear":"portable-audit"}[op]
        verify_command(native, label, prefix/"bin/lean")
        raw = (native / (label+".stdout")).read_text(encoding="utf-8")
        names = parse_inventory(raw)
        marker = {"ffbbp":"XCOMP_PROOF ", "signed-gram":"XCOMP_GRAM ", "portable-linear":"XCOMP_LINEAR "}[op]
        from .closure_audit_v2 import strict_json
        rows = [strict_json(line[len(marker):]) for line in raw.splitlines() if line.startswith(marker)]
        require(rows == evidence["proofs" if op == "ffbbp" else "exports"], "raw compiler exports differ from receipt")
        if op == "signed-gram":
            roots.update(fresh=native/"producer/zeta", consumer=native/"checker"); own=("Zeta23.",)
        else:
            roots["fresh"] = native / "objects"
            own = ("FFBBP.","PermanssonResearch.") if op == "ffbbp" else ("Encabulator", "Portable")
    verified = verify_objects(names, evidence["imports"], roots, own)
    if op == "ffbbp":
        # The old runner freshly compiled the selected provider source modules.
        for name, digest in evidence["source_modules"].items():
            require(name in verified and verified[name]["root"] == "fresh" and
                    hash_file(source/Path(*name.split(".")).with_suffix(".lean")) == digest,
                    "fresh FFBBP source differs from compiler record")
    if op == "portable-linear":
        for name in ("EncabulatorLinearProgram", "EncabulatorLinearProgramBounds", "EncabulatorLinearSystem", "PortableLinearChecks"):
            folder = "verification/formal" if name == "PortableLinearChecks" else "companions/proof-runtime/lean"
            require(hash_file(roots["fresh"]/(name+".lean")) == hash_file(inputs["host"]/folder/(name+".lean")),
                    "portable linear source copy differs")
    exports = verify_exports(op, rows, expected["exports"], tools["profiles"][entry["environment"]]["allowed_axioms"])
    return {"scope":evidence["scope"], "imported_module_count":len(verified), "exports":exports,
            "local_receiving_proof":"NOT_ESTABLISHED_BY_EXTERNAL_REPLAY"}


def execute(op, inputs, output, *, head, tree):
    """Requires an authorized, preprovisioned, genuine checkout and toolchains.

    This is a separate operator verification entry point. It is not a sandbox,
    resource admission or network isolation mechanism for application requests.
    """
    require(platform.system() == "Linux" and platform.machine() == "x86_64", "unsupported selected native platform")
    matrix, tools, legacy = load_policy()
    require(op in OPS, "unselected native operation")
    entry = matrix["operations"][op]
    expected = set(entry["roots"]) | ({"toolchain"} if entry["environment"] else set())
    require(set(inputs) == expected, "wrong provisioned role set")
    output = plain(output)
    inputs = separate_roots(inputs, ROOT, output)
    checkout(ROOT, {"commit":head,"tree":tree})
    for role, pin in entry["roots"].items():
        checkout(inputs[role], pin)
    if entry["environment"]:
        validate_toolchain(inputs["toolchain"], inputs["source"], legacy["toolchain_matrix.v1.json"]["profiles"][entry["environment"]])
    from verification.research.assurance_provider_run import execute as legacy_execute, stage_evidence
    with stage_evidence(output) as staged:
        child = staged / "historical"
        qualification = legacy_execute(op, inputs, child)
        require(qualification == read_json(child / "qualification.json") and qualification["kind"] == op and
                qualification["context"]["checked_sha"] == head and qualification["context"]["checked_tree"] == tree and
                qualification["independent_acceptance"] is False and qualification["release_authority"] is False,
                "historical replay did not bind exact receiver")
        raw = child / ("native.json" if op == "encabulator-native" else "native/result.json")
        require(hash_file(raw) == qualification["native_result_sha256"], "raw replay receipt changed")
        payload = read_json(raw)
        if op == "encabulator-native":
            ref = next(r for r in legacy["provider_replay_reference.v1.json"]["records"] if r["operation"] == op)
            observed = check_native_receipts(payload, ref)
        else:
            observed = audit_lean(op, inputs, child, entry, tools, legacy, payload)
        checkout(ROOT, {"commit":head,"tree":tree})
        for role, pin in entry["roots"].items():
            checkout(inputs[role], pin)
        report = {"format":"Permansson.Research.ExternalReplayObservation.v2", "operation":op,
                  "status":"OBSERVED_SELECTED_EXTERNAL_REPLAY_ONLY", "receiver":{"commit":head,"tree":tree},
                  "provider_roots":entry["roots"], "historical_qualification_sha256":hash_file(child/"qualification.json"),
                  "observed":observed, "receiving_proof_qualified":False, "resource_admitted":False,
                  "independent_acceptance":False, "release_authorized":False, "production_activation":False}
        with (staged / "replay.v2.json").open("x",encoding="utf-8") as out:
            json.dump(report,out,sort_keys=True,indent=2); out.write("\n")
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("operation", choices=OPS)
    p.add_argument("output",type=Path)
    p.add_argument("--head",required=True); p.add_argument("--tree",required=True)
    for key in ("source","host","toolchain","v1","v2"):
        p.add_argument("--"+key,type=Path)
    args=vars(p.parse_args()); op=args.pop("operation"); out=args.pop("output"); head=args.pop("head"); tree=args.pop("tree")
    print(json.dumps(execute(op,{k:v for k,v in args.items() if v is not None},out,head=head,tree=tree),sort_keys=True))


if __name__ == "__main__":
    main()
