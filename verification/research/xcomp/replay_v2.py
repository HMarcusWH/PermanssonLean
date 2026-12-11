"""Fresh local replay of exact historical provider recipes under v2 boundaries.

This operator tool does not admit a request-time external backend. It preserves
the original provider worlds and compares fresh native types/axioms to the
receiver's recorded selections. Receiving correspondence is a separate run;
foreign .olean files never enter the Permansson receiver path.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import uuid

from verification.research.assurance_provider_run import stage_evidence
from . import provider_replay as legacy
from .closure_audit_v2 import exact_exports, loaded_closure

ROOT = legacy.ROOT
DIRECTORY = ROOT / "research/post_v201/compatibility"
MATRIX = DIRECTORY / "toolchain_matrix.v2.json"
REPLAYS = DIRECTORY / "provider_replay_matrix.v2.json"
KINDS = frozenset({"ffbbp", "opica", "portable-linear", "signed-gram", "encabulator-native"})


def native_tooling(rust_bin, node, reference):
    """Require explicitly provisioned historical executables before spawning.

    The historical recipe uses executable names internally. Its private PATH
    therefore contains these selected directories, never an ambient search or
    an installation step. Missing tools cannot fall back to old output files.
    """
    legacy.require(rust_bin is not None and node is not None,
                   "native arithmetic needs explicit --rust-bin and --node")
    rust_bin, node = Path(rust_bin).resolve(strict=True), Path(node).resolve(strict=True)
    tools = {"rustc": rust_bin / "rustc", "cargo": rust_bin / "cargo", "node": node,
             "python": Path(sys.executable).resolve(strict=True)}
    legacy.require(node.name == "node" and all(path.is_file() and os.access(path, os.X_OK)
                                              for path in tools.values()), "native runtime executable unavailable")
    hashes = {key + "_sha256": legacy.sha(path.resolve(strict=True)) for key, path in tools.items()}
    for key in ("rustc_sha256", "node_sha256", "python_sha256"):
        legacy.require(hashes[key] == reference[key], "provisioned native runtime differs from historical pin: " + key)
    return {"paths": {key: str(path) for key, path in tools.items()}, **hashes}


def _native_arithmetic(paths, stage, runtime):
    # Keep offline provisioning settings inside the new child environment;
    # never change the ambient process environment or the historical recipe.
    code = (
        "import json,sys;from pathlib import Path;"
        "root=Path(sys.argv[1]);sys.path[:0]=[str(root),str(root/'apps/permansson/application-successor/src')];"
        "from research.post_v201.compatibility.encabulator_native import prepare;"
        "from research.post_v201.compatibility.encabulator_qualification import qualify;"
        "\nwith prepare(Path(sys.argv[2]),Path(sys.argv[3]),Path(sys.argv[4])/'build') as runtime:"
        "\n result=qualify(runtime)"
        "\n(Path(sys.argv[4])/'native.json').write_text(json.dumps(result,sort_keys=True)+'\\n')"
    )
    search = [str(Path(runtime["paths"]["rustc"]).parent), str(Path(runtime["paths"]["node"]).parent), os.defpath]
    env = {"PATH": os.pathsep.join(search), "LANG": "C.UTF-8", "CARGO_NET_OFFLINE": "true",
           "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0",
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull}
    # Explicit, pre-provisioned tool search is required. No package installation
    # is inferred from finding a source tree. Runtime dispatch stays unadmitted.
    for key in ("CARGO_HOME", "RUSTUP_HOME"):
        if key in os.environ:
            env[key] = os.environ[key]
    legacy.invoke([sys.executable, "-I", "-B", "-c", code, ROOT, paths["v1"], paths["v2"], stage],
                  stage, env, stage, "native-arithmetic", timeout=7200)
    return json.loads((stage / "native.json").read_bytes())


def policies():
    matrix, replays = (json.loads(path.read_bytes()) for path in (MATRIX, REPLAYS))
    old = json.loads(legacy.MATRIX.read_bytes())
    reference = DIRECTORY / "provider_replay_reference.v1.json"
    legacy.require(matrix["schema"] == "Permansson.SelectedProviderMatrix.v2"
                   and matrix["historical_matrix_sha256"] == legacy.sha(legacy.MATRIX)
                   and all(matrix[k] == old[k] for k in ("profiles", "operations", "historical_roles")),
                   "historical compiler, source or role policy changed")
    legacy.require(replays["schema"] == "Permansson.SelectedReplayMatrix.v2"
                   and replays["reference_sha256"] == legacy.sha(reference)
                   and replays["new_ffbbp_theorem_scopes_enabled"] is False
                   and replays["RH"] == replays["Step4"] == "OPEN", "unreviewed theorem scope")
    historical = json.loads(reference.read_bytes())["records"]
    selected = {row["operation"]: row for row in replays["scenarios"]}
    legacy.require(set(selected) == KINDS, "exact five native scenarios required")
    for row in historical:
        if row["operation"] in KINDS:
            expected = {**row, "record_role": "EXPECTED_HISTORICAL_REFERENCE_NOT_FRESH_EXECUTION"}
            legacy.require(selected[row["operation"]] == expected, "native selection differs from frozen history")
    return matrix, selected


def disjoint_roots(paths):
    values = [legacy.plain(p) for p in paths]
    legacy.require(all(not a.is_relative_to(b) and not b.is_relative_to(a)
                       for i, a in enumerate(values) for b in values[i + 1:]),
                   "source, receiver, compiler and evidence roots must be disjoint")


def inspect_native(kind, native, prefix):
    """Recheck fresh artifacts; this helper alone cannot assert a compiler ran."""
    matrix, selections = policies()
    legacy.require(kind in matrix["operations"], "unregistered Lean provider recipe")
    payload = json.loads((native / "result.json").read_bytes())
    reference = selections[kind]
    profile = matrix["profiles"][matrix["operations"][kind]["environment"]]
    legacy.require(payload["schema"] == "Permansson.SelectedProviderReplay.v1"
                   and payload["operation"] == kind
                   and payload["source_commit"] == reference["source_commit"]
                   and payload["source_tree"] == reference["source_tree"]
                   and payload["compiler"] == reference["compiler"]
                   and payload["toolchain"] == profile["linux_x86_64_binaries"],
                   "fresh provider source or compiler differs from selected native tuple")
    evidence = payload["evidence"]
    legacy.require(evidence["scope"] == reference["scope"], "provider evidence scope differs")
    packages = {key: Path(path) for key, path in payload["package_roots"].items()}
    roots = {"fresh": native / "objects", **packages, "sysroot": prefix / "lib/lean"}
    universes = None
    if kind == "ffbbp":
        rows = evidence["proofs"]
        prefixes = ("FFBBP.", "PermanssonResearch.")
        universes = {r["declaration"]: r["universes"] for r in profile["exports"]}
    elif kind == "opica":
        verified = json.loads((native / "verify/result.json").read_bytes())
        rows = verified["audits"]
        roots["fresh"] = native / "verify/objects"
        prefixes = ("PermanssonLean.", "PermanssonResearch.")
        receipt = evidence["receipt"]
        legacy.require(receipt["mode"] == "POLICY_ADAPTER_ONLY"
                       and receipt["model_optimality"] == "NOT_ESTABLISHED"
                       and receipt["RH"] == receipt["Step4"] == "OPEN"
                       and receipt["host_theorem_authority"] is False,
                       "OPICA policy-only boundary changed")
    elif kind == "signed-gram":
        rows = evidence["exports"]
        roots["fresh"] = native / "producer/zeta"
        roots["consumer"] = native / "checker"
        prefixes = ("Zeta23.",)
    else:
        rows, prefixes = evidence["exports"], ("Encabulator", "Portable")
    exports = exact_exports(rows, reference["exports"], strict=kind == "ffbbp", universes=universes)
    closure = loaded_closure(list(evidence["imports"]), roots, prefixes, payload["compiler"],
                             expected=evidence["imports"])
    # Native fresh objects need not byte-match a historical build directory;
    # external objects do match the independently frozen release inventory.
    external = {m: v for m, v in evidence["imports"].items() if v["root"] not in {"fresh", "consumer"}}
    expected_external = (profile["external_objects_sha256"] if kind == "ffbbp" else
                         matrix["operations"][kind]["external_objects_sha256"])
    legacy.require(legacy.digest_json(external) == expected_external, "foreign dependency object closure")
    return {"scope": evidence["scope"], "exports": exports, "closure": closure,
            "source_commit": payload["source_commit"], "source_tree": payload["source_tree"],
            "native_execution_observed": False}


def replay(kind, inputs, output, *, receiver_commit, receiver_tree, node=None, rust_bin=None):
    """Execute a fixed local recipe; no network, source fetch, alias or callback input."""
    _, selected = policies()
    legacy.require(kind in KINDS, "unknown exact native scenario")
    fields = ({"v1", "v2"} if kind == "encabulator-native" else
              {"source", "toolchain"} if kind == "ffbbp" else {"source", "toolchain", "host"})
    legacy.require(type(inputs) is dict and set(inputs) == fields, "wrong provisioned input roles")
    output = legacy.plain(output)
    paths = {key: legacy.plain(value) for key, value in inputs.items()}
    disjoint_roots([ROOT, output, *paths.values()])
    expected_receiver = {"commit": receiver_commit, "tree": receiver_tree}
    legacy.checkout(ROOT, expected_receiver)
    policy_hashes = {p.name: legacy.sha(p) for p in (MATRIX, REPLAYS, legacy.MATRIX)}
    with stage_evidence(output) as stage:
        if kind == "encabulator-native":
            reference = selected[kind]["provenance"]
            runtime = native_tooling(rust_bin, node, reference)
            payload = _native_arithmetic(paths, stage, runtime)
            legacy.require(all(payload["provenance"][field] == reference[field]
                               for field in ("v1", "v2", "driver_lock_sha256", "verifier_lock_sha256",
                                             "driver_sources", "rust", "rustc_sha256", "node", "node_sha256",
                                             "python", "python_sha256")), "native source, lock or runtime differs")
            legacy.require(native_tooling(rust_bin, node, reference) == runtime,
                           "native executable changed during replay")
            detail = {"scope": selected[kind]["scope"], "native_result_sha256": legacy.sha(stage / "native.json"),
                      "provisioned_runtime": runtime}
        else:
            legacy.require(rust_bin is None, "Rust executable scope is only selected for native arithmetic")
            legacy.replay(kind, paths["source"], paths["toolchain"], stage / "native",
                          paths.get("host"), legacy.plain(node) if node is not None else None)
            detail = inspect_native(kind, stage / "native", paths["toolchain"])
        legacy.checkout(ROOT, expected_receiver)
        legacy.require(policy_hashes == {p.name: legacy.sha(p) for p in (MATRIX, REPLAYS, legacy.MATRIX)},
                       "receiving replay policy changed during execution")
        result = {"format": "Permansson.SelectedProviderReplay.v2", "operation": kind,
                  "status": "LOCAL_NATIVE_REPLAY_OBSERVED_REVIEW_REQUIRED",
                  "attempt_id": uuid.uuid4().hex, "receiver": expected_receiver,
                  "policy_sha256": policy_hashes, "native": detail,
                  "native_execution_observed": True, "receiving_correspondence_executed": False,
                  "aggregate_enforcement_qualified": False, "request_runtime_admitted": False,
                  "hosted_run_authenticated": False, "independent_acceptance": False,
                  "release_authorized": False, "RH": "OPEN", "Step4": "OPEN"}
        legacy.write(stage / "result.v2.json", result)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=sorted(KINDS))
    cli.add_argument("output", type=Path)
    for name in ("source", "toolchain", "host", "v1", "v2", "node", "rust-bin"):
        cli.add_argument("--" + name, type=Path)
    cli.add_argument("--receiver-commit", required=True)
    cli.add_argument("--receiver-tree", required=True)
    args = vars(cli.parse_args())
    inputs = {k: args[k] for k in ("source", "toolchain", "host", "v1", "v2") if args[k] is not None}
    print(json.dumps(replay(args["kind"], inputs, args["output"], receiver_commit=args["receiver_commit"],
                            receiver_tree=args["receiver_tree"], node=args["node"], rust_bin=args["rust_bin"]), sort_keys=True))


if __name__ == "__main__":
    main()
