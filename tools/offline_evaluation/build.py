"""Build a private offline kit from a previously verified local v2 delivery."""
import argparse
import base64
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1])]
import evaluate
import viewer
from verification.research.unified_installed_qualification import (
    APP_REL, AUTHORITY, PLATFORMS, ROOT, ROUTES, candidate_version, decode, digest,
    need, sha, verify_cases, verify_literal_replay,
)
from verification.research.unified_policy_transition_v2 import (
    INVENTORY_NAME, MAX_ARTIFACT_MEMBERS, MAX_EVIDENCE_FILE_BYTES, MAX_EXPANDED_BYTES,
)

# All four must be supplied together. None are inferred from the delivery.
REFERENCE = {
    "head": "378899f886b2a4091561897c47f4689362b76e3c",
    "tree": "4c0ea8a718ff4e93a762b53df86028ae9d54c4fc",
    "inventory_sha256": "243cf6a7ec63b49fdd48d53e4a73dd1410fd90bdb74adef8ba2ee7701b7c7025",
    "wheel_sha256": "40e34e2a633f9d1166878b6538086bddc06a16b8fdb8e4865c67f7679b791357",
}
CASES_SHA = "02fad62aabc98d8072e98407d0f3221e7a34758df13b7bd55dfe98f4b71f1cb1"
LOCK_SHA = "b044b0c6837e9db19bacf6f7ea1b4b01cd9c0669ebebc305ce4c9a7f6f1b1564"
LANE = "builder_wheel/linux-x86_64-cpython-3.13"
RUNTIME = {
    "attrs-26.1.0-py3-none-any.whl":
        "c647aa4a12dfbad9333ca4e71fe62ddc36f4e63b2d260a37a8b83d2f043ac309",
    "jsonschema-4.26.0-py3-none-any.whl":
        "d489f15263b8d200f8387e64b4c3a75f06629559fb73deb8fdfb525f2dab50ce",
    "jsonschema_specifications-2025.9.1-py3-none-any.whl":
        "98802fee3a11ee76ecaca44429fda8a41bff98b00a0f2838151b113f210cc6fe",
    "referencing-0.37.0-py3-none-any.whl":
        "381329a9f99628c9069361716891d34ad94af76e461dcb0335825aecc7692231",
    "rfc8785-0.1.4-py3-none-any.whl":
        "520d690b448ecf0703691c76e1a34a24ddcd4fc5bc41d589cb7c58ec651bcd48",
    "rpds_py-2026.9.1-cp312-cp312-manylinux_2_17_x86_64.manylinux2014_x86_64.whl":
        "addeda51556dac7c1a2f14cda62db8b621cd12afba3091d03a96c72932387eab",
    "rpds_py-2026.9.1-cp313-cp313-manylinux_2_17_x86_64.manylinux2014_x86_64.whl":
        "7868b85224291c6cb6759f9b5adb9745f486d226f62b16a614dd5a2a5ab2b35b",
    "typing_extensions-4.16.0-py3-none-any.whl":
        "481caa481374e813c1b176ada14e97f1f67a4539ce9cfeb3f350d78d6370c2e8",
}


def verify_delivery(base, source):
    need(set(source) == set(REFERENCE), "Supply all four source pins")
    for key, value in source.items():
        need(re.fullmatch(r"[a-f0-9]+", value) and len(value) == len(REFERENCE[key]), "Invalid " + key)
    need(base.is_dir() and not base.is_symlink(), "Invalid delivery directory")
    inventory = base / INVENTORY_NAME
    need(inventory.is_file() and not inventory.is_symlink() and inventory.stat().st_size <= 8_000_000
         and digest(inventory) == source["inventory_sha256"], "Unexpected inventory")
    doc = decode(inventory.read_bytes())
    context = doc["producer"]["context"]
    subject = doc["source"]
    need(doc["format"] == "Permansson.UnifiedCandidateArtifact.v2"
         and doc["producer"]["status"] == "LOCAL_CONTEXT_NOT_AUTHENTICATED"
         and context["repository"] == "HMarcusWH/PermanssonLean" and context["event"] == "local"
         and context["checked_sha"] == subject["commit"] == source["head"]
         and context["checked_tree"] == subject["tree"] == source["tree"]
         and subject["clean"] is True, "Unexpected source identity")
    # Enumerate actual paths first. Never follow a supplied inventory path.
    rows = {r["path"]: r for r in doc["rows"]}
    need(len(rows) == len(doc["rows"]) and "failure.json" not in rows, "Invalid inventory")
    size = 0
    for i, path in enumerate(base.rglob("*"), 1):
        need(i <= MAX_ARTIFACT_MEMBERS and not path.is_symlink(), "Invalid delivery member")
        if path.is_dir():
            continue
        size += path.stat().st_size
        need(path.is_file() and path.stat().st_size <= MAX_EVIDENCE_FILE_BYTES
             and size <= MAX_EXPANDED_BYTES, "Invalid evidence file")
        if path != inventory:
            row = rows.pop(path.relative_to(base).as_posix(), None)
            need(row and row["bytes"] == path.stat().st_size and row["sha256"] == digest(path),
                 "Unexpected or changed evidence file")
    need(not rows, "Missing evidence file")
    qualification = base / "qualification.json"
    need(qualification.stat().st_size <= 8_000_000, "Oversized qualification")
    report = decode(qualification.read_bytes())
    for item in (doc, report):
        need(set(item["authority"]) == set(AUTHORITY) and all(v is False for v in item["authority"].values()),
             "Unexpected authority")
    need(report["format"] == "Permansson.UnifiedInstalledQualification.v2"
         and report["status"] == "SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED"
         and report["hosted_execution_authenticated"] is False and report["source"] == subject
         and report["full_qualification_blockers"], "Unexpected qualification status")
    return report


def copy_inputs(base, root, source, report):
    version = candidate_version(source["head"])
    name = f"permansson_application_successor_recovery-{version}-py3-none-any.whl"
    expected = source["wheel_sha256"]
    need(report["version_overlay"]["candidate_version"] == version
         and report["distributions"]["wheel"] == {"name": name, "sha256": expected}
         and report["normalized_sdist_wheel_sha256"] == expected, "Unexpected wheel identity")
    for directory in ("build/one", "build/two", "sdist-rebuild-0/wheel", "sdist-rebuild-1/wheel"):
        need(digest(base / directory / name) == expected, "Wheel rebuild mismatch")
    wheel = root / "app" / name
    shutil.copyfile(base / "build/one" / name, wheel)
    need(digest(wheel) == expected, "Application wheel changed")
    (root / "application.lock").write_text(
        f"permansson-application-successor-recovery=={version} --hash=sha256:{expected}\n", encoding="ascii")
    with zipfile.ZipFile(wheel) as archive:
        examples = decode(archive.read("permansson_app/data/successor_candidate_examples.v2.json"))
        registry = decode(archive.read("permansson_app/data/successor_candidate_registry.v2.json"))
    need(registry["platforms"] == list(PLATFORMS)
         and registry["entry_point"] == "python -m " + evaluate.MODULE, "Changed worker interface")
    ids = verify_cases(examples, registry)
    matrix = report["installed"]
    need(set(matrix) == set(ROUTES), "Missing installation route")
    for route, platforms in matrix.items():
        need(set(platforms) == set(PLATFORMS), "Missing interpreter")
        for platform, row in platforms.items():
            ident = row["identity"]
            need(ident["version"] == ident["module_version"] == version and ident["registry"] == registry
                 and ident["examples"] == examples, "Installed identity mismatch")
            cases = row["cases"]
            raw = json.dumps(cases, sort_keys=True, separators=(",", ":")).encode()
            need(sha(raw) == CASES_SHA and set(cases) == set(ids), "Expected case hashes changed")
            lane = route + "/" + platform
            for key, pin in cases.items():
                stem = base / lane / key
                request, receipt, checked = (stem.with_suffix(s).read_bytes()
                                             for s in (".request", ".receipt", ".checked"))
                need(verify_literal_replay(request, receipt, checked) == pin, "Changed example")
                if "generated_source_sha256" in pin:
                    need(digest(stem.with_suffix(".lean")) == pin["generated_source_sha256"], "Changed source")
                if lane == LANE:
                    (root / "cases" / (key + ".request")).write_bytes(request)
                    (root / "cases" / (key + ".receipt")).write_bytes(receipt)
            if lane == LANE:
                (root / "cases.json").write_bytes(raw)


def copy_runtime(wheelhouse, root):
    lock = root / "requirements-runtime.lock"
    shutil.copyfile(ROOT / APP_REL / lock.name, lock)
    need(digest(lock) == LOCK_SHA, "Changed runtime lock")
    allowed = set(re.findall(r"--hash=sha256:([a-f0-9]{64})", lock.read_text(encoding="utf-8")))
    notices = {}
    for name, expected in RUNTIME.items():
        source, wheel = wheelhouse / name, root / "runtime" / name
        need(source.is_file() and not source.is_symlink() and expected in allowed and digest(source) == expected,
             "Missing or unlocked runtime " + name)
        shutil.copyfile(source, wheel)
        need(digest(wheel) == expected, "Runtime changed")
        notices[name] = []
        with zipfile.ZipFile(wheel) as archive:
            record, = (p for p in archive.namelist() if p.endswith(".dist-info/RECORD"))
            rows = {p: (h, n) for p, h, n in csv.reader(io.StringIO(archive.read(record).decode()))}
            for member in archive.namelist():
                leaf = Path(member).name
                if "sboms/" not in member and leaf not in {"LICENSE", "COPYING", "NOTICE"}:
                    continue
                raw = archive.read(member)
                encoded = base64.urlsafe_b64encode(hashlib.sha256(raw).digest()).decode().rstrip("=")
                need(rows[member] == ("sha256=" + encoded, str(len(raw))), "Notice integrity error")
                target = root / "third-party" / (name.split("-")[0] + "-" + name.split("-")[2] + "-" + leaf)
                with target.open("xb") as f:
                    f.write(raw)
                notices[name].append({"wheel_path": member, "copy": target.name, "sha256": sha(raw)})
        need(notices[name], "No notices for " + name)
    evaluate.save(root / "third-party/records.json", notices)


def build(base, wheelhouse, output, source):
    for directory in (ROOT, base, wheelhouse):
        need(not output.resolve().is_relative_to(directory.resolve()), "Output must be outside inputs and checkout")
    need(not output.exists() and not output.is_symlink(), "Choose a new output directory")
    report = verify_delivery(base, source)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        root = Path(tmp) / "kit"
        root.mkdir(mode=0o700)
        for directory in ("app", "cases", "runtime", "third-party"):
            (root / directory).mkdir()
        copy_inputs(base, root, source, report)
        copy_runtime(wheelhouse, root)
        inputs = {p.relative_to(root).as_posix(): digest(p) for p in root.rglob("*")
                  if p.is_file() and "third-party" not in p.relative_to(root).parts}
        evaluate.save(root / "input-digests.json", inputs)
        pins = dict(sorted(source.items()), inputs_sha256=digest(root / "input-digests.json"))
        evaluate.validate(root, pins)
        launcher = (HERE / "evaluate.py").read_text(encoding="utf-8")
        need(launcher.count("SOURCE = None") == 1, "Missing launcher pin slot")
        launcher = launcher.replace("SOURCE = None", "SOURCE = " + json.dumps(pins, indent=4))
        (root / "evaluate.py").write_text(launcher, encoding="utf-8")
        model = evaluate.read(root / "cases/history_exact_numeric.request")
        model["subject"]["rows"]["treat"]["b"] = [["0", "b", "1/2"], ["1", "b", "1/2"]]
        evaluate.save(root / "history-half.json", model)
        viewer.render(root, source, LANE)
        shutil.copyfile(HERE / "README.md", root / "README.md")
        sums = "".join(f"{digest(p)}  {p.relative_to(root).as_posix()}\n"
                       for p in sorted(root.rglob("*")) if p.is_file())
        (root / "SHA256SUMS").write_text(sums, encoding="utf-8")
        root.rename(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--wheelhouse", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--reference", action="store_true", help="Use the retained 378899f8 snapshot")
    for field in REFERENCE:
        parser.add_argument("--" + field.replace("_", "-"))
    args = parser.parse_args()
    source = {k: vars(args)[k] for k in REFERENCE if vars(args)[k] is not None}
    if (args.reference and source) or (not args.reference and len(source) != len(REFERENCE)):
        parser.error("Choose --reference or supply all four expected hashes")
    build(args.delivery, args.wheelhouse, args.output, REFERENCE if args.reference else source)
    print("Private kit SHA256SUMS digest", digest(args.output / "SHA256SUMS"))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError, zipfile.BadZipFile) as exc:
        sys.exit(f"Kit build stopped. {exc}")
