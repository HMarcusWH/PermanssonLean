"""Reproduce the fixed Permansson development examples in a fresh offline environment."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import stat
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
# The builder inserts the independently selected digests into the standalone copy.
SOURCE = None
MODULE = "permansson_app.successor_candidate_v2"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(p):
    return json.loads(p.read_bytes())


def save(p, data):
    with p.open("x", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")


def validate(root, source):
    check(source is not None, "Run the launcher from a generated kit")
    m = root / "input-digests.json"
    check(m.is_file() and not m.is_symlink() and digest(m) == source["inputs_sha256"], "Changed input manifest")
    pins = read(m)
    check(len(pins) == 106, "Incomplete inputs")
    for folder in ("cases", "app", "runtime"):
        d = root / folder
        check(not d.is_symlink() and d.is_dir(), "Invalid input folder")
        check({p.relative_to(root).as_posix() for p in d.iterdir()} ==
              {k for k in pins if k.startswith(folder + "/")}, "Unexpected or missing input in " + folder)
    for k, expected in pins.items():
        p = root / k
        check(p.is_file() and not p.is_symlink() and digest(p) == expected, "Input changed " + k)
    wheel, = (root / "app").glob("*.whl")
    check(digest(wheel) == source["wheel_sha256"], "Unexpected application wheel")
    with zipfile.ZipFile(wheel) as z:
        def data(name):
            return json.loads(z.read("permansson_app/data/successor_candidate_" + name + ".v2.json"))
        registry = data("registry")
        examples = data("examples")["cases"]
    for k in ("active_registry_change", "external_process_provider_admission", "production_qualified"):
        check(registry[k] is False, "Unexpected registry authority")
    profiles = registry["profiles"]
    check(len(profiles) == 20 and all(i["provider"] == "permansson_native" and
          i["enforcement"] == "single_worker_no_fork" for i in profiles.values()), "Non-native profile")
    cases = read(root / "cases.json")
    check(set(examples) == set(cases) and len(cases) == 47, "Changed example selection")
    pairs = set()
    for name in cases:
        req = read(root / "cases" / (name + ".request"))
        check(req == examples[name], "Wheel and input differ")
        profile, mode = req["profile"], req["mode"]
        check(mode in profiles[profile]["modes"], "Unregistered mode")
        pairs.add((profile, mode))
    check(len(pairs) == 30 and pairs == {(p, m) for p in profiles for m in profiles[p]["modes"]},
          "Incomplete scope")
    return cases, examples


def validate_receipt(receipt, request_sha, allowed_pairs):
    r = read(receipt)
    check(r["format"] == "Permansson.App.SuccessorCandidateReceipt.v2" and
          (r["profile"], r["mode"]) in allowed_pairs, "Wrong subject")
    check(r["request_bytes_sha256"] == request_sha, "Wrong literal request")
    authority = r["authority"]
    check(set(authority) == {"release_authorized", "production_qualified", "origin_authenticated",
                             "independent_acceptance", "empirical_identification"}
          and all(v is False for v in authority.values()), "Unexpected authority")
    check(r["status"]["lean_execution"] == "NOT_EXECUTED", "Unexpected compiler claim")
    generated = r["mode"] == "receiving_source"
    check(r["status"]["receiving_source"] == ("GENERATED_ONLY" if generated else "NOT_REQUESTED"),
          "Unexpected source status")
    if generated:
        check(hashlib.sha256(r["generated_source"].encode()).hexdigest() == r["generated_source_sha256"],
              "Source mismatch")
    else:
        check("generated_source" not in r and "generated_source_sha256" not in r, "Unexpected source")
    return r["status"]


def run_pair(command, py, request, first, again):
    reports = []
    for target, extra in ((first, []), (again, ["--verify", first])):
        report = json.loads(command(py, "-I", "-B", "-m", MODULE, request, target, *extra))
        check(report["format"] == "Permansson.App.SuccessorCandidateRun.v2"
              and report["verified_prior"] is bool(extra) and report["release_authorized"] is False
              and report["enforcement"] == "single_worker_no_fork"
              and report["receipt_sha256"] == digest(target) and report["receipt_bytes"] == target.stat().st_size,
              "Worker report mismatch")
        reports.append(report)
    check(first.read_bytes() == again.read_bytes(), "Local replay mismatch")
    return reports


def evaluate(names, out, cases, examples, model):
    check(sys.platform == "linux" and platform.machine() == "x86_64" and
          platform.python_implementation() == "CPython" and sys.version_info[:2] in ((3, 12), (3, 13)),
          "Use Linux x86-64 with CPython 3.12 or 3.13")
    check(os.geteuid() != 0, "Use an ordinary unprivileged user")
    check(hasattr(os, "pidfd_open") and os.access("/usr/bin/prlimit", os.X_OK), "Missing worker support")
    ctypes.CDLL("libseccomp.so.2")
    check(not out.resolve().is_relative_to(ROOT), "Use a fresh output directory outside this kit")
    if model is not None:
        info = model.lstat()
        check(stat.S_ISREG(info.st_mode) and info.st_size <= 131072, "Use a bounded regular JSON request")
        # Only the installed worker parses model input.
        model_sha = digest(model)
    out.mkdir(mode=0o700)
    summary = {**SOURCE, "python": platform.python_version(),
               "arch": platform.machine(), "external_providers": False, "lean_executed": False,
               "aggregate_containment_qualified": False, "release_authorized": False, "receipts": {}}
    with tempfile.TemporaryDirectory(prefix="permansson-evaluate-", dir=out) as tmp:
        tmp = Path(tmp)
        env = {"HOME": str(tmp), "PATH": "/usr/bin:/bin", "TMPDIR": str(tmp), "LANG": "C.UTF-8",
               "PIP_CONFIG_FILE": os.devnull, "PIP_DISABLE_PIP_VERSION_CHECK": "1", "PIP_NO_INDEX": "1"}

        def command(*args, timeout=150):
            result = subprocess.run(args, cwd=tmp, stdin=subprocess.DEVNULL, capture_output=True,
                                    env=env, timeout=timeout)
            if result.returncode:
                raise RuntimeError((result.stderr or result.stdout)[-1400:].decode(errors="replace"))
            return result.stdout

        command(sys.executable, "-I", "-B", "-m", "venv", tmp / "env")
        py = tmp / "env/bin/python"
        pip = [py, "-I", "-B", "-m", "pip", "--disable-pip-version-check", "--no-cache-dir"]
        for folder, lock in (("runtime", "requirements-runtime.lock"), ("app", "application.lock")):
            command(*pip, "install", "--no-index", "--no-input", "--no-deps", "--no-compile",
                    "--only-binary=:all:", "--require-hashes", "--find-links", ROOT / folder, "-r", ROOT / lock)
        command(*pip, "check")
        installed = json.loads(command(*pip, "list", "--format=json"))
        summary["installed"] = {p["name"]: p["version"] for p in installed}
        check(summary["installed"]["permansson-application-successor-recovery"] ==
              "0.3.0.dev20261209+g" + SOURCE["head"], "Installed identity mismatch")
        pairs = {(v["profile"], v["mode"]) for v in examples.values()}
        if model is not None:
            result = tmp / "result.json"
            reports = run_pair(command, py, model, result, tmp / "verified.json")
            check(digest(model) == model_sha, "Input changed during execution")
            status = validate_receipt(result, model_sha, pairs)
            validate(ROOT, SOURCE)
            result.rename(out / "result.json")
            summary.update(model_sha256=model_sha, status=status, workers=reports)
        for i, name in enumerate(names, 1):
            request = ROOT / "cases" / (name + ".request")
            reference = ROOT / "cases" / (name + ".receipt")
            result, again = out / (name + ".receipt"), out / (name + ".checked")
            pin = cases[name]
            check(digest(request) == pin["request_bytes_sha256"], "Request changed")
            reports = run_pair(command, py, request, result, again)
            check(result.read_bytes() == reference.read_bytes() and digest(result) == pin["receipt_bytes_sha256"],
                  "Reference mismatch " + name)
            status = validate_receipt(result, pin["request_bytes_sha256"], pairs)
            summary["receipts"][name] = {"sha256": digest(result), "status": status, "workers": reports}
            print(f"{i:2}/{len(names)}  {name}", flush=True)
    validate(ROOT, SOURCE)
    summary["matched"] = len(summary["receipts"])
    summary["all_47_matched"] = set(summary["receipts"]) == set(cases)
    save(out / "summary.json", summary)
    label = "Local model replayed" if model else f"{len(names)} matched"
    print(f"{label}. Private evaluation only. Results in {out}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--list", action="store_true", help="Verify inputs and list fixed selections")
    selection.add_argument("--case", help="Run one listed case ID. The default runs all 47.")
    selection.add_argument("--model", type=Path, help="Run and verify a local v2 request without a reference")
    parser.add_argument("--output", type=Path, help="New directory outside the extracted kit")
    args = parser.parse_args()
    cases, examples = validate(ROOT, SOURCE)
    if args.list:
        if args.output:
            parser.error("--list takes no --output")
        for name, row in sorted(examples.items()):
            print(f"{name:44} {row['profile']:27} {row['mode']}")
        return
    if not args.output or (args.case is not None and args.case not in cases):
        parser.error("Choose an existing case ID and a new --output folder. See --list.")
    names = [args.case] if args.case else sorted(cases)
    model = args.model.absolute() if args.model else None
    evaluate([] if model else names, args.output.absolute(), cases, examples, model)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, RuntimeError, subprocess.SubprocessError) as e:
        sys.exit(f"Evaluation stopped. No passing summary was issued. {e}")
