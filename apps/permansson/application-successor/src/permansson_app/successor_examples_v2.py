"""List and replay installed examples with the same request bytes as the installer.

The command reads only the bundled catalogue. Each computation and replay uses
the single-worker candidate entry point. A summary is published after all
selected cases agree. Compilation and external providers remain separate.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from importlib.resources import files
import json
from pathlib import Path
import re
import sys

from .candidate_registry_v2 import registry
from .errors import AppError
from .strict_json import MAX_BYTES, strict_loads, strict_read
from .successor_candidate_v2 import REQUEST, RECEIPT_LIMIT, run


def literal(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("utf-8")


def catalog():
    data = files("permansson_app").joinpath("data")
    declared = strict_loads(data.joinpath("successor_candidate_registry.v2.json").read_bytes())
    if literal(declared) != literal(registry()):
        raise ValueError("installed registry differs from candidate dispatch")
    bundle = strict_loads(data.joinpath("successor_candidate_examples.v2.json").read_bytes(),
                          max_bytes=4 * 1024 * 1024)
    if (type(bundle) is not dict or set(bundle) != {"format", "cases"} or
            bundle["format"] != "Permansson.App.SuccessorCandidateExamples.v2" or
            type(bundle["cases"]) is not dict or not 1 <= len(bundle["cases"]) <= 256):
        raise ValueError("invalid packaged catalogue")
    cases = bundle["cases"]
    expected = {(p, m) for p, row in declared["profiles"].items() for m in row["modes"]}
    seen = set()
    for key, req in cases.items():
        if (not re.fullmatch("[a-z][a-z0-9_]{0,100}", key) or type(req) is not dict or
                set(req) != {"format", "profile", "mode", "subject"} or req["format"] != REQUEST or
                type(req["profile"]) is not str or type(req["mode"]) is not str or
                type(req["subject"]) is not dict or len(literal(req)) > MAX_BYTES):
            raise ValueError("invalid packaged example")
        seen.add((req["profile"], req["mode"]))
    if seen != expected:
        raise ValueError("catalogue does not match the registered profile and mode combinations")
    return cases


def replay(output, name=None):
    cases = catalog()
    if name is not None and name not in cases:
        raise ValueError("unknown packaged example")
    keys = sorted(cases) if name is None else [name]
    folder = Path(output)
    folder.mkdir(mode=0o700)
    rows = {}
    for key in keys:
        request, first, second = (folder / (key + suffix) for suffix in (".request", ".receipt", ".checked"))
        raw = literal(cases[key])
        with request.open("xb") as f:
            f.write(raw)
        initial = run(request, first)
        repeated = run(request, second, first)
        content, receipt = strict_read(first, max_bytes=RECEIPT_LIMIT)
        check, _ = strict_read(second, max_bytes=RECEIPT_LIMIT)
        digest = sha256(content).hexdigest()
        if (content != check or request.read_bytes() != raw or
                initial["receipt_sha256"] != digest or repeated["receipt_sha256"] != digest or
                repeated["verified_prior"] is not True or
                receipt["request_bytes_sha256"] != sha256(raw).hexdigest() or
                receipt["profile"] != cases[key]["profile"] or receipt["mode"] != cases[key]["mode"] or
                receipt["status"]["lean_execution"] != "NOT_EXECUTED" or
                any(v is not False for v in receipt["authority"].values())):
            raise ValueError("inconsistent packaged example replay: " + key)
        rows[key] = {"profile": receipt["profile"], "mode": receipt["mode"],
                     "request_bytes_sha256": receipt["request_bytes_sha256"],
                     "receipt_bytes_sha256": digest}
        if "generated_source" in receipt:
            source = receipt["generated_source"].encode("utf-8")
            if sha256(source).hexdigest() != receipt["generated_source_sha256"]:
                raise ValueError("receiving source digest differs")
            with (folder / (key + ".lean")).open("xb") as f:
                f.write(source)
            rows[key]["generated_source_sha256"] = receipt["generated_source_sha256"]
    summary = {"format": "Permansson.App.PackagedExampleReplay.v2", "cases": rows,
               "profile_count": len({r["profile"] for r in rows.values()}),
               "complete_catalogue": len(keys) == len(cases), "lean_execution": "NOT_EXECUTED",
               "release_authorized": False, "installed_qualification": False}
    # Publish only a complete, flushed summary. A failed attempt retains diagnostics.
    temporary = folder / "summary.partial"
    with temporary.open("xb") as f:
        f.write(literal(summary))
    temporary.rename(folder / "summary.json")
    return summary


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--all", action="store_true")
    mode.add_argument("--case", metavar="NAME")
    cli.add_argument("--output", type=Path, help="new directory for requests, receipts and summary")
    args = cli.parse_args(argv)
    if args.list != (args.output is None):
        cli.error("use --output only with --case or --all, where it is required")
    try:
        if args.list:
            for name, row in sorted(catalog().items()):
                print(name, row["profile"], row["mode"], sep="\t")
        else:
            result = replay(args.output, args.case)
            print(f"Replayed {len(result['cases'])} examples across {result['profile_count']} profiles.")
    except (AppError, OSError, ValueError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    sys.exit(main())
