"""Finite research calculations with literal request binding and result checks."""
from __future__ import annotations

import argparse
from copy import deepcopy
from functools import lru_cache
from hashlib import sha256
from importlib import import_module
from pathlib import Path
import re
import sys

from ..identity import canonical_bytes

REQUEST = "Permansson.App.ResearchRequest.v1"
RECEIPT = "Permansson.App.ResearchReceipt.v1"
FAMILIES = ("regimes", "survival", "observation", "transport", "games", "control", "multiagent", "projection")
CLAIMS = {"lean_status": "NOT_EXECUTED", "empirical_identification": "NOT_IDENTIFIED",
          "scientific_claims_verified": False, "independent_acceptance": False,
          "release_authorized": False}


@lru_cache(maxsize=1)
def _registry():
    rows = {}
    for family in FAMILIES:
        engine = import_module("." + family, __name__)
        checker = import_module("." + family + "_check", __name__)
        if not engine.OPERATIONS or set(engine.OPERATIONS) != set(engine.EXAMPLES):
            raise ValueError(f"Incomplete example catalogue in {family}")
        for key, (title, items) in engine.OPERATIONS.items():
            if key in rows or not re.fullmatch(r"[a-z][a-z0-9_]{0,62}", key):
                raise ValueError("Invalid or repeated research operation")
            if not title or not isinstance(title, str) or not items or not all(
                    type(ref) is str and ref for ref in items):
                raise ValueError(f"Invalid operation description for {key}")
            rows[key] = (engine, checker, {"family": family, "purpose": title, "paper": list(items)})
    return rows


def catalogue():
    return {key: deepcopy(row[2]) for key, row in sorted(_registry().items())}


def _lookup(key):
    if type(key) is not str or key not in _registry():
        raise ValueError("Unknown research operation. Use --research-list to see available names.")
    return _registry()[key]


def example(key):
    module, _, _ = _lookup(key)
    return {"format": REQUEST, "operation": key, "subject": deepcopy(module.EXAMPLES[key])}


def evaluate(request, raw):
    if (type(request) is not dict or set(request) != {"format", "operation", "subject"}
            or request["format"] != REQUEST or type(request["subject"]) is not dict):
        raise ValueError("Expected a ResearchRequest.v1 with operation and subject")
    key = request["operation"]
    producer, checker, info = _lookup(key)
    normalized = canonical_bytes(request)
    subject = request["subject"]
    result = producer.compute(key, deepcopy(subject))
    if type(result) is not dict:
        raise ValueError("Research result must be an object")
    encoded = canonical_bytes(result)
    if checker.verify(key, deepcopy(subject), result) is not True or encoded != canonical_bytes(result):
        raise ValueError(f"Research result failed independent verification for {key}")
    return {"format": RECEIPT, "operation": key, **info,
            "request_bytes_sha256": sha256(raw).hexdigest(),
            "request_semantic_sha256": sha256(normalized).hexdigest(),
            "result": result, "checked": True, "claims": CLAIMS.copy()}


def replay_all(folder, run):
    """Write all the installed fixtures to a new directory and check each in a fresh worker."""
    folder.mkdir(mode=0o700, parents=False, exist_ok=False)
    cases = {}
    for key in catalogue():
        request, output, replay = (folder / (key + suffix)
                                   for suffix in (".request", ".receipt", ".checked"))
        raw = canonical_bytes(example(key)) + b"\n"
        with request.open('xb') as handle:
            handle.write(raw)
        first = run(request, output)
        second = run(request, replay, output)
        if not second["verified_prior"] or first["receipt_sha256"] != second["receipt_sha256"]:
            raise ValueError(f"Different replay for {key}")
        cases[key] = {"request": sha256(raw).hexdigest(), "receipt": first["receipt_sha256"]}
    return cases


def commands(argv, run):
    parser = argparse.ArgumentParser(prog="permansson-native")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--research-list", action="store_true")
    group.add_argument("--research-example", metavar="OPERATION")
    group.add_argument("--research-all", type=Path, metavar="NEW_DIRECTORY")
    args = parser.parse_args(argv)
    if args.research_list:
        for key, row in catalogue().items():
            print(f"{key}\t{row['family']}\t{', '.join(row['paper'])}\t{row['purpose']}")
    elif args.research_example is not None:
        sys.stdout.buffer.write(canonical_bytes(example(args.research_example)) + b"\n")
    else:
        results = replay_all(args.research_all, run)
        print(f"Verified {len(results)} research examples in {args.research_all}")
    return 0
