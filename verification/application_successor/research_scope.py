"""Pin reviewed research examples alongside the unchanged V2 catalogue.

Run from the root with --check. Use --write only for an intentional scope change,
then inspect the changed operation, method and receipt lists before committing.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor"
DEST = Path(__file__).with_name("native_release_policy.v2.json")


def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test.id()


def make_policy():
    sys.path.insert(0, str(APP / "src"))
    from permansson_app.identity import canonical_bytes
    from permansson_app.research import catalogue, example
    from permansson_app.successor_candidate_v2 import compute

    policy = json.loads(DEST.with_name("native_release_policy.v1.json").read_bytes())
    policy.update(format="Permansson.App.NativeReleasePolicy.v2", version="0.4.0",
                  scope="successor-native.v2")
    policy["limitations"].append(
        "ResearchRequest.v1 adds bounded model calculations and result checks. "
        "The predicates are conditional on the supplied data and declared hypotheses. "
        "The release does not establish a general GR or PR decision procedure.")
    operations = catalogue()
    for name in operations:
        raw = canonical_bytes(example(name)) + b"\n"
        receipt = canonical_bytes(compute(raw)) + b"\n"
        operations[name].update(request=sha256(raw).hexdigest(),
                                receipt=sha256(receipt).hexdigest())
    loader = unittest.TestLoader()
    tests = loader.discover(str(APP / "tests"), pattern="test_research_*.py")
    if loader.errors:
        raise ValueError(loader.errors)
    policy["research_operations"] = operations
    policy["research_methods"] = sorted(flatten(tests))
    return json.dumps(policy, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    content = make_policy()
    if args.write:
        DEST.write_text(content, encoding="utf-8")
    elif DEST.read_bytes() != content.encode():
        raise SystemExit("The approved operations, examples, results or methods differ.")
    print("Research policy matches the source catalogue and test inventory.")
