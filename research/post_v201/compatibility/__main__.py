"""Local command-line entry for the research compatibility pilot."""

import argparse
import base64
import json
from pathlib import Path
import sys

from .census import inventory, verify_snapshot
from .count_receipt import make_count_receipt, verify_count_receipt
from .wire import ENCABULATOR, MAX_BYTES, PERMANSSON, exchange, load


def read_bytes(path):
    with Path(path).open("rb") as stream:
        data = stream.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("wire byte limit")
    return data


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    source = commands.add_parser("snapshot")
    source.add_argument("snapshot", choices=inventory())
    source.add_argument("checkout")
    convert = commands.add_parser("exchange")
    for name in ("source_profile", "target_profile"):
        convert.add_argument(name, choices=[PERMANSSON, ENCABULATOR])
    for name in ("count", "verify-count"):
        sub = commands.add_parser(name)
        sub.add_argument("source")
        sub.add_argument("expected")
        if name == "verify-count":
            sub.add_argument("receipt")
    convert.add_argument("source")
    convert.add_argument("expected")
    args = parser.parse_args(argv)
    try:
        if args.command == "snapshot":
            result = verify_snapshot(inventory()[args.snapshot], args.checkout)
        else:
            raw = read_bytes(args.source)
            expected = load(read_bytes(args.expected))
            if args.command == "exchange":
                encoded, witness = exchange(raw, args.source_profile, args.target_profile, expected)
                result = {"witness": witness, "target_base64": base64.b64encode(encoded).decode("ascii")}
            elif args.command == "count":
                result = make_count_receipt(raw, expected)
            else:
                result = verify_count_receipt(raw, expected, load(read_bytes(args.receipt)))
        print(json.dumps(result, allow_nan=False))
    except (OSError, ValueError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    sys.exit(main())
