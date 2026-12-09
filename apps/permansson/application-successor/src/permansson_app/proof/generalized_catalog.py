"""Look up a theorem's registered source reference against user-supplied source bytes."""
from hashlib import sha256
from importlib.resources import files
import json

from ..identity import canonical_bytes


def lookup(subject):
    if (type(subject) is not dict or set(subject) != {"declaration","source_text"} or
            not isinstance(subject["source_text"],str) or not isinstance(subject["declaration"],str)):
        raise ValueError("theorem evidence requires a declaration and the exact UTF-8 module text")
    catalog = json.loads(files("permansson_app").joinpath("data/generalized_theorems.v1.json").read_bytes())
    entry = catalog.get(subject["declaration"])
    if entry is None or sha256(subject["source_text"].encode()).hexdigest() != entry["source_sha256"]:
        raise ValueError("unknown declaration or source bytes differ from registered module")
    return {"declaration":subject["declaration"], "source":entry, "mode":"SOURCE_REFERENCE",
            "instance_proof_executed":False}


def check(subject, result):
    return type(result) is dict and canonical_bytes(lookup(subject)) == canonical_bytes(result)
