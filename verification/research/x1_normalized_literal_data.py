"""Independent exact checker for the complete X1 literal mutation (R2-A01).

No renderer or compiler-driver imports. A valid row is not necessarily the
row of the declared model. Compare all entries, flags and state ordering.
"""
from fractions import Fraction
import json
import re

FLAGS = {
    (False, False, False): "E/baseline", (False, True, False): "E/action",
    (False, False, True): "E/update", (False, True, True): "E/joint",
    (True, False, False): "L/baseline", (True, True, False): "L/action",
    (True, False, True): "L/update", (True, True, True): "L/joint",
}
STATE_ORDER = [[a, b, x] for a in range(3) for b in range(3) for x in range(2)]
TARGET = ("E/baseline", 0, 0)
EXPECTED = {TARGET: (Fraction(3, 4), Fraction(1, 2)),
            ("E/baseline", 0, 1): (Fraction(1, 4), Fraction(1, 2))}
HEADER = re.compile(r"  \| (true|false), (true|false), (true|false) => !\[")
ROW = re.compile(r"    !\[([^\[\]]+)\](,|\])")
RATIONAL = re.compile(r"-?[0-9]+(?:/[1-9][0-9]*)?")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _unique(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, "duplicate JSON key: " + key)
        obj[key] = value
    return obj


def checked_tables(tables):
    require(isinstance(tables, dict) and set(tables) == set(FLAGS.values()), "wrong model set")
    result = {}
    for name, rows in tables.items():
        require(isinstance(rows, list) and len(rows) == 18, "wrong row count: " + name)
        parsed = []
        for row in rows:
            require(isinstance(row, list) and len(row) == 18, "wrong column count: " + name)
            require(all(isinstance(v, str) and RATIONAL.fullmatch(v) for v in row),
                    "non-rational literal: " + name)
            values = tuple(Fraction(v) for v in row)
            require(all(v >= 0 for v in values) and sum(values) == 1, "nonstochastic row: " + name)
            parsed.append(values)
        result[name] = tuple(parsed)
    return result


def read_certificate(raw):
    cert = json.loads(raw, object_pairs_hook=_unique)
    order = cert["state_order"]
    require(order == STATE_ORDER and all(type(v) is int for row in order for v in row),
            "wrong state order")
    models = cert["models"]
    require(isinstance(models, dict) and set(models) == set(FLAGS.values()), "wrong certificate model set")
    return checked_tables({name: model["matrix"] for name, model in models.items()})


def parse_literal(block):
    """Parse only the bounded, generated complete match expression, strictly."""
    lines = block.splitlines()
    require(len(lines) == 1 + 8 * 19 and lines[0] == "  match learner, restrain, reset with",
            "wrong literal block shape")
    tables = {}
    for offset in range(1, len(lines), 19):
        header = HEADER.fullmatch(lines[offset])
        require(header is not None, "wrong flags")
        name = FLAGS[tuple(v == "true" for v in header.groups())]
        require(name not in tables, "duplicate model flags")
        rows = []
        for i, line in enumerate(lines[offset + 1:offset + 19]):
            m = ROW.fullmatch(line)
            require(m is not None and m.group(2) == ("," if i < 17 else "]"), "wrong literal row")
            rows.append(m.group(1).split(", "))
        tables[name] = rows
    return checked_tables(tables)


def verify_mutation(certificate, original, mutant):
    require(certificate == original, "original literal differs from certificate")
    changes = {(name, i, j): (v, mutant[name][i][j])
               for name, rows in original.items() for i, row in enumerate(rows)
               for j, v in enumerate(row) if v != mutant[name][i][j]}
    require(changes == EXPECTED, "not exactly the specified two-entry change")
    return {"matrices": 8, "rows": 144, "entries": 2592,
            "changed_entries": [{"model": name, "row": i, "column": j,
                                  "old": str(old), "new": str(new)}
                                 for (name, i, j), (old, new) in changes.items()]}
