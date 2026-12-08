"""Numeric finite-count correspondence, with independent pointwise checking."""

from fractions import Fraction

from .wire import PERMANSSON, decode, exact_object, native_bytes, sha


def _subject(raw, expected):
    obj = decode(PERMANSSON, raw)
    if obj.get("kind") != "count_measure":
        raise ValueError("count measure required")
    if native_bytes(PERMANSSON, expected) != raw:
        raise ValueError("unexpected count-law subject")
    counts = exact_object(obj)
    return obj, counts


def make_count_receipt(raw, expected):
    obj, counts = _subject(raw, expected)
    mass = counts.raw()
    law = mass.normalized()
    return {"format": "Permansson.Research.CountReceipt.v1", "subject_sha256": sha(raw),
            "labels": obj["labels"], "unit": obj["unit"], "time": obj["time"],
            "total": str(mass.total), "raw_mass": list(map(str, mass.values)),
            "probability": None if law is None else list(map(str, law.values))}


def verify_count_receipt(raw, expected, receipt):
    obj, _ = _subject(raw, expected)
    # Reconstruct by filtering source rows at each declared label, independently
    # of CountMeasure.raw and the emitter's normalization implementation.
    counts = [sum(int(weight) for label, weight in obj["atoms"] if label == a)
              for a in obj["labels"]]
    total = sum(int(weight) for _, weight in obj["atoms"])
    if sum(counts) != total:
        raise ValueError("incomplete count domain")
    claimed = {"format": "Permansson.Research.CountReceipt.v1", "subject_sha256": sha(raw),
               "labels": obj["labels"], "unit": obj["unit"], "time": obj["time"],
               "total": str(total), "raw_mass": [str(n) for n in counts],
               "probability": [str(Fraction(n, total)) for n in counts] if total else None}
    if type(receipt) is not dict or receipt != claimed:
        raise ValueError("count-law correspondence check failed")
    return claimed
