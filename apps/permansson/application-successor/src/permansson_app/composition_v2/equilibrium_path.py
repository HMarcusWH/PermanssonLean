"""Checked R6 for complete bounded finite joint-state-marked prefix scores.

The original typed action/P/U and original-unit game checks are reused. The new
quantity enumerates all declared mark words and all state histories; no sample
of histories stands in for the property. Action marks are outside this profile.
"""
from fractions import Fraction
from itertools import product

from ..engines import equilibrium_transport as original
from ..finite_world import exact_ratio, induced_kernel
from ..identity import canonical_bytes, rational_text, semantic_identity
from ..receipts.equilibrium_transport import verify as check_original

REQUEST = "Permansson.App.EquilibriumMarkedPathRequest.v2"
RECEIPT = "Permansson.App.EquilibriumMarkedPathEvidence.v2"
MAX_PATHS = 8192
MAX_WORDS = 4096
MAX_BITS = 8192
ROLES = ("reference", "intervention", "approximate", "approximate_intervention")


def _bounded(q):
    if max(q.numerator.bit_length(), q.denominator.bit_length()) > MAX_BITS:
        raise ValueError("exact marked-path rational exceeds its bit budget")
    return q


def parse(raw):
    fields = {"format", *ROLES, "game", "comparison", "horizon", "property"}
    if type(raw) is not dict or set(raw) != fields or raw["format"] != REQUEST:
        raise ValueError("invalid versioned marked-path R6 subject")
    # The old route validates all four typed models, action-replacement roles,
    # exact reference joint policy, original-unit game, and complete starts.
    legacy = {key: value for key, value in raw.items() if key != "property"}
    legacy["format"] = original.FORMAT
    legacy["property_set"] = raw["comparison"]
    worlds, states, starts, _, horizon, game = original.parse(legacy)
    prop = raw["property"]
    if type(prop) is not dict or set(prop) != {"marks", "state_marks", "word_scores"}:
        raise ValueError("property requires a fixed state-mark map and complete word score table")
    marks = prop["marks"]
    if (type(marks) is not list or not 1 <= len(marks) <= 8 or
        any(type(m) is not str or not m.isascii() or not m.isalpha() for m in marks) or
        len(set(marks)) != len(marks)):
        raise ValueError("invalid mark alphabet")
    if len(states) ** (horizon + 1) > MAX_PATHS or len(marks) ** (horizon + 1) > MAX_WORDS:
        raise ValueError("complete path or word table exceeds the receiving profile")
    entries = prop["state_marks"]
    if type(entries) is not list or len(entries) != len(states):
        raise ValueError("state-mark map must cover every joint state exactly once")
    marking = {}
    for entry in entries:
        if type(entry) is not dict or set(entry) != {"state", "mark"}:
            raise ValueError("invalid state-mark entry")
        y = entry["state"]
        if type(y) is not list or len(y) != 2 or any(type(a) is not str for a in y):
            raise ValueError("invalid marked state")
        y = tuple(y)
        if y not in states or y in marking or entry["mark"] not in marks:
            raise ValueError("foreign, duplicate or unmarked state")
        marking[y] = entry["mark"]
    expected_words = set(product(marks, repeat=horizon + 1))
    entries = prop["word_scores"]
    if type(entries) is not list or len(entries) != len(expected_words):
        raise ValueError("word scores must enumerate the complete declared word domain")
    scores = {}
    for entry in entries:
        if type(entry) is not dict or set(entry) != {"word", "score"}:
            raise ValueError("invalid word score")
        word = entry["word"]
        if type(word) is not list or any(type(a) is not str for a in word):
            raise ValueError("invalid word")
        word = tuple(word)
        if word not in expected_words or word in scores:
            raise ValueError("foreign or repeated word")
        scores[word] = exact_ratio(entry["score"], probability=True)
    return legacy, worlds, states, starts, horizon, game, tuple(marks), marking, scores


def _path_values(world, states, starts, horizon, marking, scores):
    K = induced_kernel(world)
    index = {y: i for i, y in enumerate(states)}
    values = {}
    for start in starts:
        total = Fraction(0)
        for suffix in product(states, repeat=horizon):
            path = (start, *suffix)
            mass = Fraction(1)
            for left, right in zip(path, path[1:]):
                mass = _bounded(mass * K[index[left]][index[right]])
            score = scores[tuple(marking[y] for y in path)]
            total = _bounded(total + mass * score)
        values[start] = total
    return values


def _primitive_values(world, starts, horizon, marking, scores):
    """Independent forward joint-word propagation through alpha then P then U."""
    result = {}
    for start in starts:
        masses = {(start, (marking[start],)): Fraction(1)}
        for _ in range(horizon):
            following = {}
            for ((s, x), word), mass in masses.items():
                for a, ap in zip(world.actions, world.alpha[s, x]):
                    for xp, wp in zip(world.world, world.P[s, x, a]):
                        for sp, up in zip(world.strategic, world.U[s, x, a, xp]):
                            y = sp, xp
                            key = y, (*word, marking[y])
                            following[key] = _bounded(following.get(key, Fraction(0)) + mass * ap * wp * up)
            masses = following
        result[start] = _bounded(sum((mass * scores[word] for (_, word), mass in masses.items()), Fraction(0)))
    return result


def _result(raw, parsed, reference, values):
    _, _, _, starts, horizon, _, marks, _, scores = parsed
    effects = []
    for y in starts:
        a, b, c, d = (item[y] for item in values)
        effects.append({"start": list(y), "reference_baseline": rational_text(a),
                        "reference_intervention": rational_text(b), "approximate_baseline": rational_text(c),
                        "approximate_intervention": rational_text(d), "reference": rational_text(abs(a-b)),
                        "approximate": rational_text(abs(c-d))})
    margin = min(Fraction(item["reference"]) for item in effects)
    lower = margin - sum(Fraction(leg["prefix"]) for leg in reference["legs"])
    return {"format": RECEIPT, "subject": semantic_identity("R6-MARKED-v2", raw),
            "scope": "COMPLETE_FINITE_JOINT_STATE_MARKED_PREFIX_SCORE", "mark_scope": "FIXED_STATE_FUNCTION",
            "horizon": horizon, "complete_word_count": len(scores), "mark_count": len(marks),
            "regret_original_units": reference["regret_original_units"], "legs": reference["legs"],
            "effects": effects, "reference_margin": rational_text(margin), "lower": rational_text(lower),
            "positive_transport": lower > 0,
            "verification": {"exact_receipt": "PASSED", "native_lean": "NOT_EXECUTED",
                             "regret_implies_policy_distance": False, "production_authority": False}}


def compute(raw, expected=None):
    parsed = parse(raw)
    legacy, worlds, states, starts, horizon, _, _, marking, scores = parsed
    reference = original.produce(legacy)
    if not check_original(legacy, reference):
        raise ValueError("original typed R6 game and role-ledger checker rejected input")
    values = [_path_values(w, states, starts, horizon, marking, scores) for w in worlds]
    result = _result(raw, parsed, reference, values)
    independently = [_primitive_values(w, starts, horizon, marking, scores) for w in worlds]
    if values != independently:
        raise ValueError("independent marked-word propagation disagrees")
    if Fraction(result["lower"]) > min(Fraction(x["approximate"]) for x in result["effects"]):
        raise ValueError("transport inequality failed on the complete comparison domain")
    if expected is not None and canonical_bytes(expected) != canonical_bytes(result):
        raise ValueError("marked-path receipt does not match the receiving recomputation")
    return result


def verify(raw, evidence):
    # A verification call always needs an actual supplied receipt.
    if type(evidence) is not dict:
        return False
    try:
        compute(raw, evidence)
        return True
    except (ValueError, KeyError, TypeError, ArithmeticError):
        return False
