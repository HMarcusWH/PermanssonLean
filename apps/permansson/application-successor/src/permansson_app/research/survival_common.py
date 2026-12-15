"""Request grammar for small finite chains, first exits and clocks."""
from math import lcm

from ..finite_world import exact_ratio


_FIELDS = {
    "scoped_switch": {"intervened", "region", "basin", "comparison", "target", "target_basin",
                      "descriptor", "source_true_mass", "target_true_mass", "eta"},
    "poisson_pair": {"region", "rate", "time", "observe", "order", "threshold"},
    "class_entry": {"horizon"},
    "quasi_stationary": {"region", "theta", "horizon", "eta"},
    "exit_restart": {"region", "target", "lag", "horizon"},
    "holding_clock": {"region", "time", "observe", "dwell", "other_dwell"},
    "discounted_clock": {"region", "rate", "discount", "reward"},
    "regenerative_chain": {"residual", "seed", "r", "horizon", "reward"},
    "marked_clock": {"marks", "word", "rate", "discount"},
}


def _array(x, low, high):
    if type(x) is not list or not low <= len(x) <= high:
        raise ValueError(f"Expected an array of length {low}..{high}")
    return x


def _index(x, maximum):
    if type(x) is not int or not 0 <= x <= maximum:
        raise ValueError(f"Expected an integer in 0..{maximum}")
    return x


def parse(operation, subject):
    if type(operation) is not str or operation not in _FIELDS:
        raise ValueError("Unknown survival or clock operation")
    keys = {"kernel", "initial"} | _FIELDS[operation]
    if operation == "scoped_switch":
        keys.remove("initial")
    if type(subject) is not dict or set(subject) != keys:
        raise ValueError(f"Expected exactly {sorted(keys)}")
    n = len(_array(subject["kernel"], 1, 4 if operation == "holding_clock" else 6))
    states = range(n)
    denominator = 1

    def number(x, probability=False):
        nonlocal denominator
        q = exact_ratio(x, probability=probability)
        denominator = lcm(denominator, q.denominator)
        if str(q) != x or abs(q) > 10000 or denominator.bit_length() > 32:
            raise ValueError("Use reduced values of magnitude <=10000 with a 32-bit common denominator")
        return q

    def vector(v, *, law=False, probability=False):
        out = [number(x, law or probability) for x in _array(v, n, n)]
        if law and sum(out) != 1:
            raise ValueError("Each probability law must sum to one")
        return out

    def matrix(m, *, marked=False):
        return [vector(row, law=not marked, probability=True) for row in _array(m, n, n)]

    k = matrix(subject["kernel"])
    data = {"kernel": k}
    if "initial" in keys:
        data["initial"] = vector(subject["initial"], law=True)
    for key in ("region", "target", "basin", "comparison", "target_basin"):
        if key in keys:
            group = [_index(x, n - 1) for x in _array(subject[key], 1, n)]
            if group != sorted(set(group)):
                raise ValueError("Use strictly increasing state indices")
            data[key] = group
    if "initial" in keys and "region" in keys and any(data["initial"][i] and i not in data["region"] for i in states):
        raise ValueError("Initial mass outside the region")
    if "target" in keys and set(data["target"]).intersection(data["region"]):
        raise ValueError("Restart target must be outside the origin")
    if operation == "scoped_switch":
        for subset, superset in (("basin", "region"), ("comparison", "basin"), ("target_basin", "target")):
            if len(data[subset]) < 2 or not set(data[subset]) <= set(data[superset]):
                raise ValueError(f"{subset} must contain at least two states within {superset}")
        bits = _array(subject["descriptor"], n, n)
        if any(type(x) is not bool for x in bits):
            raise ValueError("A Boolean descriptor is required on each state")
        data.update(descriptor=bits, intervened=matrix(subject["intervened"]))
    for key in ("horizon", "lag"):
        if key in keys:
            data[key] = _index(subject[key], 16)
    for key in ("theta", "eta", "r", "source_true_mass", "target_true_mass", "threshold"):
        if key in keys:
            data[key] = number(subject[key], True)
    for key in ("rate", "discount"):
        if key in keys:
            data[key] = number(subject[key])
            if data[key] <= 0:
                raise ValueError("Clock and discount rates must be positive")
    if "reward" in keys:
        data["reward"] = vector(subject["reward"])
    if "r" in keys:
        residual, seed, r = matrix(subject["residual"]), vector(subject["seed"], law=True), data["r"]
        if r == 1 or any(k[i][j] != r * residual[i][j] + (1 - r) * seed[j]
                         for i in states for j in states):
            raise ValueError("Require K = r R + (1-r) seed on every row with r < 1")
        data.update(residual=residual, seed=seed)
    if "time" in keys:
        t = number(subject["time"])
        if operation == "poisson_pair":
            order = _index(subject["order"], 10)
            if data["rate"] * t >= order + 2:
                raise ValueError("Require rate times time strictly below order + 2")
            data["order"] = order
        else:
            for key in ("dwell", "other_dwell"):
                d = vector(subject[key])
                if t < 0 or min(d) <= 0 or t // min(d) > 6:
                    raise ValueError("Require time >= 0, positive dwell and at most six possible arrivals")
                data[key] = d
        observe = number(subject["observe"])
        if not 0 <= observe <= t:
            raise ValueError("Require 0 <= observe <= time")
        data.update(time=t, observe=observe)
    if "marks" in keys:
        marks = [matrix(m, marked=True) for m in _array(subject["marks"], 1, 4)]
        if any(sum(m[i][j] for m in marks) != k[i][j] for i in states for j in states):
            raise ValueError("Summing mark subkernels must recover the given kernel")
        word = [_index(x, len(marks) - 1) for x in _array(subject["word"], 0, 16)]
        data.update(marks=marks, word=word)
    return data
