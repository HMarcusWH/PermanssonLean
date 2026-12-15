"""Strict, shared input grammar for bounded rational control calculations."""

from math import lcm, prod
from types import SimpleNamespace

from ..finite_world import exact_ratio


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(obj, names):
    require(type(obj) is dict and obj.keys() == set(names.split()), f"expected {names}")


def size(xs, lo, hi=None):
    require(type(xs) is list and lo <= len(xs) <= (lo if hi is None else hi),
            f"expected an array of length {lo}..{lo if hi is None else hi}")
    return xs


def index(i, length):
    require(type(i) is int and 0 <= i < length, f"expected integer in 0..{length - 1}")
    return i


def indices(xs, n, minimum=0):
    out = tuple(index(i, n) for i in size(xs, minimum, n))
    require(tuple(sorted(set(out))) == out, "indices must be strictly increasing")
    return out


class Reader:
    """One denominator budget for all numerical rows of a request."""
    def __init__(self):
        self.den = 1

    def q(self, text, unit=False):
        x = exact_ratio(text, probability=unit)
        self.den = lcm(self.den, x.denominator)
        require(str(x) == text and x.numerator.bit_length() <= 32 and self.den.bit_length() <= 32,
                "use reduced fractions with 32-bit numerators and common denominator")
        return x

    def law(self, xs, n):
        v = tuple(self.q(p, True) for p in size(xs, n))
        require(sum(v) == 1, "probability row must sum to one")
        return v

    def matrix(self, rows, n):
        return tuple(self.law(r, n) for r in size(rows, n))


def tensor(xs, shape, leaf):
    if not shape:
        return leaf(xs)
    return tuple(tensor(x, shape[1:], leaf) for x in size(xs, shape[0]))


def monitor(d, raw, read):
    n, h, k = d.n, d.horizon, d.k
    require(type(raw) is dict and type(raw.get("kind")) is str, "missing objective kind")
    d.kind = raw["kind"]
    if d.kind == "custom":
        fields(raw, "kind initial updates reward")
        d.m = len(size(size(raw["reward"], n)[0], 1, 6))
        d.reward = tensor(raw["reward"], (n, d.m), read.q)
        d.initial = tensor(raw["initial"], (n,), lambda i: index(i, d.m))
        d.updates = tensor(raw["updates"], (h, d.m, n, k, n), lambda i: index(i, d.m))
        d.danger = ()
        return
    fields(raw, "kind target danger dwell")
    require(d.kind in ("first_entry", "retryable", "avoid", "hit"), "unknown event")
    d.target = indices(raw["target"], n)
    d.danger = indices(raw["danger"], n)
    d.dwell = index(raw["dwell"], min(h, 6) + 1)
    if d.kind == "hit":
        require(not d.dwell and set(d.target).isdisjoint(d.danger),
                "hit requires disjoint goal and danger and dwell zero")
    if d.kind in ("first_entry", "retryable"):
        require(not d.danger, "danger applies only to avoid and hit")
    d.m = d.dwell + 3


def policy(d, raw, read):
    require(type(raw) is dict and type(raw.get("kind")) is str, "missing policy kind")

    def weights(row, y):
        p = read.law(row, d.k)
        require(all(not w or a in d.legal[y] for a, w in enumerate(p)), "illegal control")
        return p

    if raw["kind"] == "schedule":
        fields(raw, "kind rows")
        d.schedule = tuple(tuple(weights(row, y) for y, row in enumerate(size(stage, d.n)))
                           for stage in size(raw["rows"], d.horizon))
        d.histories = None
    else:
        require(raw["kind"] == "history", "unknown policy type")
        fields(raw, "kind choices")
        d.histories = {}
        for choice in size(raw["choices"], 0, 1024):
            fields(choice, "history weights")
            h = tuple(index(x, d.k if i % 2 else d.n)
                      for i, x in enumerate(size(choice["history"], 1, 2 * d.horizon - 1)))
            require(len(h) % 2 and h not in d.histories, "duplicate or incomplete history")
            d.histories[h] = weights(choice["weights"], h[-1])


def patches(s, r):
    fields(s, "baseline patches groups fine coarse comparison horizon scores")
    n = len(size(s["baseline"], 1, 8))
    d = SimpleNamespace(n=n, base=r.matrix(s["baseline"], n), horizon=index(s["horizon"], 13),
                        comparison=indices(s["comparison"], n, 1))
    d.scores = tuple(tuple(r.q(v) for v in size(row, n)) for row in size(s["scores"], 1, 4))
    d.patches = []
    used = set()
    for patch in size(s["patches"], 1, n):
        replacement = {}
        for entry in size(patch, 1, n):
            fields(entry, "state row")
            state = index(entry["state"], n)
            require(state not in used, "row patches must be disjoint")
            used.add(state)
            replacement[state] = r.law(entry["row"], n)
        d.patches.append(replacement)
    m = len(d.patches)
    d.groups = tuple(index(g, m) for g in size(s["groups"], m))
    g = max(d.groups) + 1
    require(set(d.groups) == set(range(g)), "coarse group IDs must be contiguous")
    for name, count in (("fine", m), ("coarse", g)):
        sets = tuple(indices(xs, count) for xs in size(s[name], 1, 32))
        require(sets[0] == () and len(set(sets)) == len(sets),
                "distinct admitted blocks starting with the empty block required")
        setattr(d, name, sets)
    return d


def parse(operation, s):
    reader = Reader()
    if operation == "matrix_lift":
        fields(s, "kernel")
        return reader.matrix(s["kernel"], len(size(s["kernel"], 1, 6)))
    if operation == "patch_regroup":
        return patches(s, reader)
    if operation == "eligible_menu":
        fields(s, "baseline members descriptor target_true comparison start horizon")
        n = len(size(s["baseline"], 1, 8))
        d = SimpleNamespace(n=n, base=reader.matrix(s["baseline"], n),
                            members=tuple(reader.matrix(a, n) for a in size(s["members"], 1, 8)),
                            target_true=reader.q(s["target_true"], True),
                            comparison=indices(s["comparison"], n, 1),
                            horizon=index(s["horizon"], 17))
    else:
        extra = {
            "infinite_safety": "safe",
            "phase_blind": "descriptor keys",
            "monitor_control": "objective horizon",
            "history_control": "objective horizon policy",
            "countable_control": "horizon terminal tail threshold",
        }
        require(type(operation) is str and operation in extra, "unknown control operation")
        fields(s, "rows start " + extra[operation])
        n = len(size(s["rows"], 1, 8))
        k = len(size(s["rows"][0], 1, 4))
        d = SimpleNamespace(n=n, k=k)
        d.rows = tensor(s["rows"], (n, k), lambda p: None if p is None else reader.law(p, n))
        d.legal = tuple(tuple(a for a, p in enumerate(row) if p is not None) for row in d.rows)
        require(all(d.legal), "every state needs a legal control")
        if operation in ("infinite_safety", "phase_blind"):
            require(prod(map(len, d.legal)) <= (128 if operation == "phase_blind" else 1024),
                    "too many stationary policies")
            if operation == "infinite_safety":
                d.safe = indices(s["safe"], n)
            else:
                d.keys = tuple(index(i, n) for i in size(s["keys"], n))
        elif operation == "countable_control":
            d.horizon = index(s["horizon"], 17)
            d.terminal = tuple(reader.q(x) for x in size(s["terminal"], n))
            d.threshold = reader.q(s["threshold"])
            tail = s["tail"]
            require(type(tail) is dict and type(tail.get("kind")) is str, "missing tail kind")
            d.kind = tail["kind"]
            if d.kind == "tv_cover":
                fields(tail, "kind radius")
                d.radius = tuple(reader.q(x, True) for x in size(tail["radius"], n))
            else:
                require(d.kind == "approach", "unknown tail model")
                fields(tail, "kind limit")
                d.limit = reader.matrix(tail["limit"], n)
        else:
            d.horizon = index(s["horizon"], 9)
            monitor(d, s["objective"], reader)
            if operation == "history_control":
                policy(d, s["policy"], reader)
    d.start = reader.law(s["start"], n)
    if operation in ("phase_blind", "eligible_menu"):
        d.desc = tuple(size(s["descriptor"], n))
        require(all(type(x) is bool for x in d.desc), "descriptor must be Boolean")
    return d
