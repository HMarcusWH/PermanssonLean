"""Forward marked-word enumeration and exact finite partition refinement."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from ..history_contract import PROFILE, parse


def _group(states, key):
    groups = {}
    for state in states:
        groups.setdefault(key(state), []).append(state)
    return list(groups.values())


def _totals(s, label, state, classes):
    mass = defaultdict(Fraction)
    for mark, target, weight in s.rows[label][state]:
        mass[mark, classes[target]] += weight
    return tuple(mass[m, i] for m in s.marks for i in range(len(set(classes.values()))))


def _partition(s):
    blocks = _group(s.states, s.readouts.__getitem__)
    while True:
        classes = {state: i for i, block in enumerate(blocks) for state in block}
        keys = {x: (classes[x], tuple(_totals(s, j, x, classes) for j in s.labels))
                for x in s.states}
        new = _group(s.states, keys.__getitem__)
        if new == blocks:
            return blocks, classes
        blocks = new


def _future(s, label, start, words):
    mass = {((),start): Fraction(1)}
    for _ in range(s.horizon):
        updated = defaultdict(Fraction)
        for (prefix, x), p in mass.items():
            for mark, y, weight in s.rows[label][x]:
                updated[prefix+(mark,), y] += p*weight
        mass = updated
    observed = defaultdict(Fraction)
    for (word, _), p in mass.items():
        observed[word] += p
    return [observed[w] for w in words]


def produce(request):
    s = parse(request)
    start = s.initial
    for _ in range(s.stage):
        reached = defaultdict(Fraction)
        for x, p in start.items():
            for _, y, weight in s.rows[s.baseline][x]:
                reached[y] += p*weight
        start = reached
    if any(not start.get(x) for x in s.pair):
        raise ValueError("restart state has zero baseline probability at the common stage")
    words = tuple(product(s.marks, repeat=s.horizon))
    laws = {}
    delta = Fraction(0)
    for j in s.labels:
        left, right = (_future(s, j, x, words) for x in s.pair)
        delta = max(delta, sum(abs(p-q) for p,q in zip(left, right))/2)
        laws[j] = [[str(p) for p in left], [str(p) for p in right]]
    blocks, classes = _partition(s)
    coarse = {j: [[str(p) for p in _totals(s, j, block[0], classes)] for block in blocks]
              for j in s.labels}
    return {
        "profile": PROFILE, "subject_sha256": s.digest, "stage": s.stage, "horizon": s.horizon,
        "pair_support": [str(start[x]) for x in s.pair], "words": [list(w) for w in words],
        "laws": laws, "max_tv": str(delta), "equal_signature":
            delta == 0 and s.readouts[s.pair[0]] == s.readouts[s.pair[1]],
        "classes": blocks, "readouts": [s.readouts[b[0]] for b in blocks],
        "quotient_rows": coarse, "comparison_image": sorted({classes[x] for x in s.comparison}),
    }
