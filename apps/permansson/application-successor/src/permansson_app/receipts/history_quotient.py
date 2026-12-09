"""Independent exact checker using backward word likelihoods and pair elimination."""

from fractions import Fraction
from itertools import product

from ..history_contract import PROFILE, parse


def _backwards(s, j, word):
    values = {x: Fraction(1) for x in s.states}
    for letter in reversed(word):
        values = {x: sum((p * values[y] for m, y, p in s.rows[j][x] if m == letter),
                         Fraction(0)) for x in s.states}
    return values


def _class_mass(s, j, x, m, block):
    return sum((p for mark, y, p in s.rows[j][x] if mark == m and y in block), Fraction(0))


def _coarsest(s):
    # Retain exactly those candidate pairs that agree on every prior class.
    relation = {(x,y) for x in s.states for y in s.states if s.readouts[x] == s.readouts[y]}
    while True:
        targets = {frozenset(y for y in s.states if (x,y) in relation) for x in s.states}
        signatures = {x: {(j,m,b): _class_mass(s, j, x, m, b)
                          for j in s.labels for m in s.marks for b in targets} for x in s.states}
        refined = {(x,y) for x,y in relation if signatures[x] == signatures[y]}
        if refined == relation:
            return relation
        relation = refined


def _same(actual, expected):
    # JSON booleans and numeric entries are separate wire types.
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return set(actual) == set(expected) and all(_same(actual[k], v) for k,v in expected.items())
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(_same(a,b) for a,b in zip(actual,expected))
    return actual == expected


def check(request, receipt):
    try:
        s = parse(request)
    except (ValueError, TypeError, KeyError, ZeroDivisionError, OverflowError):
        return False
    if type(receipt) is not dict:
        return False
    supports = []
    for target in s.pair:
        values = {x: Fraction(x == target) for x in s.states}
        for _ in range(s.stage):
            values = {x: sum(p*values[y] for _,y,p in s.rows[s.baseline][x]) for x in s.states}
        supports.append(sum(values[x]*s.initial[x] for x in s.states))
    if min(supports) == 0:
        return False
    words = tuple(product(s.marks, repeat=s.horizon))
    delta, laws = Fraction(0), {}
    for j in s.labels:
        cols = [_backwards(s, j, w) for w in words]
        left, right = ([col[x] for col in cols] for x in s.pair)
        # TV is the discrepancy on the maximizing event {w | p(w)>q(w)}.
        delta = max(delta, sum(p-q for p,q in zip(left,right) if p > q))
        laws[j] = [[str(p) for p in left], [str(p) for p in right]]
    relation = _coarsest(s)
    blocks = []
    for state in s.states:
        if not any(state in b for b in blocks):
            blocks.append([x for x in s.states if (state,x) in relation])
    rows = {j: [[str(_class_mass(s,j,b[0],m,d)) for m in s.marks for d in blocks]
                for b in blocks] for j in s.labels}
    expected = {
        "profile": PROFILE, "subject_sha256": s.digest, "stage": s.stage, "horizon": s.horizon,
        "pair_support": list(map(str,supports)), "words": [list(w) for w in words], "laws": laws,
        "max_tv": str(delta), "equal_signature":
            delta == 0 and s.readouts[s.pair[0]] == s.readouts[s.pair[1]],
        "classes": blocks, "readouts": [s.readouts[b[0]] for b in blocks], "quotient_rows": rows,
        "comparison_image": [i for i,b in enumerate(blocks) if any(x in s.comparison for x in b)],
    }
    return _same(receipt, expected)
