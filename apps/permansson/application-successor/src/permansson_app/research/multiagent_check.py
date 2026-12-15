"""Finite two-player consumer using coordinate tuples and opposite time recurrences."""
from collections import defaultdict
from fractions import Fraction
from itertools import product

from ..errors import AppError
from .multiagent_common import parse


def _same(got, expected):
    if type(got) is not type(expected):
        return False
    if type(got) is dict:
        return got.keys() == expected.keys() and all(_same(got[k], expected[k]) for k in expected)
    if type(got) is list:
        return len(got) == len(expected) and all(_same(x, y) for x, y in zip(got, expected))
    return got == expected


def _index(g, state):
    c, p, q, x = state
    _, left, right, world = g.sizes
    return ((c * left + p) * right + q) * world + x


def _atoms(g, players, force=None):
    rows = {}
    for y in g.states:
        i = _index(g, y)
        row = {}
        for a in g.moves:
            r = [players[t].action[i][a[t]] for t in (0, 1)]
            if force is not None:
                r[g.treated] = int(a[g.treated] == force)
            weight = r[0] * r[1]
            if not weight:
                continue
            w = (i * g.actions[0] + a[0]) * g.actions[1] + a[1]
            for x, prob in enumerate(g.world[w]):
                if not prob:
                    continue
                u = w * g.sizes[3] + x
                for c, p, q in product(*map(range, g.sizes[:3])):
                    updates = g.common[u][c] * players[0].update[u][p] * players[1].update[u][q]
                    if updates:
                        row[a, (c, p, q, x)] = weight * prob * updates
        if sum(row.values()) != 1:
            raise ValueError("Invalid history row")
        rows[y] = row
    return rows


def _protocols(g):
    yield g.players
    for other in (g.players[1 - g.treated], *g.anchors):
        yield tuple(g.replacement if i == g.treated else other for i in (0, 1))


def _flip(y):
    c, l, r, x = y
    return c, r, l, x


def _check_inputs(g, h):
    if _flip(g.sizes) != h.sizes or g.actions != tuple(reversed(h.actions)) or g.treated == h.treated:
        raise ValueError("Incompatible players")
    pairs = [(g.players[0], h.players[1]), (g.players[1], h.players[0]),
             (g.replacement, h.replacement), (g.anchors[0], h.anchors[0])]
    for j, state in enumerate(h.states):
        i = _index(g, _flip(state))
        if (g.initial[i] != h.initial[j] or (j in h.goal) != (i in g.goal)
                or (j in h.comparison) != (i in g.comparison)):
            raise ValueError("Mismatched event, starts or initial law")
        for p, q in pairs:
            if p.action[i] != q.action[j]:
                raise ValueError("Mismatched behavior")
        for n, (b, a) in enumerate(h.moves):
            w = (i * g.actions[0] + a) * g.actions[1] + b
            v = j * len(h.moves) + n
            if g.world[w] != h.world[v]:
                raise ValueError("Mismatched physical row")
            for x in range(h.sizes[3]):
                u, t = w * g.sizes[3] + x, v * h.sizes[3] + x
                if g.common[u] != h.common[t] or any(p.update[u] != q.update[t] for p, q in pairs):
                    raise ValueError("Mismatched update")


def _terminal(g, rows, horizon):
    values = []
    for initial in [dict(zip(g.states, g.initial)), *[{g.states[i]: 1} for i in g.comparison]]:
        law = initial
        for _ in range(horizon):
            following = defaultdict(Fraction)
            for y, mass in law.items():
                for (_, z), p in rows[y].items():
                    following[z] += p * mass
            law = following
        values.append(sum(law[g.states[i]] for i in g.goal))
    return values


def _swap(g, h, horizon):
    _check_inputs(g, h)
    state_map = [_index(h, _flip(y)) for y in g.states]
    matched = [state_map[i] for i in g.comparison]
    scores, mixed = [], []
    for p, q in zip(_protocols(g), _protocols(h)):
        rows, other = _atoms(g, p), _atoms(h, q)
        for y, row in other.items():
            if {(a[::-1], _flip(z)): x for (a, z), x in row.items()} != rows[_flip(y)]:
                raise ValueError("Different sampled rows")
        vals, check = _terminal(g, rows, horizon), _terminal(h, other, horizon)
        if vals != [check[0], *[check[1 + h.comparison.index(i)] for i in matched]]:
            raise ValueError("Different property values")
        mixed.append(str(vals[0]))
        scores.append(vals[1:])
    closed, opened, adapt = [], [], []
    for b, c, o in zip(*scores):
        x, y, d = abs(b - c), abs(b - o), abs(c - o)
        if not abs(x - y) <= d <= x + y:
            raise ValueError("Adaptation inequalities failed")
        closed.append(x)
        opened.append(y)
        adapt.append(d)
    gap = abs(min(closed) - min(opened))
    if gap > max(adapt):
        raise ValueError("Unbounded margin displacement")
    return dict(state_map=state_map, action_map=[b * h.actions[1] + a for a, b in g.moves],
                swapped_treated=1 - g.treated, matched_starts=matched,
                matched_scores=[list(map(str, v)) for v in scores], mixed_scores=mixed,
                closed_effects=list(map(str, closed)), open_effects=list(map(str, opened)),
                adaptation=list(map(str, adapt)), closed_margin=str(min(closed)),
                open_margin=str(min(opened)), margin_distance=str(gap), adaptation_bound=str(max(adapt)))


def _reachable(g, matrix):
    seen = {y for y, p in zip(g.states, g.initial) if p}
    for _ in g.states:
        added = {z for y in seen for _, z in matrix[y]}
        if added <= seen:
            break
        seen |= added
    return seen


def _conflict(data, groups):
    for j, value in enumerate(data):
        for i in range(j):
            if groups[i] == groups[j] and data[i] != value:
                return [i, j]
    return None


def _report(g, matrix, word):
    o = 1 - g.treated
    keys = [(s[0], s[o + 1]) for s in g.states]
    labels = list(product(range(g.actions[o]), range(g.sizes[0]), range(g.sizes[o + 1])))
    emissions = {}
    for y, row in matrix.items():
        out = defaultdict(Fraction)
        for (a, z), p in row.items():
            out[(a[o], z[0], z[o + 1]), z] += p
        emissions[y] = out

    def prefix(n, marked):
        mass = dict.fromkeys(g.states, 1)
        for symbol in reversed(word[:n]):
            mass = {y: sum(p * mass[z] for (m, z), p in row.items()
                           if (symbol == m if marked else symbol[1:] == m[1:]))
                    for y, row in emissions.items()}
        return str(sum(p * mass[y] for y, p in zip(g.states, g.initial)))

    marked = [[sum(p for (m, _), p in emissions[s].items() if m == label) for label in labels]
              for s in g.states]
    unmarked = [[sum(p for m, p in zip(labels, row) if m[1:] == k) for k in sorted(set(keys))]
                for row in marked]
    diagonal = sum(g.initial[i] * p for i, y in enumerate(g.states)
                   for (a, z), p in matrix[y].items() if a[o] == z[1 + o])
    return dict(mark_rows=[list(map(str, row)) for row in marked],
                key_rows=[list(map(str, row)) for row in unmarked],
                key_fibre_conflict=_conflict(unmarked, keys),
                marked_prefix=[prefix(n, True) for n in range(len(word) + 1)],
                key_prefix=[prefix(n, False) for n in range(len(word) + 1)],
                first_diagonal=str(diagonal))


def _controls(g, players):
    o = 1 - g.treated
    tables = [_atoms(g, players, a) for a in range(g.actions[g.treated])]
    rows, tags = [], []
    for y in g.states:
        for forced in tables:
            counts = defaultdict(Fraction)
            for (_, z), p in forced[y].items():
                counts[z[0], z[1 + o]] += p
            rows.append(counts)
            tags.append((y[0], y[1 + o]))
    return _conflict(rows, tags)


def _marked(g, word):
    o = 1 - g.treated
    profiles = list(_protocols(g))
    tables = [_atoms(g, p) for p in profiles]
    seen = _reachable(g, tables[0])
    support = sorted(_index(g, state) for state in seen)
    active = set()
    for y in seen:
        for a, z in tables[0][y]:
            w = _index(g, y) * len(g.moves) + g.moves.index(a)
            active.add(w * g.sizes[3] + z[3])
    keys = [(s[0], s[1 + o]) for s in g.states]
    inputs = []
    for u in range(len(g.common)):
        i, a = divmod(u // g.sizes[3], len(g.moves))
        inputs.append((*keys[i], g.moves[a][o]))
    common = _conflict(g.common, [k[0] for k in inputs])
    checks = []
    for p in g.anchors:
        actions = {i for i in support if p.action[i] != g.players[o].action[i]}
        updates = {u for u in active if p.update[u] != g.players[o].update[u]}
        checks.append(dict(action_conflict=_conflict(p.action, keys), update_conflict=_conflict(p.update, inputs),
                           action_disagreement=min(actions, default=None), update_disagreement=min(updates, default=None)))
    ok = common is None and not any(x is not None for row in checks for x in row.values())
    union = _reachable(g, tables[2]) | _reachable(g, tables[3])
    conflicts = sorted(_index(g, y) for y in union if tables[2][y] != tables[3][y])
    live = sorted({keys[i] for i in support})
    cylinder = {s for s in g.states if (s[0], s[o + 1]) in live}
    mismatches = sorted(_index(g, s) for s in cylinder if tables[2][s] != tables[3][s])
    leaks = [sorted({_index(g, s) for s in cylinder for _, z in table[s] if z not in cylinder})
             for table in tables[2:]]
    if ok and (conflicts or mismatches or any(leaks)):
        raise ValueError("Inconsistent anchor certificate")
    return dict(protocols=[_report(g, matrix, word) for matrix in tables],
                baseline_reachable=support, baseline_keys=[list(k) for k in live],
                key_cylinder=sorted(_index(g, s) for s in cylinder),
                open_cylinder_conflicts=mismatches, open_leak_starts=leaks,
                supported_updates=sorted(active), common_conflict=common, anchor_checks=checks,
                control_conflicts=[_controls(g, p) for p in profiles[1:]],
                strict_obstruction=ok, open_history_conflicts=conflicts)


def verify(operation: str, subject: dict, result: dict) -> bool:
    try:
        data = parse(operation, subject)
        expected = _swap(*data) if operation == "player_swap" else _marked(*data)
        return _same(result, expected)
    except (AppError, ValueError, TypeError, KeyError, IndexError):
        return False
