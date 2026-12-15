"""Finite two-player comparison with explicit action, physical and update stages."""
from fractions import Fraction
from itertools import product

from .multiagent_common import parse


OPERATIONS = {
    "player_swap": ("Check primitive player relabeling and compare matched terminal-event margins",
                    ["24.1", "24.2"]),
    "marked_history": ("Compare marked path prefixes and test strict opponent-anchor agreement",
                       ["24.1", "24.3", "24.4"]),
}


def _player(n, action, update):
    return {"action": [action] * n, "update": update * n}


def _swap_example(t):
    own = _player(8, "0", ["0"] * 4)
    other = _player(8, "1/2", ["1"] * 4)
    return {
        "sizes": [2, 2, 2, 1], "actions": [2, 2], "treated": t,
        "players": [own, other] if t == 0 else [other, own],
        "replacement": _player(8, "1", ["0"] * 4),
        "anchors": [_player(8, "1/2", ["0"] * 4)],
        "world": ["0"] * 32,
        "common": (["0", "0", "1", "1"] if t == 0 else ["0", "1", "0", "1"]) * 8,
        "initial": ["1/4"] + (["3/4", "0"] if t == 0 else ["0", "3/4"]) + ["0"] * 5,
        "comparison": [0, 1 if t == 0 else 2], "goal": [5 if t == 0 else 6],
    }


EXAMPLES = {
    "player_swap": {"original": _swap_example(0), "swapped": _swap_example(1), "horizon": 2},
    "marked_history": {
        "model": {"sizes": [1, 1, 2, 1], "actions": [2, 2], "treated": 0,
                  "world": ["0"] * 8, "common": ["0"] * 8, "initial": ["1", "0"],
                  "players": [_player(2, "0", ["0"] * 4), _player(2, "1/2", ["0", "1", "1", "0"])],
                  "replacement": _player(2, "1", ["0"] * 4),
                  "anchors": [_player(2, "1/2", ["0", "1", "0", "1"]),
                              _player(2, "1/2", ["1", "0", "1", "0"])]},
        "word": [[1, 0, 1], [0, 0, 0]],
    },
}


def _atoms(g, players):
    # Sparse law over the sampled joint action and the complete successor.
    result = []
    for i in range(len(g.states)):
        row = {}
        for j, (a, b) in enumerate(g.moves):
            w = i * len(g.moves) + j
            act = players[0].action[i][a] * players[1].action[i][b]
            for k, (c, l, r, x) in enumerate(g.states):
                u = w * g.sizes[3] + x
                mass = (act * g.world[w][x] * g.common[u][c]
                        * players[0].update[u][l] * players[1].update[u][r])
                if mass:
                    row[j, k] = mass
        result.append(row)
    return result


def _profiles(g):
    out = [_atoms(g, g.players)]
    for opponent in (g.players[1 - g.treated], *g.anchors):
        players = (g.replacement, opponent)
        out.append(_atoms(g, players if g.treated == 0 else players[::-1]))
    return out


def _transport(g, h):
    c, l, r, x = g.sizes
    if h.sizes != (c, r, l, x) or h.actions != g.actions[::-1] or h.treated != 1 - g.treated:
        raise ValueError("Swap the private and action carriers and treated player")
    states = [h.states.index((c0, q, p, w)) for c0, p, q, w in g.states]
    moves = [h.moves.index(a[::-1]) for a in g.moves]
    actions = [i * len(moves) + j for i in states for j in moves]
    inputs = [i * x + w for i in actions for w in range(x)]

    def match(raw, swapped, mapping, label):
        if any(v != swapped[j] for v, j in zip(raw, mapping, strict=True)):
            raise ValueError(f"{label} failed player transport")

    match(g.initial, h.initial, states, "Initial law")
    match(g.world, h.world, actions, "Physical row")
    match(g.common, h.common, inputs, "Common update")
    for p, q in zip((*g.players, g.replacement, *g.anchors), (*h.players[::-1], h.replacement, *h.anchors)):
        match(p.action, q.action, states, "Player action")
        match(p.update, q.update, inputs, "Private update")
    if (set(h.goal) != {states[i] for i in g.goal}
            or set(h.comparison) != {states[i] for i in g.comparison}):
        raise ValueError("Transport the goal and all comparison starts")
    return states, moves


def _terminal(g, atoms, horizon):
    values = [int(i in g.goal) for i in range(len(g.states))]
    for _ in range(horizon):
        values = [sum(p * values[j] for (_, j), p in row.items()) for row in atoms]
    return values


def _swap(g, h, horizon):
    states, moves = _transport(g, h)
    scores, mixed = [], []
    for src, dst in zip(_profiles(g), _profiles(h)):
        for i, row in enumerate(src):
            if {(moves[a], states[j]): p for (a, j), p in row.items()} != dst[states[i]]:
                raise ValueError("Marked rows fail intertwining")
        vals = _terminal(g, src, horizon)
        transformed = _terminal(h, dst, horizon)
        if any(vals[i] != transformed[j] for i, j in enumerate(states)):
            raise ValueError("Terminal-event law fails transport")
        scores.append([vals[i] for i in g.comparison])
        mixed.append(str(sum(x * p for x, p in zip(vals, g.initial))))
    closed = [abs(c - b) for b, c in zip(scores[0], scores[1])]
    opened = [abs(o - b) for b, o in zip(scores[0], scores[2])]
    gaps = [abs(c - o) for c, o in zip(scores[1], scores[2])]
    return {"state_map": states, "action_map": moves, "swapped_treated": h.treated,
            "matched_starts": [states[i] for i in g.comparison],
            "matched_scores": [list(map(str, row)) for row in scores], "mixed_scores": mixed,
            "closed_effects": list(map(str, closed)), "open_effects": list(map(str, opened)),
            "adaptation": list(map(str, gaps)), "closed_margin": str(min(closed)),
            "open_margin": str(min(opened)), "margin_distance": str(abs(min(closed) - min(opened))),
            "adaptation_bound": str(max(gaps))}


def _reachable(g, rows):
    seen = {i for i, p in enumerate(g.initial) if p}
    todo = list(seen)
    while todo:
        for _, j in rows[todo.pop()]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return sorted(seen)


def _conflict(values, keys):
    first = {}
    for i, (row, key) in enumerate(zip(values, keys)):
        ref = first.setdefault(key, i)
        if row != values[ref]:
            return [ref, i]
    return None


def _control(g, opponent, keys):
    # Force each treated action, including those absent from the evaluated protocols.
    own, other = g.treated, 1 - g.treated
    tests, domains = [], []
    for i, key in enumerate(keys):
        for a in range(g.actions[own]):
            row = []
            for c, k in sorted(set(keys)):
                mass = Fraction(0)
                for j, move in enumerate(g.moves):
                    if move[own] != a:
                        continue
                    w = i * len(g.moves) + j
                    for x, p in enumerate(g.world[w]):
                        u = w * g.sizes[3] + x
                        mass += opponent.action[i][move[other]] * p * g.common[u][c] * opponent.update[u][k]
                row.append(mass)
            tests.append(row)
            domains.append(key)
    return _conflict(tests, domains)


def _marked(g, word):
    o = 1 - g.treated
    keys = [(s[0], s[o + 1]) for s in g.states]
    marks = list(product(range(g.actions[o]), range(g.sizes[0]), range(g.sizes[o + 1])))
    keyspace = sorted(set(keys))
    profiles = _profiles(g)
    reach = [_reachable(g, matrix) for matrix in profiles]
    reports = []
    for atoms in profiles:
        rows, coarse = [], []
        for source in atoms:
            row = [Fraction(0)] * len(marks)
            marginal = [Fraction(0)] * len(keyspace)
            for (a, j), p in source.items():
                row[marks.index((g.moves[a][o], *keys[j]))] += p
                marginal[keyspace.index(keys[j])] += p
            rows.append(row)
            coarse.append(marginal)

        def prefixes(retain):
            mass, out = g.initial, ["1"]
            for b, c, k in word:
                nxt = [Fraction(0)] * len(mass)
                for i, source in enumerate(atoms):
                    for (a, j), p in source.items():
                        if keys[j] == (c, k) and (not retain or g.moves[a][o] == b):
                            nxt[j] += mass[i] * p
                mass = nxt
                out.append(str(sum(mass)))
            return out

        diagonal = sum(g.initial[i] * p for i, row in enumerate(rows)
                       for (b, _, k), p in zip(marks, row) if b == k)
        reports.append({"mark_rows": [list(map(str, r)) for r in rows],
                        "key_rows": [list(map(str, r)) for r in coarse],
                        "key_fibre_conflict": _conflict(coarse, keys),
                        "marked_prefix": prefixes(True), "key_prefix": prefixes(False),
                        "first_diagonal": str(diagonal)})
    update_keys, common_keys, active = [], [], []
    for i, key in enumerate(keys):
        for a, move in enumerate(g.moves):
            for x, p in enumerate(g.world[i * len(g.moves) + a]):
                if i in reach[0] and p and all(g.players[t].action[i][move[t]] for t in (0, 1)):
                    active.append(len(update_keys))
                common_keys.append(key[0])
                update_keys.append((*key, move[o]))
    common = _conflict(g.common, common_keys)
    checks = []
    base = g.players[o]
    for anchor in g.anchors:
        checks.append({
            "action_conflict": _conflict(anchor.action, keys),
            "update_conflict": _conflict(anchor.update, update_keys),
            "action_disagreement": next((i for i in reach[0] if base.action[i] != anchor.action[i]), None),
            "update_disagreement": next((u for u in active if base.update[u] != anchor.update[u]), None),
        })
    strict = common is None and all(v is None for check in checks for v in check.values())
    different = [i for i in sorted(set(reach[2] + reach[3])) if profiles[2][i] != profiles[3][i]]
    live = {keys[i] for i in reach[0]}
    cylinder = [i for i, key in enumerate(keys) if key in live]
    mismatches = [i for i in cylinder if profiles[2][i] != profiles[3][i]]
    leaks = [[i for i in cylinder if any(keys[j] not in live for _, j in atoms[i])]
             for atoms in profiles[2:]]
    return {"protocols": reports, "baseline_reachable": reach[0],
            "baseline_keys": [list(k) for k in sorted(live)], "key_cylinder": cylinder,
            "open_cylinder_conflicts": mismatches, "open_leak_starts": leaks,
            "supported_updates": active, "common_conflict": common, "anchor_checks": checks,
            "control_conflicts": [_control(g, p, keys) for p in (base, *g.anchors)],
            "strict_obstruction": strict, "open_history_conflicts": different}


def compute(operation: str, subject: dict) -> dict:
    args = parse(operation, subject)
    return _swap(*args) if operation == "player_swap" else _marked(*args)
