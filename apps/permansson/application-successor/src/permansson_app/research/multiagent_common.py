"""Finite two-player request grammar. Every scalar encodes the mass of bit 1."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import lcm

from ..finite_world import exact_ratio


@dataclass(frozen=True)
class Player:
    action: tuple
    update: tuple


@dataclass(frozen=True)
class Game:
    sizes: tuple
    actions: tuple
    states: tuple
    moves: tuple
    world: tuple
    common: tuple
    players: tuple
    treated: int
    replacement: Player
    anchors: tuple
    initial: tuple
    comparison: tuple
    goal: tuple


def _keys(x, keys):
    if type(x) is not dict or set(x) != keys:
        raise ValueError(f"Expected exactly {sorted(keys)}")


def _number(x, lo, hi):
    if type(x) is not int or not lo <= x <= hi:
        raise ValueError(f"Expected an integer in {lo}..{hi}")


def _array(x, lo, hi):
    if type(x) is not list or not lo <= len(x) <= hi:
        raise ValueError(f"Expected a list of length {lo}..{hi}")
    return x


def _indices(x, n, k):
    values = _array(x, k, n)
    for i in values:
        _number(i, 0, n - 1)
    if len(set(values)) < len(values):
        raise ValueError("Repeated state")
    return tuple(values)


def _game(x, swap):
    fields = {"sizes", "actions", "world", "common", "players", "treated", "replacement",
              "anchors", "initial"}
    _keys(x, fields | ({"comparison", "goal"} if swap else set()))
    sizes = tuple(_array(x["sizes"], 4, 4))
    actions = tuple(_array(x["actions"], 2, 2))
    for k in sizes + actions:
        _number(k, 1, 2)
    states = tuple(product(*map(range, sizes)))
    moves = tuple(product(*map(range, actions)))
    n, m = len(states), len(moves)
    inputs = n * m * sizes[3]
    denominator = 1

    def table(raw, length, width):
        nonlocal denominator
        rows = []
        for p in _array(raw, length, length):
            v = exact_ratio(p, probability=True)
            denominator = lcm(denominator, v.denominator)
            if denominator.bit_length() > 32:
                raise ValueError("Common denominator exceeds 32 bits")
            if width == 1 and v:
                raise ValueError("Singleton coordinates cannot take value one")
            rows.append((1 - v, v)[:width])
        return tuple(rows)

    def player(item, idx):
        _keys(item, {"action", "update"})
        return Player(table(item["action"], n, actions[idx]),
                      table(item["update"], inputs, sizes[1 + idx]))

    t = x["treated"]
    _number(t, 0, 1)
    count = 1 if swap else 2
    players = tuple(player(p, i) for i, p in enumerate(_array(x["players"], 2, 2)))
    anchors = tuple(player(p, 1 - t) for p in _array(x["anchors"], count, count))
    init = tuple(row[1] for row in table(x["initial"], n, 2))
    if sum(init) != 1:
        raise ValueError("Initial distribution must sum to one")
    comparison = _indices(x["comparison"], n, 2) if swap else ()
    goal = _indices(x["goal"], n, 1) if swap else ()
    return Game(sizes, actions, states, moves, table(x["world"], n * m, sizes[3]),
                table(x["common"], inputs, sizes[0]), players, t, player(x["replacement"], t),
                anchors, init, comparison, goal)


def parse(operation, subject):
    if operation == "player_swap":
        _keys(subject, {"original", "swapped", "horizon"})
        _number(subject["horizon"], 1, 8)
        return _game(subject["original"], True), _game(subject["swapped"], True), subject["horizon"]
    if operation == "marked_history":
        _keys(subject, {"model", "word"})
        g = _game(subject["model"], False)
        word = []
        for mark in _array(subject["word"], 0, 8):
            bounds = (g.actions[1 - g.treated], g.sizes[0], g.sizes[2 - g.treated])
            for i, k in zip(_array(mark, 3, 3), bounds):
                _number(i, 0, k - 1)
            word.append(tuple(mark))
        return g, tuple(word)
    raise ValueError("Unknown multiagent operation")
