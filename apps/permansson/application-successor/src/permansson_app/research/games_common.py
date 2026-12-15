"""Input grammar for the finite game and two named models."""

from fractions import Fraction
from typing import NamedTuple

from ..finite_world import exact_ratio


def _keys(data, *keys):
    if type(data) is not dict or set(data) != set(keys):
        raise ValueError(f"expected exactly {keys}")


def _vector(data, length=None):
    if type(data) is not list or (len(data) != length if length is not None else not 1 <= len(data) <= 4):
        raise ValueError("invalid vector length")
    return data


def _index(value, count):
    if type(value) is not int or not 0 <= value < count:
        raise ValueError("index out of range")
    return value


def _number(text):
    value = exact_ratio(text)
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > 24:
        raise ValueError("game inputs accept at most 24 bits per numerator and denominator")
    return value


def _law(data, count):
    row = tuple(_number(x) for x in _vector(data, count))
    if min(row) < 0 or sum(row) != 1:
        raise ValueError("expected a probability vector")
    return row


class State(NamedTuple):
    modes: tuple
    selected: tuple
    outcomes: tuple


def _state(data, count):
    _keys(data, "modes", "selected", "outcomes")
    modes = tuple(tuple(_index(k, 64) for k in _vector(row)) for row in _vector(data["modes"], 2))
    selected = tuple(_index(a, len(m)) for a, m in zip(_vector(data["selected"], 2), modes))
    outcomes = []
    for row in _vector(data["outcomes"], len(modes[0])):
        parsed = []
        for cell in _vector(row, len(modes[1])):
            u, v, p = _vector(cell, 3)
            parsed.append((_number(u), _number(v), _law(p, count)))
        outcomes.append(tuple(parsed))
    return State(modes, selected, tuple(outcomes))


def _pair(data):
    return tuple(_number(x) for x in _vector(data, 2))


def _discount(data):
    beta = _pair(data)
    if not all(0 < x < 1 for x in beta):
        raise ValueError("discounts must lie strictly between zero and one")
    return beta


def parse_resistance(subject):
    _keys(subject, "states", "discount", "stationary")
    raw = _vector(subject["states"])
    states = [_state(s, len(raw)) for s in raw]
    return states, _discount(subject["discount"]), _law(subject["stationary"], len(raw))


def parse_record(subject):
    _keys(subject, "states", "start", "player", "schedule", "region", "event")
    raw = _vector(subject["states"])
    dates = _vector(subject["schedule"])
    if len(raw) > 3 or len(dates) > 3:
        raise ValueError("records support up to three states and three transitions")
    n = len(raw)
    states = [_state(s, n) for s in raw]
    start = _law(subject["start"], n)
    player = _index(subject["player"], 2)
    schedule = []
    for row in dates:
        schedule.append(tuple(None if a is None else _index(a, len(s.modes[player]))
                              for a, s in zip(_vector(row, n), states)))
    region = [_index(x, n) for x in _vector(subject["region"])]
    if len(region) != len(set(region)):
        raise ValueError("duplicate region state")
    date, action = _vector(subject["event"], 2)
    event = (_index(date, len(dates)), _index(action, max(len(s.modes[player]) for s in states)))
    return states, start, player, schedule, set(region), event


def parse_engagement(subject):
    _keys(subject, "benefit", "cost", "half_saturation", "decay", "coupling", "discount", "point")
    _discount(subject["discount"])
    parameters = tuple(_pair(subject[key]) for key in
                       ("benefit", "cost", "half_saturation", "decay", "coupling", "point"))
    for b, c, s, d, a, x in zip(*parameters):
        if not (b > c > 0 and s > 0 and 0 < d < 1 and a > 0 and x >= 0):
            raise ValueError("inadmissible engagement parameters or negative state")
    return parameters


def parse_pricing(subject) -> tuple[Fraction, tuple[int, int]]:
    _keys(subject, "model", "threshold", "replacement")
    if subject["model"] != "BM-FG-TURN-0.005-v0.4":
        raise ValueError("unknown pricing model")
    threshold = _number(subject["threshold"])
    if not 0 <= threshold <= 3:
        raise ValueError("threshold must be on the price range [0,3]")
    r, q = _vector(subject["replacement"], 2)
    return threshold, (_index(r, 601), _index(q, 601))
