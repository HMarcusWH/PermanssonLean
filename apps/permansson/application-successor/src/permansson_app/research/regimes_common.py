"""Strict request grammar shared by the Boolean regime calculator and verifier."""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
import re

from ..finite_world import FiniteWorld, compare_strategic_intervention, exact_ratio, parse_finite_world


@dataclass(frozen=True)
class Protocol:
    label: str
    target: str
    world: FiniteWorld


@dataclass(frozen=True)
class Study:
    base: FiniteWorld
    members: tuple[Protocol, ...]
    region: tuple[int, ...]
    basin: tuple[int, ...]
    comparison: tuple[int, ...]
    bits: tuple[bool, ...]
    target: Fraction
    observation: tuple[str, ...]
    mixture: tuple[Fraction, ...]


def _keys(x, keys):
    if type(x) is not dict or set(x) != keys:
        raise ValueError(f"Expected exactly {sorted(keys)}")


def _list(x, lo, hi, name):
    if type(x) is not list or not lo <= len(x) <= hi:
        raise ValueError(f"Expected {lo}..{hi} entries for {name}")
    return x


def _label(x):
    if type(x) is not str or not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]{0,31}", x):
        raise ValueError("Invalid observation or intervention label")
    return x


def _world(raw):
    model = parse_finite_world(raw)
    if len(model.strategic) * len(model.world) > 6:
        raise ValueError("At most six joint states")
    # Limit growth of powers of the induced matrix and exact absorption systems.
    denominator = 1
    for table in (model.alpha, model.P, model.U):
        for row in table.values():
            for value in row:
                denominator = lcm(denominator, value.denominator)
                if denominator.bit_length() > 128:
                    raise ValueError("Primitive common denominator exceeds 128 bits")
    return model


def _members(base, items, *, singleton=False):
    found = {}
    for item in _list(items, 1, 4, "family"):
        _keys(item, {"target", "treated"} if singleton else {"label", "target", "treated"})
        label = "singleton" if singleton else _label(item["label"])
        if label in found:
            raise ValueError("Repeated intervention label")
        world = _world(item["treated"])
        compare_strategic_intervention(base, world, item["target"])
        found[label] = Protocol(label, item["target"], world)
    return tuple(found.values())


def _bits(subject, n):
    bits = _list(subject["descriptor"], n, n, "descriptor")
    if any(type(b) is not bool for b in bits):
        raise ValueError("A Boolean is required for every joint state")
    return tuple(bits)


def parse_signatures(subject):
    _keys(subject, {"left", "right", "descriptor"})

    def family(x):
        _keys(x, {"baseline", "family"})
        model = _world(x["baseline"])
        return model, {m.label: m for m in _members(model, x["family"])}

    a, left = family(subject["left"])
    b, right = family(subject["right"])
    if (a.strategic, a.world, a.actions) != (b.strategic, b.world, b.actions):
        raise ValueError("Kernel signatures require the same ordered carriers")
    if set(left) != set(right):
        raise ValueError("Family labels must match bijectively")
    return a, b, left, right, _bits(subject, len(a.strategic) * len(a.world))


def parse_study(operation, subject):
    if operation not in ("regime_boolean", "regime_family"):
        raise ValueError("Unknown Boolean regime operation")
    singleton = operation == "regime_boolean"
    fields = {"baseline", "region", "basin", "comparison", "descriptor",
              "target_true_mass", "observation"}
    _keys(subject, fields | ({"intervention"} if singleton else {"family", "mixture"}))
    model = _world(subject["baseline"])
    n = len(model.strategic) * len(model.world)

    def indices(name):
        group = _list(subject[name], 2, n, name)
        if any(type(i) is not int or not 0 <= i < n for i in group) or len(set(group)) != len(group):
            raise ValueError(f"Repeated or unknown state in {name}")
        return tuple(group)

    region, basin, starts = map(indices, ("region", "basin", "comparison"))
    if not set(starts) <= set(basin) <= set(region):
        raise ValueError("Comparison must lie in the basin and the basin in the region")
    bits = _bits(subject, n)
    obs = _list(subject["observation"], n, n, "observation")
    target = exact_ratio(subject["target_true_mass"], probability=True)
    if singleton:
        members = _members(model, [subject["intervention"]], singleton=True)
        weights = ()
    else:
        members = _members(model, subject["family"])
        m = len(starts)
        weights = tuple(exact_ratio(x, probability=True)
                        for x in _list(subject["mixture"], m, m, "mixture"))
        if sum(weights) != 1:
            raise ValueError("The comparison mixture must have mass one")
    return Study(model, members, region, basin, starts, bits,
                 target, tuple(map(_label, obs)), weights)
