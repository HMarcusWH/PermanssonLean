"""Exact receiver-side finite labeled measures for the count-law pilot."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from typing import Mapping


def labels(domain):
    result = tuple(domain)
    if any(type(item) is not str or not item for item in result):
        raise ValueError("labels must be nonempty strings")
    if len(result) != len(set(result)):
        raise ValueError("duplicate domain label")
    return result


@dataclass(frozen=True)
class Probability:
    domain: tuple[str, ...]
    values: tuple[Fraction, ...]

    def __post_init__(self):
        _check_mass(self.domain, self.values)
        if sum(self.values) != 1:
            raise ValueError("probability requires total one")

    def event(self, members):
        members = set(members)
        if not members.issubset(self.domain):
            raise ValueError("event outside domain")
        return sum((p for a, p in zip(self.domain, self.values) if a in members), Fraction())

    def condition(self, members):
        members = set(members)
        mass = self.event(members)
        if not mass:
            return None
        return Probability(self.domain, tuple(
            p / mass if a in members else Fraction() for a, p in zip(self.domain, self.values)
        ))

    def pushforward(self, target, mapping: Mapping):
        target = labels(target)
        if set(mapping) != set(self.domain) or not set(mapping.values()).issubset(target):
            raise ValueError("mapping must be total into the specified target")
        result = dict.fromkeys(target, Fraction())
        for a, p in zip(self.domain, self.values):
            result[mapping[a]] += p
        return Probability(target, tuple(result.values()))

    def through(self, target, rows: Mapping):
        """Apply a total channel; normalize each positive count row independently."""
        target = labels(target)
        if set(rows) != set(self.domain):
            raise ValueError("channel needs every source row")
        result = [Fraction() for _ in target]
        for a, p in zip(self.domain, self.values):
            row = rows[a]
            if type(row) is not CountMeasure or row.domain != target:
                raise ValueError("channel row label mismatch")
            normalized = row.normalized()
            if normalized is None:
                raise ValueError("channel has a zero-total row")
            for i, q in enumerate(normalized.values):
                result[i] += p * q
        return Probability(target, tuple(result))

    def tv(self, other: Probability):
        if other.domain != self.domain:
            raise ValueError("ordered complete domains must agree")
        return sum(abs(p - q) for p, q in zip(self.values, other.values)) / 2

    def as_counts(self):
        denominator = lcm(*(p.denominator for p in self.values))
        rows = tuple((a, int(p * denominator)) for a, p in zip(self.domain, self.values))
        return CountMeasure(self.domain, rows)


def _check_mass(domain, values):
    if type(domain) is not tuple or type(values) is not tuple or labels(domain) != domain:
        raise ValueError("expected immutable ordered domain and entries")
    if len(domain) != len(values) or any(type(p) is not Fraction or p < 0 for p in values):
        raise ValueError("expected one nonnegative exact mass for every label")


@dataclass(frozen=True)
class RawMass:
    domain: tuple[str, ...]
    values: tuple[Fraction, ...]

    def __post_init__(self):
        _check_mass(self.domain, self.values)

    @property
    def total(self):
        return sum(self.values, Fraction())

    def normalized(self):
        total = self.total
        if not total:
            return None
        return Probability(self.domain, tuple(p / total for p in self.values))


@dataclass(frozen=True)
class CountMeasure:
    domain: tuple[str, ...]
    atoms: tuple[tuple[str, int], ...]

    def __post_init__(self):
        if type(self.domain) is not tuple or type(self.atoms) is not tuple:
            raise ValueError("expected immutable domain and atom rows")
        allowed = set(labels(self.domain))
        for row in self.atoms:
            if type(row) is not tuple or len(row) != 2:
                raise ValueError("expected a labeled count pair")
            label, count = row
            if type(label) is not str or label not in allowed or type(count) is not int or count < 0:
                raise ValueError("count row outside declared labeled natural domain")

    def raw(self):
        sums = dict.fromkeys(self.domain, Fraction())
        for a, count in self.atoms:
            sums[a] += count
        return RawMass(self.domain, tuple(sums.values()))

    def normalized(self):
        return self.raw().normalized()
