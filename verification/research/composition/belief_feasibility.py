"""Staged finite hidden-support feasibility; exact unnormalized flow, no release.

This reference recurrence uses literal controlled rows, not source alpha. The
separate path oracle in the tests enumerates complete deterministic plans.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache


@dataclass(frozen=True)
class FiniteProblem:
    prior: tuple
    rows: tuple  # action, source, successor
    likelihood: tuple  # state, observation
    menus: tuple  # state, admitted action indices
    reward: tuple
    horizon: int

    def __post_init__(self):
        if any(type(v) is not tuple for v in (self.prior, self.rows, self.likelihood, self.menus, self.reward)):
            raise ValueError('immutable tuple inputs required')
        n, a = len(self.prior), len(self.rows)
        if not (1 <= n <= 6 and 1 <= a <= 3 and type(self.horizon) is int
                and 0 <= self.horizon <= 3):
            raise ValueError('unsupported finite scope')
        if len(self.likelihood) != n or len(self.menus) != n or len(self.reward) != n:
            raise ValueError('incomplete state inventory')
        o = len(self.likelihood[0])
        if not 1 <= o <= 3:
            raise ValueError('observation inventory')
        def stochastic(row, length):
            if (type(row) is not tuple or len(row) != length or
                    any(type(v) is not Q or v < 0 for v in row) or sum(row) != 1):
                raise ValueError('invalid stochastic row')
        stochastic(self.prior, n)
        for row in self.likelihood:
            stochastic(row, o)
        for matrix in self.rows:
            if type(matrix) is not tuple or len(matrix) != n:
                raise ValueError('incomplete controlled rows')
            for row in matrix:
                stochastic(row, n)
        for menu in self.menus:
            if (type(menu) is not tuple or not menu or len(set(menu)) != len(menu) or
                    any(type(c) is not int or not 0 <= c < a for c in menu)):
                raise ValueError('invalid source menu')
        if any(type(v) is not Q for v in self.reward):
            raise ValueError('nonrational reward')
        if any(max(v.numerator.bit_length(), v.denominator.bit_length()) > 128
               for v in (*self.prior, *self.reward, *(v for row in self.likelihood for v in row),
                         *(v for matrix in self.rows for row in matrix for v in row))):
            raise ValueError('rational input exceeds scope')


def analyze(p):
    n, a, o = len(p.prior), len(p.rows), len(p.likelihood[0])

    def observe(g, j):
        return tuple(g[i]*p.likelihood[i][j] for i in range(n))

    def advance(g, c):
        return tuple(sum((g[i]*p.rows[c][i][k] for i in range(n)), Q(0)) for k in range(n))

    def allowed(g):
        return tuple(c for c in range(a) if all(not g[i] or c in p.menus[i] for i in range(n)))

    @lru_cache(maxsize=8192)
    def complete(g, h):
        if not any(g):
            return Q(0)  # impossible observations do not impose new obligations
        if h == 0:
            return sum((g[i]*p.reward[i] for i in range(n)), Q(0))
        scores = []
        for c in allowed(g):
            parts = [complete(observe(advance(g, c), j), h-1) for j in range(o)]
            if all(v is not None for v in parts):
                scores.append(sum(parts, Q(0)))
        return max(scores) if scores else None

    @lru_cache(maxsize=8192)
    def blind(g, h):
        if h == 0:
            return sum((g[i]*p.reward[i] for i in range(n)), Q(0))
        scores = [blind(advance(g, c), h-1) for c in allowed(g)]
        scores = [v for v in scores if v is not None]
        return max(scores) if scores else None

    branches = tuple(observe(p.prior, j) for j in range(o))
    parts = tuple(complete(g, p.horizon) for g in branches)
    optimum = sum(parts, Q(0)) if all(v is not None for v in parts) else None
    b = blind(p.prior, p.horizon)
    viable = tuple(tuple(c for c in allowed(g) if all(
        complete(observe(advance(g, c), j), p.horizon-1) is not None for j in range(o)))
        if any(g) and p.horizon else () for g in branches)
    return {'optimum': optimum, 'blind': b,
            'gain': optimum-b if optimum is not None and b is not None else None,
            'branch_masses': tuple(sum(g, Q(0)) for g in branches),
            'immediate': tuple(allowed(g) if any(g) and p.horizon else () for g in branches),
            'viable': viable}
