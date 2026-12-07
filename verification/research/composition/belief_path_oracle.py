"""Independent literal path oracle for the neutral two-state, two-action R5b slice.

Enumerates observation-only plans and complete hidden words, not Bellman or
posterior recursion. The current state is observed BEFORE each action. No
transition occurs at the initial observation. All quantities are exact.
"""
from fractions import Fraction
from itertools import product

ZERO, ONE = Fraction(0), Fraction(1)


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _probability_row(row, n):
    _require(type(row) is tuple and len(row) == n and
             all(type(x) is Fraction and ZERO <= x <= ONE and
                 max(x.numerator.bit_length(), x.denominator.bit_length()) <= 64
                 for x in row) and sum(row, ZERO) == ONE, "invalid probability row")


def check_inputs(prior, observations, kernels, reward):
    _probability_row(prior, 2)
    _require(type(observations) is tuple and len(observations) == 2,
             "expected two observation rows")
    for row in observations:
        _probability_row(row, 3)
    _require(type(kernels) is tuple and len(kernels) == 2, "expected two actions")
    for matrix in kernels:
        _require(type(matrix) is tuple and len(matrix) == 2, "invalid action matrix")
        for row in matrix:
            _probability_row(row, 2)
    _require(type(reward) is tuple and len(reward) == 2 and
             all(type(x) is Fraction for x in reward) and reward == (ONE, ZERO),
             "fixed terminal indicator required")


def histories(observations):
    # A globally impossible observation has no contribution for any hidden law.
    alphabet = tuple(o for o in range(3) if any(row[o] for row in observations))
    return alphabet, tuple((o,) for o in alphabet) + tuple(product(alphabet, repeat=2))


def path_law(prior, observations, kernels, choose):
    """Sum every complete physical path and two pre-action readouts."""
    out = [ZERO, ZERO]
    for x0, x1, x2 in product(range(2), repeat=3):
        for o0, o1 in product(range(3), repeat=2):
            a0, a1 = choose((o0,)), choose((o0, o1))
            _require(type(a0) is int and type(a1) is int and a0 in (0, 1) and a1 in (0, 1),
                     "policy must select action indices")
            out[x2] += (prior[x0] * observations[x0][o0] * kernels[a0][x0][x1] *
                        observations[x1][o1] * kernels[a1][x1][x2])
    _require(sum(out, ZERO) == ONE, "literal path law is not normalized")
    return tuple(out)


def analyze(prior, observations, kernels, reward, selected):
    check_inputs(prior, observations, kernels, reward)
    alphabet, words = histories(observations)
    _require(type(selected) is dict and set(selected) == set(words), "incomplete observation policy")
    def law_for(plan):
        return path_law(prior, observations, kernels, lambda h: plan.get(h, 0))
    def value(law):
        return sum((p * r for p, r in zip(law, reward)), ZERO)
    realized = law_for(selected)
    optimum = max(value(law_for(dict(zip(words, actions))))
                  for actions in product(range(2), repeat=len(words)))
    blind = max(value(path_law(prior, observations, kernels, lambda h: seq[len(h)-1]))
                for seq in product(range(2), repeat=2))
    initial = tuple(sum((prior[x] * observations[x][o] for x in range(2)), ZERO)
                    for o in range(3))
    return {"law": realized, "selected_value": value(realized), "optimum": optimum,
            "blind": blind, "gain": optimum - blind, "initial_observation_law": initial,
            "complete_plans": 2 ** len(words), "blind_plans": 4,
            "positive_alphabet_size": len(alphabet)}
