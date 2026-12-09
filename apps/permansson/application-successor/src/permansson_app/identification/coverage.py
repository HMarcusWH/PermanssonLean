"""Conservative simultaneous confidence sets for fixed-size, labeled categorical IID rows.

For a proposed category probability p and n draws the count has law Binomial(n,p).
Exclude the proposal at k only if its exact count mass is at most alpha/[m(n+1)],
where m is the number of registered row/category pairs. Summing over count values
and then over pairs bounds familywise exclusion by alpha. Within-row category
counts need not be independent. No normal approximation or fitted prior is used.
"""
from fractions import Fraction
from math import comb
import re

MAX_SAMPLES = 1024


def rational(value):
    if type(value) not in (int, str, Fraction):
        raise ValueError("use integers or exact rational strings")
    if isinstance(value, str) and (len(value) > 160 or not re.fullmatch(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?", value)):
        raise ValueError("use bounded integer or rational text")
    return Fraction(value)


def probability(value):
    p = rational(value)
    if not 0 <= p <= 1:
        raise ValueError("probability outside [0,1]")
    return p


def count_mass(n, k, p):
    if type(n) is not int or type(k) is not int or not 0 <= k <= n <= MAX_SAMPLES:
        raise ValueError("invalid categorical count")
    p = probability(p)
    return comb(n, k) * p ** k * (1 - p) ** (n - k)


def accepts_counts(expected, counts, alpha):
    """expected is a mapping of registered row IDs to categorical probability rows."""
    alpha = probability(alpha)
    if not 0 < alpha < 1:
        raise ValueError("alpha must be strictly between zero and one")
    if set(expected) != set(counts) or not expected:
        raise ValueError("data rows must cover the entire registered row set")
    comparisons = sum(len(row) for row in expected.values())
    failures = []
    for row_id, row in expected.items():
        observed = counts[row_id]
        if not isinstance(observed, dict) or set(observed) != set(row) or not row:
            raise ValueError("missing or unknown category")
        if any(type(k) is not int or k < 0 for k in observed.values()):
            raise ValueError("category counts must be nonnegative integers")
        if sum(map(probability, row.values())) != 1:
            raise ValueError("model row must lie in the simplex")
        n = sum(observed.values())
        if n == 0:
            raise ValueError("sampled rows require positive sample size")
        threshold = alpha / (comparisons * (n + 1))
        for category, p in row.items():
            mass = count_mass(n, observed[category], p)
            if mass <= threshold:
                failures.append([row_id, category])
    return failures
