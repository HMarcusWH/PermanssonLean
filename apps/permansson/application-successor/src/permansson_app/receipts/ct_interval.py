"""Independent direct-factorial, backward-value replay of a CT interval receipt."""

from fractions import Fraction
from math import factorial

from ..ct_contract import envelope, parse
from ..identity import canonical_bytes


def _scalar(x, n):
    powers = tuple(x**k / factorial(k) for k in range(n + 1))
    first = x**(n + 1) / factorial(n + 1)
    remainder = first * (n + 2) / (n + 2 - x)
    subtotal = sum(powers)
    return powers, remainder, Fraction(1) / (subtotal + remainder), Fraction(1) / subtotal


def verify(request, receipt):
    """Raise on unsupported input; return False for any mismatched wire receipt."""
    s = parse(request)
    if s.kind in {"error", "margin"}:
        limits = []
        for e, d in s.errors:
            _, _, lo, hi = _scalar(s.x * d, s.order)
            limits.append((1 - hi * (1 - e), 1 - lo * (1 - e)))
        lower, upper = limits[0]
        if s.kind == "margin":
            lower = s.margin - limits[0][1] - limits[1][1]
            upper = s.margin - limits[0][0] - limits[1][0]
        details = {"error_budgets": [[str(a), str(b)] for a, b in limits]}
    else:
        powers, rest, low_exp, high_exp = _scalar(s.x, s.order)
        v = tuple(Fraction(int(x)) for x in s.region) if s.region else s.score
        polyscore = Fraction(0)
        for k, coefficient in enumerate(powers):
            polyscore += coefficient * sum(a * b for a, b in zip(s.initial, v))
            if k < s.order:
                v = tuple(
                    sum(row[j] * v[j] for j in range(len(v))) if not s.region or s.region[i]
                    else Fraction(0) for i, row in enumerate(s.kernel)
                )
        tail = min(Fraction(1), rest * high_exp)
        tail_scale = sum(a * b for a, b in zip(s.initial, v)) if s.region else max(s.score)
        score_tail = tail * tail_scale
        lower, upper = low_exp * polyscore, min(Fraction(1), high_exp * polyscore + score_tail)
        if s.kind == "signed_endpoint":
            score_tail = s.score_bound * tail
            lower_scale, upper_scale = (low_exp, high_exp) if polyscore >= 0 else (high_exp, low_exp)
            lower = max(-s.score_bound, polyscore * lower_scale - score_tail)
            upper = min(s.score_bound, polyscore * upper_scale + score_tail)
        details = {"exp_negative": [str(low_exp), str(high_exp)],
                   "poisson_tail_upper": str(tail), "score_tail_upper": str(score_tail),
                   "unnormalized_score_partial": str(polyscore)}
    expected = envelope(s, (lower, upper), details)
    return type(receipt) is dict and canonical_bytes(receipt) == canonical_bytes(expected)


def receive_marginal(receiver, receipt):
    """Fill one marginal-interval port from independently held receiver input.

    The normalized request is the port's value; producer labels cannot change
    its rate, observation, state order, score, threshold or accepted authority.
    Killed/path results and perturbation assumptions need separate path evidence.
    """
    if type(receiver) is not dict or set(receiver) != {"port", "request"}:
        raise ValueError("unsupported receiving port")
    if receiver["port"] != "R7.finite_marginal_interval.candidate.v1":
        raise ValueError("unknown or unqualified receiving authority")
    request = receiver["request"]
    subject = parse(request)
    if subject.kind not in {"endpoint", "signed_endpoint"}:
        raise ValueError("this receiving port accepts end-point scores only")
    if not verify(request, receipt):
        raise ValueError("replay failed for the independently specified receiving subject")
    return {"subject_sha256": subject.digest, "port": receiver["port"],
            "interval": receipt["interval"].copy(),
            "strict_threshold_decision": receipt["strict_threshold_decision"]}
