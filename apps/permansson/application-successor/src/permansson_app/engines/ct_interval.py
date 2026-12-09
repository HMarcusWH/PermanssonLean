"""Exact rational forward uniformization candidate and its installed CLI."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from ..ct_contract import envelope, parse
from ..errors import AppError
from ..strict_json import strict_read


def _coefficients(x, order):
    terms = [Fraction(1)]
    for n in range(1, order + 2):
        terms.append(terms[-1] * x / n)
    partial = sum(terms[:-1])
    omitted = terms[-1] / (1 - x / (order + 2))
    exp_lo, exp_hi = 1 / (partial + omitted), 1 / partial
    return terms[:-1], omitted, exp_lo, exp_hi


def _score(s):
    terms, omitted, exp_lo, exp_hi = _coefficients(s.x, s.order)
    if s.region:
        masses = [p if keep else Fraction(0) for p, keep in zip(s.initial, s.region)]
        score = [Fraction(1)] * len(masses)
    else:
        masses, score = list(s.initial), s.score
    partial = Fraction(0)
    for n, term in enumerate(terms):
        partial += term * sum(p * v for p, v in zip(masses, score))
        if n < s.order:
            masses = [
                sum(p * row[j] for p, row in zip(masses, s.kernel))
                if not s.region or s.region[j] else Fraction(0)
                for j in range(len(masses))
            ]
    # The score is in [0,1] and both transition operators are substochastic.
    tail = min(Fraction(1), omitted * exp_hi)
    # For killing, mass that is already lost can never contribute later.
    score_tail = tail * sum(masses) if s.region else tail * max(score)
    if s.kind == "signed_endpoint":
        score_tail = tail * s.score_bound
        endpoints = (exp_lo * partial, exp_hi * partial)
        interval = (max(-s.score_bound, min(endpoints) - score_tail),
                    min(s.score_bound, max(endpoints) + score_tail))
    else:
        interval = (exp_lo * partial, min(Fraction(1), exp_hi * partial + score_tail))
    return (interval, {
        "exp_negative": [str(exp_lo), str(exp_hi)],
        "poisson_tail_upper": str(tail),
        "score_tail_upper": str(score_tail),
        "unnormalized_score_partial": str(partial),
    })


def produce(request):
    s = parse(request)
    if s.kind in {"endpoint", "killed", "signed_endpoint"}:
        interval, details = _score(s)
        return envelope(s, interval, details)
    budgets = []
    for initial_tv, tick_tv in s.errors:
        _, _, lower, upper = _coefficients(s.x * tick_tv, s.order)
        budgets.append((1 - (1 - initial_tv) * upper, 1 - (1 - initial_tv) * lower))
    interval = budgets[0]
    if s.kind == "margin":
        # The interval encloses the *lower-bound expression* m-E0-EJ.
        interval = (s.margin - sum(b[1] for b in budgets), s.margin - sum(b[0] for b in budgets))
    return envelope(s, interval, {"error_budgets": [[str(a), str(b)] for a, b in budgets]})


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("operation", choices=("produce", "verify", "emit-lean"))
    cli.add_argument("request", type=Path)
    cli.add_argument("receipt", type=Path, nargs="?")
    args = cli.parse_args(argv)
    try:
        _, request = strict_read(args.request)
        if args.operation == "produce" and args.receipt is None:
            print(json.dumps(produce(request), indent=2))
            return 0
        if args.operation == "emit-lean" and args.receipt is not None:
            from ..proof.ct_interval_emit import emit_endpoint
            _, receipt = strict_read(args.receipt)
            print(emit_endpoint(request, receipt), end="")
            return 0
        if args.operation == "verify" and args.receipt is not None:
            from ..receipts.ct_interval import verify
            _, receipt = strict_read(args.receipt)
            if verify(request, receipt):
                print("VERIFIED")
                return 0
            raise ValueError("receipt mismatch")
        raise ValueError("verify and emit-lean require a receipt; produce accepts only a request")
    except (ValueError, AppError) as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
