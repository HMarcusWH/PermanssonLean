"""Finite two-player reference games and transport of a prefix-survival margin."""
from fractions import Fraction
from itertools import product

from ..finite_world import compare_strategic_intervention, exact_ratio, induced_kernel, parse_finite_world
from ..identity import rational_text, semantic_identity
from .cq1 import _states, killed_survival

FORMAT = "Permansson.Research.EquilibriumTransport.v1"


def parse(subject):
    fields = {"format", "reference", "intervention", "approximate", "approximate_intervention",
              "game", "comparison", "property_set", "horizon"}
    if type(subject) is not dict or set(subject) != fields or subject["format"] != FORMAT:
        raise ValueError("invalid R6 subject")
    worlds = tuple(parse_finite_world(subject[key]) for key in
                   ("reference", "intervention", "approximate", "approximate_intervention"))
    ref, treated, approx, changed = worlds
    compare_strategic_intervention(ref, treated, "alpha")
    compare_strategic_intervention(approx, changed, "alpha")
    if (ref.strategic, ref.world, ref.actions, ref.feasible) != (
            approx.strategic, approx.world, approx.actions, approx.feasible):
        raise ValueError("reference and approximation must have the same labeled domains")
    if any(set(row) != set(ref.actions) for row in ref.feasible.values()):
        raise ValueError("the candidate game requires all joint moves to be feasible")
    states = tuple(product(ref.strategic, ref.world))
    if len(states) > 12:
        raise ValueError("at most 12 joint states")
    comparison = _states(subject["comparison"], states, "comparison", minimum=2)
    region = _states(subject["property_set"], states, "property_set")
    horizon = subject["horizon"]
    if type(horizon) is not int or not 0 <= horizon <= 16:
        raise ValueError("transition count must lie in 0..16")
    g = subject["game"]
    if type(g) is not dict or set(g) != {"row_actions", "column_actions", "row_payoff",
                                        "column_payoff", "row_policy", "column_policy", "epsilon"}:
        raise ValueError("missing literal reference game")
    for labels in (g["row_actions"], g["column_actions"]):
        if type(labels) is not list or not 1 <= len(labels) <= 6 or any(
                type(k) is not str or not k.isascii() or not k.isalpha() for k in labels
        ) or len(set(labels)) != len(labels):
            raise ValueError("invalid actor action labels")
    names = tuple(f"{a}_{b}" for a,b in product(g["row_actions"], g["column_actions"]))
    if ref.actions != names:
        raise ValueError("joint action names must follow row-player then column-player order")
    def policy(key, size):
        raw = g[key]
        if type(raw) is not list or len(raw) != size:
            raise ValueError("reference policy has the wrong size")
        row = tuple(exact_ratio(q, probability=True) for q in raw)
        if sum(row) != 1:
            raise ValueError("reference policy must sum to one")
        return row
    p = policy("row_policy", len(g["row_actions"]))
    q = policy("column_policy", len(g["column_actions"]))
    joint = tuple(a*b for a,b in product(p,q))
    if any(row != joint for row in ref.alpha.values()):
        raise ValueError("reference joint law differs from the checked independent profile")
    def payoff(key):
        raw = g[key]
        if type(raw) is not list or len(raw) != len(p) or any(
                type(row) is not list or len(row) != len(q) for row in raw):
            raise ValueError("payoffs use global row/column coordinates")
        return tuple(tuple(exact_ratio(value) for value in row) for row in raw)
    eps = exact_ratio(g["epsilon"])
    if eps < 0:
        raise ValueError("epsilon must be nonnegative")
    return worlds, states, comparison, region, horizon, (p, q, payoff("row_payoff"), payoff("column_payoff"), eps)


def produce(subject):
    worlds, states, starts, region, horizon, game = parse(subject)
    p,q,R,C,eps = game
    row_scores = [sum(x*y for x,y in zip(row,q)) for row in R]
    col_scores = [sum(x*y for x,y in zip(col,p)) for col in zip(*C)]
    regrets = [max(scores)-sum(x*y for x,y in zip(scores,policy))
               for scores,policy in ((row_scores,p),(col_scores,q))]
    if max(regrets) > eps:
        raise ValueError("reference equilibrium fails in original payoff units")

    legs = []
    for left,right in ((worlds[0],worlds[2]), (worlds[1],worlds[3])):
        budget = {}
        for role in ("alpha","P","U"):
            a,b = getattr(left,role),getattr(right,role)
            budget[role] = max(sum(abs(x-y) for x,y in zip(a[i],b[i]))/2 for i in a)
        retained = (1-budget["alpha"])*(1-budget["P"])*(1-budget["U"])
        values = {**budget,"joint":1-retained,"prefix":1-retained**horizon}
        legs.append({k:rational_text(v) for k,v in values.items()})
    values = [killed_survival(induced_kernel(w),states,region,horizon) for w in worlds]
    effects = [[abs(first[states.index(y)]-second[states.index(y)]) for y in starts]
               for first,second in ((values[0],values[1]),(values[2],values[3]))]
    lower = min(effects[0])-sum(Fraction(leg["prefix"]) for leg in legs)
    return {"subject":semantic_identity("R6",subject), "regret_original_units":list(map(rational_text,regrets)),
            "legs":legs, "effects":[{"start":list(y),"reference":rational_text(o),"approximate":rational_text(a)}
                                    for y,o,a in zip(starts,*effects)],
            "lower":rational_text(lower), "positive_transport":lower>0}
