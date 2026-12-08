"""Check the complete fixed X1 benchmark against the independently committed tables."""
from fractions import Fraction
from itertools import product

VARIANTS = {"baseline": (False, False), "action": (True, False),
            "update": (False, True), "joint": (True, True)}
TARGETS = {"E": Fraction(5, 12), "L": Fraction(44984685451641390245, 355006278148174557117)}


def state_label(state):
    (i, j), replete = state
    return [i, j, int(replete)]


def occupations(provider, kernel, mode):
    """Identify every closed communicating class; verify its full invariant law."""
    states = provider.STATES
    reach = {s: provider.reachable(kernel, s) for s in states}
    seen, classes = set(), []
    for state in states:
        if state in seen:
            continue
        group = {s for s in reach[state] if state in reach[s]}
        seen.update(group)
        if group != reach[state]:
            continue
        pi = provider.stationary(kernel, group)
        mass = sum(pi[s] for s in group if s[1])
        if (any(p <= 0 for p in pi.values()) or sum(pi.values()) != 1
                or any(sum(p * kernel[s].get(z, 0) for s, p in pi.items()) != pi.get(z, 0)
                       for z in states) or mass != TARGETS[mode]):
            raise ValueError("baseline invariant law or descriptor target mismatch")
        classes.append({"state_indices": [i for i, s in enumerate(states) if s in group],
                        "invariant_mass": [str(pi[s]) for s in states if s in group],
                        "descriptor_replete": str(mass)})
    if not classes:
        raise ValueError("missing closed communicating class")
    recurrent = {i for c in classes for i in c["state_indices"]}
    return {"classes": classes, "transient_indices": sorted(set(range(len(states))) - recurrent)}


def evaluate(provider, golden):
    states = provider.STATES
    order = [state_label(s) for s in states]
    starts = [s for s in states if s[1]]
    if (golden["state_order"] != order or len(order) != 18 or len(starts) != 9
            or golden["table_horizons"] != [0, 1, 2, 3]):
        raise ValueError("fixed comparison domain mismatch")
    models, margins, occupation = {}, {}, {}
    for mode, variant in product(("E", "L"), VARIANTS):
        key = mode + "/" + variant
        kernel = provider.kernel(mode, *VARIANTS[variant])
        models[key] = {
            "matrix": [[str(kernel[s].get(z, 0)) for z in states] for s in states],
            "values": [[str(provider.replete_at(kernel, t, s)) for s in states] for t in range(4)],
        }
        if variant == "baseline":
            occupation[mode] = occupations(provider, kernel, mode)
            continue
        rows = []
        for i, state in enumerate(states):
            if state not in starts:
                continue
            base = models[mode + "/baseline"]["values"][3][i]
            intervened = models[key]["values"][3][i]
            effect = Fraction(intervened) - Fraction(base)
            rows.append({"state": order[i], "baseline": base, "intervened": intervened,
                         "signed_effect": str(effect), "absolute_effect": str(abs(effect))})
        lowest = min(Fraction(row["absolute_effect"]) for row in rows)
        margins[key] = {"rows": rows, "infimum": str(lowest),
                        "attainers": [row["state"] for row in rows
                                      if Fraction(row["absolute_effect"]) == lowest]}
    if models != golden["models"] or margins != golden["margins"]:
        raise ValueError("reconstructed X1 results differ from the committed exact certificate")
    return {"state_order": order, "models": models, "margins": margins,
            "property": golden["property"], "baseline_occupations": occupation}
