"""Exact marked histories of the selected complete finite observation policy.

The monitor is part of the hidden product before each observation is filtered.
It records a declared event; it does not change admissibility or the terminal
objective. Policy feasibility and optimization are the complete I15 problem.
Every output atom retains the original hidden path, observations and actions.
No observation quotient, IID sampling law, or external proof is inferred.
"""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product

from ..composition_v2.belief import compute as belief_compute, normalized_request
from ..engines.belief_tree import parse_belief_tree
from ..errors import AppError
from ..identity import canonical_bytes
from .finite_law_v2 import compute as law_compute, REQUEST as LAW_REQUEST
from .typed_exchange_v2 import OBJECT, exact_object

REQUEST = "Permansson.App.ObservationHistoryRequest.v2"
RECEIPT = "Permansson.App.ObservationHistoryEvidence.v2"
CHRONOLOGY = "observe_current_then_action_then_P_then_U_then_monitor"
MAX_BYTES = 512 * 1024
MAX_ATOMS = 40000
MAX_OUTPUT = 64 * 1024 * 1024
MAX_BITS = 8192


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _text(value):
    value = Fraction(value)
    _require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= MAX_BITS,
             "marked-history exact arithmetic allowance exceeded")
    return str(value)


def _digest(value):
    return sha256(canonical_bytes(value)).hexdigest()


def _monitor(raw, problem):
    keys = {"states", "initial", "updates", "accepting", "role"}
    _require(type(raw) is dict and set(raw) == keys and raw["role"] == "hidden_event_recording_only",
             "monitor must explicitly record a hidden event without changing the optimization problem")
    states = raw["states"]
    _require(type(states) is list and 1 <= len(states) <= 4 and
             all(type(x) is str and 0 < len(x) <= 64 for x in states) and len(set(states)) == len(states),
             "monitor requires 1..4 distinct state labels")
    _require(type(raw["accepting"]) is list and len(set(raw["accepting"])) == len(raw["accepting"])
             and all(x in states for x in raw["accepting"]), "invalid accepting monitor states")
    initial = {}
    _require(type(raw["initial"]) is list and len(raw["initial"]) == len(problem.states),
             "monitor initialization must cover every original hidden state")
    for row in raw["initial"]:
        _require(type(row) is dict and set(row) == {"s", "x", "monitor"}, "invalid monitor initialization")
        key = (row["s"], row["x"])
        _require(key in problem.states and key not in initial and row["monitor"] in states,
                 "duplicate, missing or foreign monitor initialization")
        initial[key] = row["monitor"]
    # A time-homogeneous deterministic update on current monitor, action and
    # next original joint state. This is a declared, bounded monitor language.
    expected = set(product(states, problem.model.actions, problem.states))
    updates = {}
    _require(type(raw["updates"]) is list and len(raw["updates"]) == len(expected),
             "monitor updates must cover all rows, including unreachable rows")
    for row in raw["updates"]:
        _require(type(row) is dict and set(row) == {"monitor", "action", "s_next", "x_next", "next"},
                 "invalid monitor update")
        key = (row["monitor"], row["action"], (row["s_next"], row["x_next"]))
        _require(key in expected and key not in updates and row["next"] in states,
                 "duplicate or foreign monitor update")
        updates[key] = row["next"]
    _require(set(updates) == expected, "incomplete monitor product")
    return tuple(states), initial, updates, set(raw["accepting"])


def _parse(request):
    _require(type(request) is dict and set(request) == {"format", "belief", "chronology", "monitor"}
             and request["format"] == REQUEST, "unregistered observation-history request")
    _require(request["chronology"] == CHRONOLOGY,
             "observe-first and after-transition observations cannot be silently interchanged")
    _require(len(canonical_bytes(request)) <= MAX_BYTES, "history request byte allowance exceeded")
    original = request["belief"]
    normalized = normalized_request(original)
    problem = parse_belief_tree(normalized)
    _require(len(problem.states) * (len(problem.states) * len(problem.observations)) ** problem.horizon <= MAX_ATOMS,
             "complete hidden history enumeration exceeds declared atom allowance")
    return problem, _monitor(request["monitor"], problem), belief_compute(original)


def compute(request, expected=None):
    """Construct the full selected joint law and independently replay its filtering.

    The producer optimizes a bounded complete policy. This function enumerates
    all original hidden trajectories independently of the producer's terminal
    law. A second recursion checks all observation cylinders, posteriors, menu
    intersections and terminal marginals against that literal enumeration.
    """
    p, (monitor_states, initial, updates, accepting), belief = _parse(request)
    model = p.model
    atoms = []
    cylinders = defaultdict(lambda: defaultdict(Fraction))
    provider = belief["provider"]

    def paths(index, monitor, weight, tree, hidden, monitors, observations, actions):
        if tree is None:
            atoms.append({"hidden": hidden, "monitor": monitors, "observations": observations,
                          "actions": actions, "mass": _text(weight)})
            _require(len(atoms) <= MAX_ATOMS, "hidden path enumeration allowance exceeded")
            return
        s, x = p.states[index]
        for oi, observation in enumerate(p.observations):
            mass = weight * p.likelihoods[model.world.index(x)][oi]
            if not mass:
                continue
            row = tree["observations"][oi]
            _require(row["observation"] == observation and not row["unreachable"],
                     "positive original observation was marked unreachable")
            history = tuple(observations + [observation])
            cylinders[history][index, monitor] += mass
            action = row["selected_action"]
            _require(action in model.feasible[s, x], "selected action reads hidden-infeasible information")
            for dest, (sp, xp) in enumerate(p.states):
                next_mass = mass * model.P[s, x, action][model.world.index(xp)] * model.U[s, x, action, xp][model.strategic.index(sp)]
                if not next_mass:
                    continue
                _text(next_mass)
                following = updates[monitor, action, (sp, xp)]
                paths(dest, following, next_mass, row["next_tree"], hidden + [dest],
                      monitors + [following], observations + [observation], actions + [action])

    if provider is not None:
        for index, state in enumerate(p.states):
            if p.prior[index]:
                paths(index, initial[state], p.prior[index], provider["optimal_policy_tree"],
                      [index], [initial[state]], [], [])
    filters = []

    def filter_rows(tree, history, parent_mass):
        for oi, observation in enumerate(p.observations):
            row = tree["observations"][oi]
            prefix = history + (observation,)
            weights = cylinders[prefix]
            mass = sum(weights.values(), Fraction())
            _require(Fraction(row["observation_probability"]) == mass / parent_mass,
                     "conditional observation probability differs from the original marked law")
            posterior = [sum((w for (zi, _), w in weights.items() if zi == index), Fraction()) / mass
                         for index in range(len(p.states))] if mass else None
            product_posterior = [[_text(weights.get((zi, m), Fraction()) / mass) for m in monitor_states]
                                 for zi in range(len(p.states))] if mass else None
            menu = [a for a in model.actions if all(a in model.feasible[p.states[index]]
                    for index, weight in enumerate(posterior) if weight)] if mass else []
            _require(row["posterior"] == (list(map(_text, posterior)) if posterior is not None else None)
                     and row["available_actions"] == menu, "complete hidden support or common menu differs")
            _require((not mass) == row["unreachable"], "finite null-branch status differs")
            filters.append({"observations": list(prefix), "mass": _text(mass),
                            "posterior_hidden": list(map(_text, posterior)) if posterior is not None else None,
                            "posterior_hidden_monitor": product_posterior,
                            "available_actions": menu,
                            "complete_actions": list(row["action_scores"]),
                            "selected_action": row["selected_action"],
                            "null_status": "UNDEFINED_NULL_ATOM" if not mass else "POSITIVE_FINITE_CYLINDER"})
            if mass and row["next_tree"] is not None:
                filter_rows(row["next_tree"], prefix, mass)

    terminal = None
    monitor_law = None
    event_mass = None
    attained = None
    if provider is not None:
        _require(sum((Fraction(a["mass"]) for a in atoms), Fraction()) == 1,
                 "marked history law is not a probability")
        filter_rows(provider["optimal_policy_tree"], (), Fraction(1))
        terminal = [sum((Fraction(a["mass"]) for a in atoms if a["hidden"][-1] == i), Fraction())
                    for i in range(len(p.states))]
        monitor_law = [sum((Fraction(a["mass"]) for a in atoms if a["monitor"][-1] == m), Fraction())
                       for m in monitor_states]
        event_mass = sum((q for m, q in zip(monitor_states, monitor_law) if m in accepting), Fraction())
        attained = sum((w * r for w, r in zip(terminal, p.terminal_rewards)), Fraction())
        _require(list(map(_text, terminal)) == provider["terminal_joint_law"]
                 and _text(attained) == provider["optimal_expected_terminal_reward"],
                 "selected policy's actual terminal law or attained reward differs")
    result = {"format": RECEIPT, "request_sha256": _digest(request),
              "original_model_sha256": _digest(request["belief"]["model"]),
              "chronology": CHRONOLOGY,
              "research_chronology_embedding": {"time_zero": "IDENTITY_HIDDEN_TRANSITION_THEN_OBSERVE",
                  "successor": "ACT_P_U_MONITOR_THEN_NEXT_OBSERVE",
                  "terminal": "AFTER_EXACTLY_DECLARED_PHYSICAL_TRANSITIONS_WITHOUT_EXTRA_TERMINAL_OBSERVATION"},
              "hidden_states": [{"s": s, "x": x} for s, x in p.states],
              "monitor_states": list(monitor_states), "observation_labels": list(p.observations),
              "action_labels": list(model.actions), "horizon": p.horizon,
              "belief_evidence": belief, "joint_atoms": atoms if provider is not None else None,
              "observation_cylinders": filters,
              "terminal_hidden_law": list(map(_text, terminal)) if terminal is not None else None,
              "terminal_monitor_law": list(map(_text, monitor_law)) if monitor_law is not None else None,
              "monitor_event_probability": _text(event_mass) if event_mass is not None else None,
              "attained_reward": _text(attained) if attained is not None else None,
              "policy_status": "ABSENT" if provider is None else "COMPLETE_SELECTED_TREE",
              "scope": {"domain": "DECLARED_COMPLETE_FINITE_MODEL_AND_MONITOR",
                        "null": "FINITE_ZERO_MASS_CYLINDERS_ONLY", "legality": "EVERY_POSITIVE_HIDDEN_SUPPORT_POINT",
                        "monitor": "RECORDING_ONLY_NOT_AN_ADDITIONAL_CONTROL_OBJECTIVE",
                        "independence": "ACTUAL_CONDITIONAL_ROWS_NO_IID_INFERENCE",
                        "observation_quotient": "NOT_ASSUMED", "blind_absence": "NONE_IS_NOT_ZERO"},
              "authority": {"native_provider_replayed": False, "receiving_lean_executed": False,
                            "empirical_identification": False, "production_qualified": False}}
    _require(len(canonical_bytes(result)) <= MAX_OUTPUT, "marked history output byte allowance exceeded")
    if expected is not None:
        _require(type(expected) is dict and canonical_bytes(result) == canonical_bytes(expected),
                 "history evidence differs from the complete literal model, policy or monitor")
    return result


def verify(request, evidence):
    # A verification call always needs an actual supplied receipt.
    if type(evidence) is not dict:
        return False
    try:
        compute(request, evidence)
        return True
    except (ValueError, AppError, KeyError, TypeError, ArithmeticError, RecursionError):
        return False


def _probability(raw):
    value = exact_object(raw)
    summary = law_compute({"format": LAW_REQUEST, "operation": "describe", "source": value})["result"]
    _require(value["kind"] in ("count_measure", "probability") and summary["probability"] is not None,
             "positive represented probability required")
    return value, tuple(Fraction(x) for x in summary["probability"])


def common_channel(left, right, *, target, rows):
    """Check contraction for one literal complete common channel, never two fitted channels."""
    p, _ = _probability(left)
    q, _ = _probability(right)
    before = law_compute({"format": LAW_REQUEST, "operation": "tv", "source": p, "other": q})["result"]
    outputs = [law_compute({"format": LAW_REQUEST, "operation": "channel", "source": source,
                            "target": target, "rows": rows})["result"]["probability"] for source in (p, q)]
    after = sum((abs(Fraction(a) - Fraction(b)) for a, b in zip(*outputs)), Fraction()) / 2
    bound = Fraction(before["event_total_variation"])
    _require(after <= bound, "literal common-channel contraction failed")
    return {"input_tv": _text(bound), "output_tv": _text(after), "left_output": outputs[0],
            "right_output": outputs[1], "premise": "SAME_COMPLETE_DECLARED_CHANNEL_ROWS",
            "provider_theorem_status": "SOURCE_TYPE_REFERENCE_ONLY", "receiving_lean_executed": False}


def independent_product(left, right, other_left, other_right):
    """Construct product laws and check the additive bound and the separate unit bound."""
    p, pv = _probability(left)
    q, qv = _probability(right)
    pp, ppv = _probability(other_left)
    qq, qqv = _probability(other_right)
    for a, b in ((p, pp), (q, qq)):
        _require(a["labels"] == b["labels"] and a["unit"] == b["unit"] and a["time"] == b["time"],
                 "product factors require the same complete corresponding carriers and conventions")
    first = [x * y for x in pv for y in qv]
    second = [x * y for x in ppv for y in qqv]
    tv = sum((abs(x - y) for x, y in zip(first, second)), Fraction()) / 2
    additive = (sum((abs(x - y) for x, y in zip(pv, ppv)), Fraction()) +
                sum((abs(x - y) for x, y in zip(qv, qqv)), Fraction())) / 2
    _require(tv <= additive and tv <= 1, "constructed product variation bound failed")
    return {"labels": [[a, b] for a in p["labels"] for b in q["labels"]],
            "left_product": list(map(_text, first)), "right_product": list(map(_text, second)),
            "product_tv": _text(tv), "additive_bound": _text(additive), "separate_unit_bound": "1",
            "premise": "LITERAL_INDEPENDENT_PRODUCT_CONSTRUCTION",
            "dependent_history_application": "NOT_ADMITTED", "empirical_independence_established": False,
            "provider_theorem_status": "SOURCE_TYPE_REFERENCE_ONLY", "receiving_lean_executed": False}
