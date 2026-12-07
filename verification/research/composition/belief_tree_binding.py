"""Inactive bounded R5b binding of an actual application belief-tree receipt.

The provider's independent checker is called first. A third, literal-path
oracle enumerates all complete deterministic observation plans, not a second
Bellman implementation. No active registry, proof origin or release claim.
"""
from hashlib import sha256
from fractions import Fraction
from permansson_app.errors import AppError
from permansson_app.finite_world import parse_finite_world
from permansson_app.identity import canonical_bytes, rational_text
from permansson_app.receipts.belief_tree import check_belief_tree
from .contracts import keys, require
from .finite_subject import bounded_provider_json
from .belief_path_oracle import analyze, histories

REQUEST = "Permansson.Research.BoundBeliefTreeRequest.v1"
RECEIPT = "Permansson.Research.BoundBeliefTreeReceipt.v1"
SCOPE = "STAGED_NEUTRAL_1x2_TWO_ACTION_THREE_OBSERVATION_H2_TERMINAL_INDICATOR"
CHRONOLOGY = "OBSERVE_INITIAL_THEN_ACT_P_U_RESEARCH_IDENTITY_STEP_ZERO"
MAX_REQUEST = 65536
MAX_RECEIPT = 262144


def digest(raw):
    return sha256(raw).hexdigest()


def wrap_request(provider_request):
    return canonical_bytes({"format": REQUEST, "scope": SCOPE,
                            "chronology": CHRONOLOGY, "provider_request": provider_request})


def parse_request(raw):
    require(type(raw) is bytes, "exact request bytes required")
    obj = bounded_provider_json(raw, MAX_REQUEST)
    keys(obj, ("format", "scope", "chronology", "provider_request"))
    require(obj["format"] == REQUEST and obj["scope"] == SCOPE and
            obj["chronology"] == CHRONOLOGY, "unsupported belief composition semantics")
    p = obj["provider_request"]
    keys(p, ("format", "model", "horizon", "prior", "observations", "likelihoods", "terminal_rewards"))
    require(p["format"] == "Permansson.App.FiniteBeliefTreeRequest.v1" and
            type(p["horizon"]) is int and p["horizon"] == 2 and
            type(p["observations"]) is list and len(p["observations"]) == 3 and
            all(type(o) is str for o in p["observations"]) and
            len(set(p["observations"])) == 3,
            "fixed R5b horizon or observation inventory")
    m = parse_finite_world(p["model"])
    require((len(m.strategic), len(m.world), len(m.actions)) == (1, 2, 2),
            "fixed R5b model dimensions")
    require(all(tuple(m.feasible[s, x]) == tuple(m.actions)
                for s in m.strategic for x in m.world),
            "R5b slice requires both actions feasible on every state")
    return p, m


def reconstruct(raw, provider):
    p, m = parse_request(raw)
    checked = check_belief_tree(p, provider)
    require(checked["status"] == "PASS" and checked["source_model_bound"] is True and
            checked["terminal_law_from_actual_P_U"] is True and
            checked["lean_status"] == "NOT_EXECUTED", "provider not independently verified")
    # The provider checker reconstructs these literal rows from the exact request.
    prior = tuple(map(Fraction, provider["initial_joint_prior"]))
    Q = tuple(tuple(map(Fraction, row)) for row in provider["likelihood_matrix"])
    reward = tuple(map(Fraction, provider["terminal_rewards"]))
    s = m.strategic[0]
    K = tuple(tuple(tuple(m.P[s, x, a][j] * m.U[s, x, a, xp][0]
                          for j, xp in enumerate(m.world)) for x in m.world) for a in m.actions)
    alphabet, _ = histories(Q)
    selected = {}

    def walk(tree, prefix):
        for j in alphabet:
            row = None if tree is None else tree["observations"][j]
            live = row is not None and not row["unreachable"]
            word = prefix + (j,)
            selected[word] = m.actions.index(row["selected_action"]) if live else 0
            if len(word) == 1:
                walk(row["next_tree"] if live else None, word)

    walk(provider["optimal_policy_tree"], ())
    try:
        actual = analyze(prior, Q, K, reward, selected)
    except ValueError as exc:
        raise AppError("COMPOSITION_CONTRACT", str(exc)) from exc
    require(actual["selected_value"] == actual["optimum"] ==
            Fraction(provider["optimal_expected_terminal_reward"]), "literal optimum mismatch")
    require(actual["law"] == tuple(map(Fraction, provider["terminal_joint_law"])),
            "literal terminal law mismatch")
    require(provider["best_blind_action_sequence_reward"] is not None and
            actual["blind"] == Fraction(provider["best_blind_action_sequence_reward"]) and
            actual["gain"] == Fraction(provider["value_of_observation_history"]),
            "literal blind or gain mismatch")
    require(actual["initial_observation_law"] ==
            tuple(Fraction(row["observation_probability"])
                  for row in provider["optimal_policy_tree"]["observations"]),
            "initial readout law mismatch")
    result = {k: ([rational_text(x) for x in v] if type(v) is tuple else
                  rational_text(v) if type(v) is Fraction else v)
              for k, v in actual.items()}
    return {"format": RECEIPT, "scope": SCOPE, "chronology": CHRONOLOGY,
            "request_bytes_sha256": digest(raw),
            "provider_request_sha256": digest(canonical_bytes(p)),
            "provider_receipt_sha256": checked["receipt_sha256"],
            "provider_receipt": provider, "result": result,
            "lean_status": "NOT_EXECUTED", "origin_authenticated": False,
            "independent_acceptance": False, "empirical_identification": "NOT_IDENTIFIED"}


def compose_belief_tree(raw, provider_wire):
    require(type(provider_wire) is bytes, "exact provider receipt bytes required")
    provider = bounded_provider_json(provider_wire, MAX_RECEIPT)
    return canonical_bytes(reconstruct(raw, provider))


def verify_belief_composition(raw, wire):
    require(type(wire) is bytes, "exact receipt bytes required")
    obj = bounded_provider_json(wire, MAX_RECEIPT)
    keys(obj, ("format", "scope", "chronology", "request_bytes_sha256",
               "provider_request_sha256", "provider_receipt_sha256", "provider_receipt",
               "result", "lean_status", "origin_authenticated", "independent_acceptance",
               "empirical_identification"))
    expected = reconstruct(raw, obj["provider_receipt"])
    require(canonical_bytes(expected) == canonical_bytes(obj), "bound belief receipt changed")
    return {"status": "VERIFIED_EXACT_RATIONAL_CANDIDATE",
            "receipt_bytes_sha256": digest(wire), "request_bytes_sha256": digest(raw),
            "provider_receipt_sha256": expected["provider_receipt_sha256"],
            "result": expected["result"], "lean_status": "NOT_EXECUTED",
            "origin_authenticated": False, "independent_acceptance": False,
            "empirical_identification": "NOT_IDENTIFIED"}
