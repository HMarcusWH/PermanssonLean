"""Neutral selected-provider acceptance controls. Every positive invokes the real pinned binary."""

from copy import deepcopy

from .authority import bind_receipt, check_discharges
from .wire import ENCABULATOR, native_bytes
from .wire import load, sha


def enc(obj):
    return native_bytes(ENCABULATOR, obj)


def interval(sense="maximize", lower="-1", upper="2", rows=None):
    return {
        "format": "Permansson.App.ExactLP.v1",
        "variables": ["x"],
        "objective": {"sense": sense, "coefficients": {"x": "1"}},
        "bounds": {"x": {"lower": lower, "upper": upper}},
        "constraints": rows or [],
    }


def expect_failure(function, *args, containing):
    try:
        function(*args)
    except ValueError as error:
        if containing.lower() not in str(error).lower():
            raise AssertionError(f"wrong rejection: {error}") from error
        return str(error)
    raise AssertionError("expected rejection")


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def check_arithmetic(p):
    results = {}
    left, right = [["1/2", "-1"], ["2", "3"]], [["1", "2"], ["-3", "1/2"]]
    matrix = [["7/2", "1/2"], ["-7", "11/2"]]
    for profile in ("i64", "i128", "metered"):
        require(p.product(profile, left, right) == matrix, "incorrect signed matrix product")
        require(p.product(profile, right, left) != matrix, "row/column reversal undetected")
    for bits, profile in ((63, "i64"), (127, "i128")):
        expect_failure(p.product, profile, [[str((1 << bits) - 1)]], [["2"]], containing="overflow")
    expect_failure(p.product, "i64", [[str(1 << 80)]], [["1"]], containing="Overflow")
    expect_failure(p.product, "i128-to-i64", [[str(1 << 80)]], [["1"]], containing="Overflow")
    require(p.product("i128-to-i64", left, right) == matrix, "reduction over common domain")
    require(p.product("i128", [[str(1 << 80)]], [["1"]]) == [[str(1 << 80)]], "wide narrowing")
    require(p.product("metered", [[str(1 << 160)]], [["1"]]) == [[str(1 << 160)]], "metered narrowing")
    expect_failure(p.product, "metered", [[str(1 << 512)]], [["1"]], containing="Capacity")
    many = [["1"] * 24 for _ in range(24)]
    # Each 20-digit operand costs independent parse work before any products.
    expect_failure(
        p.product,
        "metered",
        [[str(10**20)] * 24 for _ in range(24)],
        many,
        containing="WorkLimitExceeded",
    )
    results["arithmetic"] = {"profiles": ["i64", "i128", "metered"], "product": matrix}
    return results


def check_linear_programs(p):
    results = {}
    for sense, value in (("maximize", "2"), ("minimize", "-1")):
        report = p.lp(interval(sense))
        require(report["receiver"]["receipt"]["objective_value"] == value, "wrong original objective")
        results[sense] = report
    row = {"id": "a", "coefficients": {"x": "1"}, "relation": "<=", "rhs": "-1"}
    results["infeasible"] = p.lp(
        interval(lower="0", upper=None, rows=[row]), {"kind": "infeasible", "dual": ["1"]}
    )
    row = {"id": "lo", "coefficients": {"x": "-1"}, "relation": "<=", "rhs": "0"}
    unlimited = p.lp(
        interval(lower="0", upper=None, rows=[row]),
        {"kind": "unbounded", "primal": ["0", "0"], "ray": ["1", "1"]},
    )
    require(unlimited["receiver"]["receiver_check"] is None, "unbounded projected into frozen receipt")
    results["unbounded"] = unlimited
    return results


def check_gram(p):
    results = {}
    sample = {"left": ["1", "0"], "right": ["1", "1"], "coefficient": "2"}
    gram_goal = {
        "type": "notPositiveSemidefinite",
        "matrix": [["0", "-2"], ["-2", "-2"]],
        "witness": ["0", "1"],
        "quadraticValue": "-2",
    }
    proof = p.plan("signed-gram", sample)
    closed_policy = p.policy("closed")
    results["gram_closed"] = p.replay("closed", proof, enc(gram_goal), enc(closed_policy))
    try:
        p._replay("closed", proof, enc(gram_goal), enc(closed_policy), registry="0" * 64)
    except ValueError as error:
        require("registry" in str(error).lower(), "unexpected error for substituted registry")
    else:
        raise AssertionError("substituted rule registry accepted")
    empty = {
        "format": "riemann-encabulator/conditional-goal-v1",
        "antecedents": [],
        "consequent": gram_goal,
    }
    nested = {
        "format": "riemann-encabulator/conditional-proof-v1",
        "steps": [{"rule": "closedReplay", "proof": proof.decode()}],
    }
    empty_obs = p.observe_proof("conditional", enc(nested), enc(empty), enc(p.policy("conditional")))
    require(
        empty_obs.mode == "native_closed"
        and not empty_obs.used
        and load(empty_obs.result)["status"] == "established",
        "closed replay gained dependencies",
    )
    results["closed_replay"] = load(empty_obs.result)
    wrong_gram = {**gram_goal, "matrix": [["0", "0"], ["0", "-2"]]}
    expect_failure(
        p.replay, "closed", proof, enc(wrong_gram), enc(closed_policy), containing="rejected"
    )
    return results


def check_conditional(p):
    results = {}
    # The receiver specifies the authorization and complete sequent independently of the proof.
    assumptions = [
        {"type": "matrixLowerBound", "matrix": [["4"]], "lowerBound": "2"},
        {"type": "matrixLowerBound", "matrix": [["-1"]], "lowerBound": "-1"},
    ]
    policy = p.policy("conditional")
    policy["allowedAssumptions"] = assumptions
    goal = {
        "format": "riemann-encabulator/conditional-goal-v1",
        "antecedents": assumptions,
        "consequent": {"type": "positiveDefinite", "matrix": [["3"]]},
    }
    proof = (p.work / "v2/companions/proof-verifier/examples/conditional-proof.json").read_bytes()
    observed = p.observe_proof("conditional", proof, enc(goal), enc(policy))
    results["conditional"] = load(observed.result)
    require(
        observed.mode == "native_conditional"
        and observed.used == {f"antecedent_{i}": enc(atom) for i, atom in enumerate(assumptions)},
        "premise set changed",
    )
    expect_failure(
        check_discharges,
        {"used": {k: sha(v) for k, v in observed.used.items()}},
        {},
        {},
        containing="incomplete",
    )
    denied = deepcopy(policy)
    denied["allowedAssumptions"] = assumptions[:1]
    expect_failure(p.replay, "conditional", proof, enc(goal), enc(denied), containing="rejected")
    tight = deepcopy(policy)
    tight["closedPolicy"]["limits"]["maxWork"] = 1
    expect_failure(p.replay, "conditional", proof, enc(goal), enc(tight), containing="resource_limit")
    unused = {"type": "matrixLowerBound", "matrix": [["6"]], "lowerBound": "5"}
    extra_goal = {**goal, "antecedents": [*assumptions, unused]}
    extra_policy = {**policy, "allowedAssumptions": [*assumptions, unused]}
    extra = p.replay("conditional", proof, enc(extra_goal), enc(extra_policy))
    require(extra["usedAntecedentIndices"] == [0, 1], "unused antecedent treated as established")
    # A separately supplied candidate must match the actual receiver observation, including policy and premises.
    material = {
        "goal": enc(goal),
        "subject": enc(goal),
        "evidence": proof,
        "log": observed.log,
        "result": observed.result,
    }
    candidate = {
        "mode": "native_conditional",
        "environment": observed.environment,
        "used": {f"antecedent_{i}": sha(enc(atom)) for i, atom in enumerate(assumptions)},
        **{f"{field}_sha256": sha(raw) for field, raw in material.items()},
    }
    expected = {
        key: candidate[key]
        for key in ("mode", "environment", "goal_sha256", "subject_sha256", "result_sha256")
    }
    expected.update(antecedents=candidate["used"], allowed_axioms=[], expected_lean=None)
    require(bind_receipt(expected, observed, candidate) == candidate, "binding changed")
    expect_failure(bind_receipt, expected, observed, {**candidate, "used": {}}, containing="differs")
    results["conditional_binding"] = candidate
    return results


def qualify(p):
    return {
        "provenance": p.provenance,
        **check_arithmetic(p),
        **check_linear_programs(p),
        **check_gram(p),
        **check_conditional(p),
    }
