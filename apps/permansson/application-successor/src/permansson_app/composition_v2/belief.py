"""Installed reuse of the exact complete-belief receiver and independent oracle.

Only four receiver-pinned repository sources are loaded, from the already
verified application capsule. They execute under a temporary private module
namespace: caller paths, ambient research packages and foreign modules are
never imported. No original mathematical engine is duplicated here.
"""
from contextlib import contextmanager
import copy
from hashlib import sha256
import sys
from types import ModuleType

from ..engines.belief import REQUEST as ONE_STEP, parse_belief, propose_belief
from ..engines.belief_tree import REQUEST as TREE, parse_belief_tree
from ..errors import AppError
from ..identity import canonical_bytes
from ..receipts.belief import check_belief
from ..strict_json import MAX_BYTES
from .receivers import verified_sources
from .source_pins import BUNDLE_SHA256

FORMAT = "Permansson.App.FiniteBeliefLawEvidence.v2"
MODULE = "PermanssonResearch.ApplicationBridge.BeliefLawReceiptV2"
_PREFIX = "permansson_app._verified_complete_belief_v2"
_FILES = ("contracts", "belief_feasibility", "complete_belief", "complete_belief_emit")
CHRONOLOGY = {
    "initial": "OBSERVE_CURRENT_STATE_BEFORE_FIRST_PHYSICAL_ACTION",
    "successor": "ACT_THEN_PHYSICAL_P_THEN_STRATEGIC_U_THEN_OBSERVE",
    "embedding": "IDENTITY_TRANSITION_AT_RESEARCH_TIME_ZERO",
    "terminal": "AFTER_DECLARED_PHYSICAL_TRANSITION_COUNT",
}


@contextmanager
def _receiver():
    sources = verified_sources()
    if any(name == _PREFIX or name.startswith(_PREFIX + ".") for name in sys.modules):
        raise ValueError("a foreign or concurrent complete-belief receiver is already loaded")
    names = [_PREFIX]
    package = ModuleType(_PREFIX)
    package.__path__ = []
    package.__package__ = _PREFIX
    sys.modules[_PREFIX] = package
    modules = {}
    try:
        for stem in _FILES:
            path = "verification/research/composition/" + stem + ".py"
            data = sources[path]
            name = _PREFIX + "." + stem
            module = ModuleType(name)
            module.__package__ = _PREFIX
            module.__file__ = "<receiver-owned:" + path + ">"
            sys.modules[name] = module
            names.append(name)
            # Only exact receiver-pinned bytes from verified_sources enter here.
            exec(compile(data, module.__file__, "exec"), module.__dict__)
            modules[stem] = module
        yield modules
    finally:
        for name in reversed(names):
            sys.modules.pop(name, None)


def normalized_request(raw):
    """One-step observe-first input is exactly the one-transition tree case."""
    if type(raw) is not dict or len(canonical_bytes(raw)) > MAX_BYTES:
        raise ValueError("expected a bounded original finite belief request")
    if raw.get("format") == TREE:
        parse_belief_tree(raw)
        return copy.deepcopy(raw)
    if raw.get("format") != ONE_STEP:
        raise ValueError("finite belief law evidence requires an original one-step or tree request")
    problem = parse_belief(raw)
    strategic = problem.model.strategic[0]
    return {
        "format": TREE, "model": copy.deepcopy(raw["model"]), "horizon": 1,
        "prior": [{"s": strategic, **copy.deepcopy(row)} for row in raw["prior"]],
        "observations": list(raw["observations"]), "likelihoods": copy.deepcopy(raw["likelihoods"]),
        "terminal_rewards": [{"s": strategic, **copy.deepcopy(row)} for row in raw["terminal_rewards"]],
    }


def _envelope(raw, tree, provider, original, result):
    return {
        "format": FORMAT,
        "request_sha256": sha256(canonical_bytes(raw)).hexdigest(),
        "normalized_request_sha256": sha256(canonical_bytes(tree)).hexdigest(),
        "chronology": dict(CHRONOLOGY),
        "source_bundle_sha256": BUNDLE_SHA256,
        "provider": provider,
        "one_step_provider": original,
        "result": result,
        "verification": {
            "numeric_status": "VERIFIED_EXACT_RATIONAL",
            "policy_status": "ABSENT" if provider is None else "COMPLETE_ADMITTED_SELECTED_TREE",
            "blind_status": "ABSENT" if result["blind"] is None else "ATTAINED_COMPLETE_FIXED_SEQUENCE",
            "null_scope": "FINITE_ZERO_MASS_BRANCHES_ONLY",
            "conditional_scope": "ACTUAL_CONSTRUCTED_FINITE_KERNEL_AND_ITS_OWN_MARGINAL",
            "general_borel_evidence": "REQUIRES_THEOREM_SPECIFIC_CONSTRUCTED_OBJECTS_AND_PREMISES",
            "lean_module": MODULE,
            "lean_status": "NOT_EXECUTED",
            "empirical_identification": "NOT_IDENTIFIED",
            "production_ready": False,
        },
    }


def _check_original_one_step(raw, provider, original):
    if raw["format"] == TREE:
        if original is not None:
            raise ValueError("tree request cannot carry a different one-step provider")
        return
    if provider is None:
        if original is not None:
            raise ValueError("absent policy cannot carry a selected one-step receipt")
        return
    check_belief(raw, original)
    if (original["next_world_law"] != provider["terminal_joint_law"]
            or original["optimal_expected_terminal_reward"] != provider["optimal_expected_terminal_reward"]
            or original["best_blind_policy_reward"] != provider["best_blind_action_sequence_reward"]):
        raise ValueError("one-step and one-transition selected law disagree")
    for one, tree in zip(original["policy"], provider["optimal_policy_tree"]["observations"]):
        if one["selected_action"] != tree["selected_action"] or one["unreachable"] != tree["unreachable"]:
            raise ValueError("one-step and one-transition selected policy disagree")


def verify(raw, evidence):
    try:
        tree = normalized_request(raw)
        if type(evidence) is not dict:
            return False
        provider, original = evidence["provider"], evidence["one_step_provider"]
        with _receiver() as modules:
            result = modules["complete_belief"].check_complete(tree, provider)
        _check_original_one_step(raw, provider, original)
        return canonical_bytes(evidence) == canonical_bytes(_envelope(raw, tree, provider, original, result))
    except (AppError, ValueError, TypeError, KeyError, OverflowError, RecursionError):
        return False


def compute(raw, expected=None):
    tree = normalized_request(raw)
    with _receiver() as modules:
        complete = modules["complete_belief"]
        provider = complete.propose_complete(tree)
        result = complete.check_complete(tree, provider)
    original = propose_belief(raw) if raw["format"] == ONE_STEP and provider is not None else None
    _check_original_one_step(raw, provider, original)
    evidence = _envelope(raw, tree, provider, original, result)
    if expected is not None and (not verify(raw, expected)
                                 or canonical_bytes(expected) != canonical_bytes(evidence)):
        raise ValueError("complete finite belief law evidence differs")
    return evidence


def base_source(raw, evidence):
    """Recheck then invoke the original exact source emitter from fixed bytes."""
    if not verify(raw, evidence):
        raise ValueError("belief receiving source requires the complete checked evidence")
    tree = normalized_request(raw)
    with _receiver() as modules:
        return modules["complete_belief_emit"].emit_complete_belief(tree, evidence["provider"])
