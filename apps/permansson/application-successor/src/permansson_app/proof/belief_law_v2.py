"""Installed complete-belief reflection with actual chronology and a.e. binding.

All literal complete-menu/value/terminal/blind source comes from the original
receiver-pinned complete_belief_emit provider. This adapter adds typed actual
law and chronology consumers; it does not replace the original solver.
"""
from hashlib import sha256

from ..composition_v2.belief import MODULE, base_source, normalized_request
from ..engines.belief_tree import parse_belief_tree

NAMESPACE = "PermanssonResearch.Composition.ReifiedCompleteBelief"
MAX_SOURCE_BYTES = 1024 * 1024


def emit_source(request, evidence):
    text, metadata = base_source(request, evidence)
    problem = parse_belief_tree(normalized_request(request))
    ns, nx, na, no = (len(problem.model.strategic), len(problem.model.world),
                       len(problem.model.actions), len(problem.observations))
    horizon = problem.horizon
    lines = [
        "-- Initial observation is at the current state; no physical action precedes it.",
        f"theorem initial_chronology (g : Joint {ns} {nx} → ℚ) (c : Fin {na}) (o : Fin {no}) :",
        "    (fun z' => ((model obsInput prior).observation 0 z' c).weight o *",
        "      ∑ z, (g z : ℝ) * ((model obsInput prior).transition 0 z c).weight z') =",
        "      (fun z' => ((observe obsInput g o z' : ℚ) : ℝ)) := num_zero obsInput prior g c o",
        "-- Every successor uses physical P, strategic U, then observation of that successor.",
        f"theorem successor_chronology (g : Joint {ns} {nx} → ℚ) (t : ℕ) (c : Fin {na}) (o : Fin {no}) :",
        "    (fun z' => ((model obsInput prior).observation (t+1) z' c).weight o *",
        "      ∑ z, (g z : ℝ) * ((model obsInput prior).transition (t+1) z c).weight z') =",
        "      (fun z' => ((observe obsInput (advance obsInput g c) o z' : ℚ) : ℝ)) :=",
        "  num_succ obsInput prior g t c o",
        "open PermanssonResearch.PartialObservation",
        "-- The measurable initial joint law is the same literal observe-first atom.",
        f"theorem initial_joint_law (c : Fin {na}) (o : Fin {no}) (z : Joint {ns} {nx}) :",
        "    joint (Finite.transition (model obsInput prior) 0) (Finite.sensor (model obsInput prior) 0)",
        "      (Finite.law (realPrior prior), c) {(o,z)} =",
        "        ENNReal.ofReal ((observe obsInput prior.weight o z : ℚ) : ℝ) :=",
        "  Finite.observe_first_initial obsInput prior c o z",
        f"theorem successor_joint_law (t : ℕ) (c : Fin {na}) (o : Fin {no}) (z : Joint {ns} {nx}) :",
        "    joint (Finite.transition (model obsInput prior) (t+1)) (Finite.sensor (model obsInput prior) (t+1))",
        "      (Finite.law (realPrior prior), c) {(o,z)} =",
        "        ENNReal.ofReal ((observe obsInput (advance obsInput prior.weight c) o z : ℚ) : ℝ) :=",
        "  Finite.observe_first_successor obsInput prior t c o z",
        "-- Posterior agreement is a.e. under THIS constructed kernel's observation marginal.",
        f"theorem posterior_version_ae (t : ℕ) (c : Fin {na}) :",
        "    let R := joint (Finite.transition (model obsInput prior) t) (Finite.sensor (model obsInput prior) t)",
        "    ∀ᵐ o ∂(R.fst (Finite.law (realPrior prior), c)),",
        "      posterior R ((Finite.law (realPrior prior), c), o) =",
        "        Finite.law ((model obsInput prior).posterior t (realPrior prior) c o) :=",
        "  Finite.finite_posterior_ae (model obsInput prior) t (realPrior prior) c",
    ]
    names = ["initial_chronology", "successor_chronology", "initial_joint_law",
             "successor_joint_law", "posterior_version_ae"]
    if evidence["provider"] is not None:
        lines += [
            "theorem complete_law_guarantee :",
            f"    PermanssonResearch.ApplicationBridge.BeliefLawReceiptV2.CompleteLawGuarantee",
            f"      obsInput prior options reward {horizon} roots optimum law :=",
            f"  PermanssonResearch.ApplicationBridge.BeliefLawReceiptV2.checked_complete_law",
            f"    obsInput prior options reward {horizon} roots optimum law menu_exact receipt_checked",
        ]
        names.append("complete_law_guarantee")
    marker = "end " + NAMESPACE
    if text.count(marker) != 1:
        raise ValueError("receiver-owned complete-belief source layout changed")
    text = text.replace(marker, "\n".join(lines) + "\n" + marker)
    text = text.replace("set_option maxHeartbeats 0", "set_option maxHeartbeats 8000000")
    text = (f"import {MODULE}\n"
            f"-- Original request SHA-256: {evidence['request_sha256']}\n"
            f"-- Normalized one-transition/tree SHA-256: {evidence['normalized_request_sha256']}\n" + text)
    qualified = [NAMESPACE + "." + name for name in names]
    text += "".join("#print axioms " + name + "\n" for name in qualified)
    if len(text.encode("utf-8")) > MAX_SOURCE_BYTES:
        raise ValueError("complete finite belief source exceeds receiving byte limit")
    metadata = {
        **metadata,
        "format": "Permansson.App.FiniteBeliefLawSource.v2",
        "request_sha256": evidence["request_sha256"],
        "normalized_request_sha256": evidence["normalized_request_sha256"],
        "source_bundle_sha256": evidence["source_bundle_sha256"],
        "source_sha256": sha256(text.encode("utf-8")).hexdigest(),
        "theorem_qualified_names": metadata["theorem_qualified_names"] + qualified,
        "chronology": evidence["chronology"],
        "policy_status": evidence["verification"]["policy_status"],
        "blind_status": evidence["verification"]["blind_status"],
        "conditional_scope": evidence["verification"]["conditional_scope"],
        "numeric_capacity": {"strategic_states": 2, "world_states": 3, "actions": 3,
                             "observations": 3, "horizon": 3, "receiver_entry_bits": 128},
        "terminal_scope": "DECLARED_ORIGINAL_JOINT_STATE_REWARD_AND_FULL_SELECTED_TERMINAL_LAW",
        "lean_status": "NOT_EXECUTED",
        "production_ready": False,
    }
    return text, metadata
