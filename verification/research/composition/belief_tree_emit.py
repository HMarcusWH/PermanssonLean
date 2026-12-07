"""Compose the pinned application emitter with the R5b typed binding.

No caller-supplied Lean is accepted. Literal exact request and receipt bytes
are independently checked before the unchanged provider emitter is invoked.
"""
from hashlib import sha256
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import rational_expr
from permansson_app.proof.belief_emit import emit_source, MODULE as PROVIDER
from .contracts import require
from .finite_subject import bounded_provider_json
from .belief_tree_binding import parse_request, verify_belief_composition, MAX_RECEIPT

MODULE = "PermanssonResearch.Composition.ReifiedBoundBelief"
NAMES = ("composition_checked", "literal_bound_belief",
         "literal_initial_0", "literal_initial_1", "literal_initial_2")
PROVIDER_NAMES = ("options_exact", "likelihood_nonneg", "likelihood_sum_one",
                  "prior_nonneg", "prior_sum_one", "receipt_checked",
                  "observation_optimum", "terminal_law_0", "terminal_law_1",
                  "blind_checked", "blind_baseline", "value_of_observation")
GEN_DECLS = [PROVIDER + "." + n for n in PROVIDER_NAMES] + [MODULE + "." + n for n in NAMES]


def emit_bound_belief(raw, wire):
    checked = verify_belief_composition(raw, wire)
    p, _ = parse_request(raw)
    obj = bounded_provider_json(wire, MAX_RECEIPT)
    source, meta = emit_source(p, obj["provider_receipt"])
    require(meta["theorem_qualified_names"] == GEN_DECLS[:len(PROVIDER_NAMES)] and
            meta["lean_status"] == "NOT_EXECUTED" and
            meta["receipt_sha256"] == checked["provider_receipt_sha256"],
            "provider source evidence contract mismatch")
    anchor = "import PermanssonResearch.ApplicationBridge.BeliefTreeReceipt\n"
    require(source.startswith(anchor) and source.count(anchor) == 1, "provider import mismatch")
    source = source.replace(anchor, anchor +
        "import PermanssonResearch.Composition.BoundBeliefComposition\n", 1)
    rat = lambda v: rational_expr(exact_result(v))
    result = checked["result"]
    lines = ["", "namespace " + MODULE,
             "open PermanssonResearch.ApplicationBridge",
             "open PermanssonResearch.ApplicationBridge.ControlTableReceipt",
             "open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt",
             "open PermanssonResearch.ReverseSolver",
             "open PermanssonResearch.Composition",
             "open " + PROVIDER,
             "set_option autoImplicit false", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 8192", "",
             "def subject : BoundBeliefSubject 1 2 2 3 where",
             "  obs := obsInput", "  prior := prior", "  options := options",
             "  reward := reward", "  horizon := 2", "",
             "def claim : BoundBeliefReceipt subject where",
             "  roots := roots", "  optimum := D", "  law := law",
             "  blindSeq := blindSeq", "  blind := B",
             "  gain := " + rat(result["gain"]), "",
             "theorem composition_checked : checkBoundBelief subject claim = true := by",
             "  decide +kernel", "",
             "theorem literal_bound_belief : BoundBeliefGuarantee subject claim :=",
             "  checked_bound_belief subject claim options_exact composition_checked", ""]
    for i, v in enumerate(result["initial_observation_law"]):
        lines += [f"theorem literal_initial_{i} :",
                  f"    (∑ y : Joint 1 2, observe obsInput prior.weight ({i} : Fin 3) y) = {rat(v)} := by",
                  "  decide +kernel", ""]
    lines += ["end " + MODULE, ""]
    for n in NAMES:
        lines += ["#check @" + MODULE + "." + n, "#print axioms " + MODULE + "." + n]
    source += "\n".join(lines) + "\n"
    require(len(source.encode("utf-8")) <= 1024 * 1024, "R5b source too large")
    return source, {"source_sha256": sha256(source.encode("utf-8")).hexdigest(),
                    "request_bytes_sha256": checked["request_bytes_sha256"],
                    "receipt_bytes_sha256": checked["receipt_bytes_sha256"],
                    "provider_receipt_sha256": checked["provider_receipt_sha256"],
                    "theorem_qualified_names": GEN_DECLS, "lean_status": "NOT_EXECUTED",
                    "origin_authenticated": False, "independent_acceptance": False,
                    "empirical_identification": "NOT_IDENTIFIED"}
