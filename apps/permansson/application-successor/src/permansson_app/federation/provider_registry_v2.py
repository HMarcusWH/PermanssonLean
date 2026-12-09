"""Closed receiving-proof profiles backed by existing receiver-owned emitters.

A registration selects generated source; it never grants provider trust,
release authority, hosted execution authentication or empirical identification.
Unsupported generalized candidates remain evidence-only.
"""
from copy import deepcopy

from ..errors import AppError

PROFILES = {
    "r6.finite_survival.v1": ("equilibrium_transport", "exact", None),
    "history.deterministic_one_tick.v1": ("history_quotient", "exact", None),
    "ct.endpoint.interval.v1": ("ct_uniformization", "interval", "endpoint"),
    "ct.signed_endpoint.interval.v1": ("ct_uniformization", "interval", "signed_endpoint"),
    "ct.killed.point_start.interval.v1": ("ct_uniformization", "interval", "killed"),
    "ct.error_expression.interval.v1": ("ct_uniformization", "interval", "error"),
    "ct.margin_expression.interval.v1": ("ct_uniformization", "interval", "margin"),
    "expert.real_dirac_first_moment.v1": (None, "evidence_only", None),
    "unified.receiving.v2": ("successor_candidate_v2", "receiving_source", None),
}


def registry():
    return {key: {"capability": value[0], "mode": value[1], "quantity": value[2],
                  "release_authorized": False, "hosted_run_authenticated": False}
            for key, value in PROFILES.items()}


def generate(profile, request, receipt):
    if type(profile) is not str or profile not in PROFILES:
        raise AppError("PROOF_PROFILE_V2", "unregistered receiving-proof profile")
    capability, mode, quantity = PROFILES[profile]
    if profile == "unified.receiving.v2":
        # Literal bytes are part of the proof subject: a semantic-equivalent
        # reserialization cannot borrow another request's execution receipt.
        if (type(request) is not dict or set(request) != {"raw_utf8"}
                or type(request["raw_utf8"]) is not str):
            raise AppError("PROOF_PROFILE_V2", "unified receiving requires literal UTF-8 request bytes")
        from ..successor_candidate_v2 import compute
        checked = compute(request["raw_utf8"].encode("utf-8", "strict"), deepcopy(receipt))
        if checked["mode"] != "receiving_source" or "generated_source" not in checked:
            raise AppError("PROOF_PROFILE_V2", "numeric or reference-only result has no receiving proof")
        if checked["profile"] == "nonfinite_dirac":
            from ..expert.nonfinite_contract import DECLARATION
            declarations = (DECLARATION,)
        else:
            declarations = _declarations(checked["generated_source"])
        return checked["generated_source"], declarations
    if capability is None:
        from ..expert.nonfinite_contract import DECLARATION, instance
        if receipt is not None:
            raise AppError("PROOF_PROFILE_V2", "Dirac theorem subject has no numeric receipt")
        value = instance(deepcopy(request))
        return value.source, (DECLARATION,)
    if (type(request) is not dict or request.get("capability") != capability
            or request.get("mode") != mode or type(request.get("subject")) is not dict
            or (quantity is not None and request["subject"].get("quantity") != quantity)):
        raise AppError("PROOF_PROFILE_V2", "request differs from selected capability, mode or quantity")
    from ..proof.generalized import instance
    # The existing emitter independently checks the literal numeric receipt.
    source = instance(deepcopy(request), deepcopy(receipt))
    return source, _declarations(source)


def _declarations(source):
    """Inventory only declarations named by fixed receiver-owned emitters."""
    import re
    scopes, qualified = [], []
    for line in source.splitlines():
        opened = re.fullmatch(r"(namespace|section)(?: ([A-Za-z_][A-Za-z0-9_.]*))?", line)
        closed = re.fullmatch(r"end(?: ([A-Za-z_][A-Za-z0-9_.]*))?", line)
        printed = re.fullmatch(r"#print axioms ([A-Za-z_][A-Za-z0-9_.]*)", line)
        if opened:
            scopes.append(opened.groups())
        elif closed:
            if not scopes or (closed[1] is not None and closed[1] != scopes[-1][1]):
                raise AppError("PROOF_PROFILE_V2", "receiver generator has unmatched scopes")
            scopes.pop()
        elif printed:
            name = printed[1]
            prefix = ".".join(n for kind, n in scopes if kind == "namespace")
            qualified.append(name if "." in name or not prefix else prefix + "." + name)
    if scopes or not qualified or len(qualified) != len(set(qualified)):
        raise AppError("PROOF_PROFILE_V2", "receiving declaration occurs more than once")
    return tuple(qualified)
