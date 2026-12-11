"""Independent status dimensions for versioned candidate results."""
from hashlib import sha256
from .identity import canonical_bytes

FORMAT = "Permansson.App.SuccessorCandidateReceipt.v2"


def result_receipt(request, request_bytes, profile, result, generated_source=None):
    mode = request["mode"]
    receipt = {
        "format": FORMAT,
        "profile": request["profile"],
        "mode": mode,
        "scope": profile.scope,
        "request_bytes_sha256": sha256(request_bytes).hexdigest(),
        "request_semantic_sha256": sha256(canonical_bytes(request)).hexdigest(),
        "result": result,
        "status": {
            "data": "CHECKED" if mode == "data_correspondence" else "NOT_APPLICABLE",
            "numeric": "CHECKED_AT_DECLARED_SCOPE" if request["profile"] != "nonfinite_dirac" and mode in
                ("exact_numeric", "conditional_numeric", "interval_numeric", "receiving_source")
                else "NOT_APPLICABLE",
            "interval": "ENCLOSURE_ONLY" if request["profile"] in
                ("ct_uniformization", "scalar_exp", "r7_clock_margin", "composition_graph") else "NOT_APPLICABLE",
            "conditions": "RETAINED" if mode == "conditional_numeric" else "SEE_DECLARED_SCOPE",
            "source_evidence": "REFERENCE_ONLY" if mode == "evidence_only" else "IMPLEMENTATION_BOUND",
            "receiving_source": "GENERATED_ONLY" if generated_source is not None else "NOT_REQUESTED",
            "lean_execution": "NOT_EXECUTED",
            "origin": "NOT_AUTHENTICATED",
            "independent_review": "NOT_ESTABLISHED",
            "installed_qualification": "REQUIRES_DETACHED_EXECUTION_RECORD",
        },
        "authority": {"release_authorized": False, "production_qualified": False,
                      "independent_acceptance": False, "origin_authenticated": False,
                      "empirical_identification": False},
    }
    if generated_source is not None:
        receipt["generated_source"] = generated_source
        receipt["generated_source_sha256"] = sha256(generated_source.encode("utf-8")).hexdigest()
    return receipt
