"""R4c2 staged numeric composition. R3 is the actual predecessor.

Reuse the R4a/R4b *input parsers* for product-map geometry and explicit
coarse source admissibility only. Do not execute or require an exact
quotient receipt: approximate quotient is an alternative branch from R3.
This selected profile requires two distinct coarse comparison starts.
"""
from permansson_app.identity import canonical_bytes, semantic_identity
from .contracts import require, keys, digest, scope
from .finite_subject import bounded_provider_json
from .property_budget_contracts import MAX_R3_RECEIPT
from .quotient_contracts import REQUEST as R4A_REQUEST, REGISTRY as R4A_REGISTRY, SCOPE as R4A_SCOPE
from .coarse_cq1_contracts import (parse_request as parse_coarse_inputs,
    REQUEST as R4B_REQUEST, REGISTRY as R4B_REGISTRY, SCOPE as R4B_SCOPE,
    MAX_REQUEST as MAX_R4B_REQUEST)

REQUEST="Permansson.Research.ApproximateQuotientCompositionRequest.v1"
RECEIPT="Permansson.Research.ApproximateQuotientCompositionReceipt.v1"
REGISTRY="Permansson.Research.ApproximateQuotientCompositionRegistry.v1"
SCOPE="STAGED_NEUTRAL_FINITE_APPROXIMATE_QUOTIENT"
MAX_REQUEST=MAX_R4B_REQUEST
MAX_RECEIPT=MAX_R3_RECEIPT+256*1024
ROLES=(("k0","property_baseline","original_table"),
       ("k1","property_intervention","original_table"),
       ("a0","property_baseline","approximate_table"),
       ("a1","property_intervention","approximate_table"))
PAIRS=(("original","k0","k1"),("approximate","a0","a1"))

def reference():
    return {"repository":"HMarcusWH/PermanssonLean",
            "commit":"e00512c499fd91fad0135df8784058e3b15a508c",
            "tree":"fc9dcc86f812574deebd579a5f15cd2904ec66bb",
            "registry":REGISTRY,"identity_status":"REFERENCE_ONLY_NOT_AUTHENTICATED"}

def parse_request(raw):
    obj=bounded_provider_json(raw,MAX_REQUEST)
    keys(obj,("format","registry","scope","upstream_request","quotient","coarse_models"))
    require((obj["format"],obj["registry"],obj["scope"])==(REQUEST,REGISTRY,SCOPE),
            "unsupported approximate quotient scope")
    # Internal input-only shells; neither shell nor an exact receipt is
    # consumed as evidence. Existing parsers establish geometry/admissibility.
    a={"format":R4A_REQUEST,"registry":R4A_REGISTRY,"scope":R4A_SCOPE,
       "upstream_request":obj["upstream_request"],"quotient":obj["quotient"]}
    b={"format":R4B_REQUEST,"registry":R4B_REGISTRY,"scope":R4B_SCOPE,
       "upstream_request":a,"coarse_models":obj["coarse_models"]}
    _,_,c=parse_coarse_inputs(canonical_bytes(b))
    return obj,canonical_bytes(obj["upstream_request"]),c

def request_identity(obj):
    return semantic_identity("finite-approximate-quotient-composition",obj)

def parent_records(r3):
    return {n["id"]:n for n in [*r3["upstream_receipt"]["nodes"],*r3["nodes"]]}

def role_charge(budget,c):
    q=c.quotient
    n,m=len(q.upstream.states),len(q.coarse_states)
    budget.charge(4+n*m+2*(q.upstream.horizon+1)*(n+m))

def margin_charge(budget,c):
    budget.charge(5+len(c.quotient.upstream.comparison)+len(c.quotient.comparison_image))

def role_record(obj,c,spec,parents,native,prop,region):
    role,pid,_=spec
    body={"id":"approx_quotient_"+role,"rule":"R4C_PROJECTED_ROW_DEFECT",
          "role":role,"request_identity":request_identity(obj),
          "fine_source_identity":c.quotient.upstream.model(role).semantic_id(),
          "coarse_source_identity":c.model(role).semantic_id(),
          "parents":[role,pid],"parent_receipts":[parents[p]["receipt_sha256"] for p in (role,pid)],
          "coarse_provider_receipt":native,"property":prop,"region":region}
    return {**body,"receipt_sha256":digest(body)}

def margin_record(obj,c,nodes,result):
    body={"id":"approx_quotient_margin","rule":"R4C_FINITE_MARGIN_BUDGET",
          "request_identity":request_identity(obj),
          "comparison_fine":[list(s) for s in c.quotient.upstream.comparison],
          "comparison_image":list(c.quotient.comparison_image),
          "parents":[n["id"] for n in nodes],
          "parent_receipts":[n["receipt_sha256"] for n in nodes],"result":result}
    return {**body,"receipt_sha256":digest(body)}

def outer_receipt(obj,c,r3,nodes):
    return {"format":RECEIPT,"request_identity":request_identity(obj),"reference":reference(),
            "upstream_receipt":r3,"geometry":c.quotient.geometry(),"nodes":nodes,
            "law_scope":"ACTUAL_FINITE_MATRICES_PROJECTED_FINE_LAW_NOT_ASSUMED_MARKOV",
            "margin_scope":"ATTAINED_FINITE_EFFECT_MINIMA_NOT_COARSE_CQ1",
            "status":"UNVERIFIED_CANDIDATE",**scope()}

def encode_receipt(obj):
    raw=canonical_bytes(obj)
    bounded_provider_json(raw,MAX_RECEIPT)
    return raw
