"""Independent R3 consumer. Reverify the complete actual upstream graph.

Recompute full property tables and row-TV envelopes from the previously
verified matrices, not the R3 producer or user-supplied status. Separate
baseline/intervention roles, exact B1 order, property and horizon.
"""
from permansson_app.finite_world import exact_result
from permansson_app.identity import canonical_bytes, rational_text
from .contracts import require, keys, digest, scope
from .finite_subject import bounded_provider_json
from .provider_verifier import verify_providers, _table, _row_tv, _wire
from .property_budget_contracts import (parse_request, ROLES, charge, role_record,
    outer_receipt, encode_receipt, request_identity, MAX_R3_RECEIPT)

def verify_property_budget(raw, submitted, budget):
    obj,upraw,subject=parse_request(raw)
    got=bounded_provider_json(submitted,MAX_R3_RECEIPT)
    keys(got,("format","request_identity","reference","upstream_receipt","nodes",
              "status","scope_status","lean_status","empirical_identification",
              "scientific_claims_verified","origin_authenticated","independent_acceptance"))
    upstream=got["upstream_receipt"]
    upchecked=verify_providers(upraw,canonical_bytes(upstream),budget)
    require(upchecked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE","upstream not verified")
    records={n["id"]:n for n in upstream["nodes"]}
    transport=records["transport"]["provider_receipt"]
    require(type(got["nodes"]) is list and len(got["nodes"])==2,"wrong R3 node inventory")
    expected=[]
    for spec,record in zip(ROLES,got["nodes"]):
        role,original,approximate=spec
        charge(budget,subject)
        matrices=[[[exact_result(v,probability=True) for v in row]
                   for row in records[node]["provider_receipt"]["kernel"]]
                  for node in (original,approximate)]
        delta=max(_row_tv(*matrices))
        bound=1-(1-delta)**subject.horizon
        require(rational_text(delta)==transport["delta_"+role] and
                rational_text(bound)==transport["envelope_"+role],"upstream role budget mismatch")
        old,new=[_table(K,subject.states,subject.property_set,subject.horizon) for K in matrices]
        values=[]
        for y in subject.comparison:
            i=subject.states.index(y)
            a,b=old[-1][i],new[-1][i]
            require(abs(a-b)<=bound,"property error violates TV budget")
            values.append({"state":list(y),"original":rational_text(a),
                           "approximate":rational_text(b),"abs_error":rational_text(abs(a-b))})
        result={"row_tv_budget":rational_text(delta),"property_error_budget":rational_text(bound),
                "original_table":_wire(old),"approximate_table":_wire(new),"comparison_values":values}
        node=role_record(subject,role,original,approximate,records,result)
        require(canonical_bytes(record)==canonical_bytes(node),"wrong property subject, edge, role or result")
        expected.append(node)
    rebuilt=outer_receipt(obj,upstream,expected)
    require(encode_receipt(rebuilt)==canonical_bytes(got),"wrong property-budget envelope or status")
    return {"status":"VERIFIED_EXACT_RATIONAL_CANDIDATE","request_identity":request_identity(obj),
            "upstream_receipt_sha256":upchecked["receipt_sha256"],"receipt_sha256":digest(rebuilt),
            "checked_nodes":9,**scope()}
