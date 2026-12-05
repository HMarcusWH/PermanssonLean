"""R3 proposal only, reusing the existing CQ-1 killed-survival producer."""
from permansson_app.engines.cq1 import killed_survival
from permansson_app.finite_world import exact_result
from permansson_app.identity import rational_text
from .contracts import require
from .finite_subject import bounded_provider_json, MAX_RECEIPT_BYTES
from .provider_receipts import propose_providers
from .property_budget_contracts import (parse_request, ROLES, charge, role_record,
                                        outer_receipt, encode_receipt)

def propose_property_budget(raw, budget):
    obj,upraw,subject=parse_request(raw)
    upstream=bounded_provider_json(propose_providers(upraw,budget),MAX_RECEIPT_BYTES)
    records={n["id"]:n for n in upstream["nodes"]}
    transport=records["transport"]["provider_receipt"]
    nodes=[]
    for role,original,approximate in ROLES:
        charge(budget,subject)
        tables=[]
        for node in (original,approximate):
            K=[[exact_result(v,probability=True) for v in row]
               for row in records[node]["provider_receipt"]["kernel"]]
            tables.append([killed_survival(K,subject.states,subject.property_set,t)
                           for t in range(subject.horizon+1)])
        old,new=tables
        delta=exact_result(transport["delta_"+role],probability=True)
        bound=exact_result(transport["envelope_"+role],probability=True)
        values=[]
        for state in subject.comparison:
            i=subject.states.index(state)
            a,b=old[-1][i],new[-1][i]
            require(abs(a-b)<=bound,"property discrepancy exceeds declared budget")
            values.append({"state":list(state),"original":rational_text(a),
                           "approximate":rational_text(b),"abs_error":rational_text(abs(a-b))})
        result={"row_tv_budget":rational_text(delta),"property_error_budget":rational_text(bound),
                "original_table":[list(map(rational_text,row)) for row in old],
                "approximate_table":[list(map(rational_text,row)) for row in new],
                "comparison_values":values}
        nodes.append(role_record(subject,role,original,approximate,records,result))
    return encode_receipt(outer_receipt(obj,upstream,nodes))
