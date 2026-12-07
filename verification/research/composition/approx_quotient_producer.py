"""Proposal side of R4c2; independently checked before use."""
from fractions import Fraction as F
from permansson_app.receipts.finite_world import emit_finite_receipt
from permansson_app.finite_world import exact_result
from permansson_app.identity import rational_text
from .contracts import require
from .finite_subject import bounded_provider_json
from .property_budget_contracts import MAX_R3_RECEIPT
from .property_budget_producer import propose_property_budget
from .approx_quotient_role_producer import propose_role
from .approx_quotient_contracts import (parse_request,parent_records,ROLES,PAIRS,
    role_charge,margin_charge,role_record,margin_record,outer_receipt,encode_receipt)

def _matrix(rows):
    return tuple(tuple(exact_result(v,probability=True) for v in row) for row in rows)

def _aggregate(c,parents,nodes):
    q=c.quotient
    s=q.upstream
    p={n["role"]:n["property"] for n in nodes}
    fi=[s.states.index(y) for y in s.comparison]
    ci=q.comparison_image
    value=lambda role,key,i:F(p[role][key][-1][i])
    env=lambda role:F(p[role]["envelope"][-1])
    out={}
    for label,a,b in PAIRS:
        f=[abs(value(a,"fine_table",i)-value(b,"fine_table",i)) for i in fi]
        g=[abs(value(a,"coarse_table",i)-value(b,"coarse_table",i)) for i in ci]
        loss=env(a)+env(b)
        require(abs(min(f)-min(g))<=loss,"finite quotient margin outside budget")
        out[label]={"fine_effects":list(map(rational_text,f)),
                    "coarse_effects":list(map(rational_text,g)),
                    "fine_margin":rational_text(min(f)),"coarse_margin":rational_text(min(g)),
                    "quotient_budget":rational_text(loss),
                    "coarse_lower_bound":rational_text(max(F(0),min(f)-loss))}
    tr=parents["transport"]["provider_receipt"]
    out["inherited_fine_approximate_lower_bound"]=tr["transported_margin"]
    out["coarse_approximate_inherited_lower_bound"]=rational_text(max(F(0),
        F(tr["transported_margin"])-env("a0")-env("a1")))
    out["cross_role_budgets"]={}
    for name,a,b in (("baseline","k0","a0"),("intervention","k1","a1")):
        prior=F(parents["property_"+name]["result"]["property_error_budget"])
        bound=min(F(1),env(a)+prior+env(b))
        out["cross_role_budgets"][name]={"fine":rational_text(prior),
            "coarse":rational_text(bound)}
    out["coarse_cq1_status"]="NOT_EVALUATED"
    return out

def propose_approximate_quotient(raw,budget):
    obj,upraw,c=parse_request(raw)
    q=c.quotient
    s=q.upstream
    r3=bounded_provider_json(propose_property_budget(upraw,budget),MAX_R3_RECEIPT)
    parents=parent_records(r3)
    nodes=[]
    for spec in ROLES:
        role,pid,key=spec
        role_charge(budget,c)
        native=emit_finite_receipt(c.model(role))
        K=_matrix(parents[role]["provider_receipt"]["kernel"])
        C=_matrix(native["kernel"])
        def calculate(selected,coarse_indices):
            return propose_role(K,C,s.states,q.coarse_states,q.projection,q.fibers,
                selected,[q.coarse_states[i] for i in coarse_indices],s.horizon)
        prop=calculate(s.property_set,q.coarse_property)
        region=calculate(s.region,q.coarse_region)
        require(prop["fine_table"]==parents[pid]["result"][key],"foreign fine property table")
        nodes.append(role_record(obj,c,spec,parents,native,prop,region))
    margin_charge(budget,c)
    nodes.append(margin_record(obj,c,nodes,_aggregate(c,parents,nodes)))
    return encode_receipt(outer_receipt(obj,c,r3,nodes))
