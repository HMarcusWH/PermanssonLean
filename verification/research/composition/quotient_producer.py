"""R4a proposal: reuse exact quotient and killed-survival providers."""
from permansson_app.engines.quotients import propose_quotient
from permansson_app.engines.cq1 import killed_survival
from permansson_app.finite_world import exact_result
from permansson_app.identity import rational_text
from .contracts import require
from .finite_subject import bounded_provider_json
from .property_budget_contracts import MAX_R3_RECEIPT
from .property_budget_producer import propose_property_budget
from .quotient_contracts import (parse_request, PAIRS, ROLES, pair_charge, role_charge,
    aggregate_charge, upstream_records, pair_record, node_record, margin_record,
    outer_receipt, encode_receipt)

def _table(matrix, states, selected, h):
    return [list(map(rational_text,killed_survival(matrix,states,selected,t))) for t in range(h+1)]

def _effect(rows, a, b, indices):
    return [abs(exact_result(rows[a][-1][i],probability=True)-
                exact_result(rows[b][-1][i],probability=True)) for i in indices]

def propose_exact_quotient(raw,budget):
    obj,upraw,q=parse_request(raw)
    s=q.upstream
    r3=bounded_provider_json(propose_property_budget(upraw,budget),MAX_R3_RECEIPT)
    parents=upstream_records(r3)
    pairs={}
    for pair,_,_ in PAIRS:
        pair_charge(budget,q)
        pairs[pair]=pair_record(pair,q,propose_quotient(q.legacy(pair)))
    fine,coarse,nodes={},{},[]
    for spec in ROLES:
        role,pair,member,prop,key=spec
        role_charge(budget,q)
        profile=next(p for p in pairs[pair]["receipt"]["profiles"] if p["id"]==member)
        K=[[exact_result(v,probability=True) for v in row] for row in profile["coarse_kernel"]]
        coarse[role]=_table(K,q.coarse_states,[q.coarse_states[i] for i in q.coarse_property],s.horizon)
        fine[role]=parents[prop]["result"][key]
        region=_table(K,q.coarse_states,[q.coarse_states[i] for i in q.coarse_region],s.horizon)
        require(all(fine[role][t][i]==coarse[role][t][c]
                    for t in range(s.horizon+1) for i,c in enumerate(q.projection)),
                "quotient property does not transport")
        result={"coarse_kernel":profile["coarse_kernel"],"fine_property_table":fine[role],
                "coarse_property_table":coarse[role],"coarse_region_table":region}
        nodes.append(node_record(obj,q,spec,parents,pairs[pair],result))
    aggregate_charge(budget,q)
    indices=[s.states.index(y) for y in s.comparison]
    result={}
    for label,a,b in PAIRS:
        f=_effect(fine,a,b,indices)
        c=_effect(coarse,a,b,q.comparison_image)
        require(min(f)==min(c),"quotient changed finite comparison margin")
        result[label]={"fine_effects":list(map(rational_text,f)),
                       "coarse_effects":list(map(rational_text,c)),
                       "finite_margin":rational_text(min(f))}
    tr=parents["transport"]["provider_receipt"]
    result["retained_lower_bound"]=tr["transported_margin"]
    result["baseline_property_budget"]=parents["property_baseline"]["result"]["property_error_budget"]
    result["intervention_property_budget"]=parents["property_intervention"]["result"]["property_error_budget"]
    result["coarse_cq1_status"]="NOT_EVALUATED"
    nodes.append(margin_record(obj,q,nodes,result))
    return encode_receipt(outer_receipt(obj,q,r3,list(pairs.values()),nodes))
