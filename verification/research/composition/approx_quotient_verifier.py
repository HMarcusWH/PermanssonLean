"""Independent R4c2 consumer. No producer/executor imports.

Reverify R3, independently check each declared coarse model, bind all four
actual matrix roles, recheck every projected fiber mass and full table,
then rederive the finite effect and cross-role budgets. No coarse CQ-1
certificate, empirical identification, or theorem execution is inferred.
"""
from fractions import Fraction
from permansson_app.receipts.finite_world import check_finite_receipt
from permansson_app.finite_world import exact_result
from permansson_app.identity import canonical_bytes, rational_text
from .contracts import keys, require, digest, scope
from .finite_subject import bounded_provider_json
from .property_budget_verifier import verify_property_budget
from .approx_quotient_role_verifier import check_role
from .approx_quotient_contracts import (parse_request,parent_records,ROLES,PAIRS,
    role_charge,margin_charge,role_record,margin_record,outer_receipt,encode_receipt,
    request_identity,MAX_RECEIPT)

def _matrix(rows):
    return tuple(tuple(exact_result(v,probability=True) for v in row) for row in rows)

def _same(got,want,label):
    require(canonical_bytes(got)==canonical_bytes(want),label)

def _verified_margins(c,parents,nodes):
    q=c.quotient
    s=q.upstream
    records={n["role"]:n["property"] for n in nodes}
    fi=tuple(s.states.index(y) for y in s.comparison)
    ci=q.comparison_image
    require(ci==tuple(dict.fromkeys(q.projection[i] for i in fi)),"incomplete ordered comparison image")
    require(len(ci)>=2,"selected scope needs two coarse starts")
    fine={r:tuple(map(Fraction,v["fine_table"][-1])) for r,v in records.items()}
    coarse={r:tuple(map(Fraction,v["coarse_table"][-1])) for r,v in records.items()}
    err={r:Fraction(v["envelope"][-1]) for r,v in records.items()}
    result={}
    for label,a,b in PAIRS:
        ff={i:abs(fine[a][i]-fine[b][i]) for i in fi}
        cc={j:abs(coarse[a][j]-coarse[b][j]) for j in ci}
        budget=err[a]+err[b]
        require(all(abs(ff[i]-cc[q.projection[i]])<=budget for i in fi),
                "pointwise effect discrepancy outside its role-specific envelope")
        fmin,cmin=min(ff.values()),min(cc.values())
        require(abs(fmin-cmin)<=budget,"attained margin outside budget")
        result[label]={"fine_effects":[rational_text(ff[i]) for i in fi],
                       "coarse_effects":[rational_text(cc[j]) for j in ci],
                       "fine_margin":rational_text(fmin),"coarse_margin":rational_text(cmin),
                       "quotient_budget":rational_text(budget),
                       "coarse_lower_bound":rational_text(max(Fraction(0),fmin-budget))}
    require(result["original"]["fine_margin"]==parents["cq1"]["provider_receipt"]["uniform_margin"],
            "fine original margin not bound to R3")
    old=Fraction(parents["transport"]["provider_receipt"]["transported_margin"])
    require(Fraction(result["approximate"]["fine_margin"])>=old,"inherited fine margin violated")
    lower=max(Fraction(0),old-err["a0"]-err["a1"])
    require(Fraction(result["approximate"]["coarse_margin"])>=lower,"inherited coarse lower bound violated")
    result["inherited_fine_approximate_lower_bound"]=rational_text(old)
    result["coarse_approximate_inherited_lower_bound"]=rational_text(lower)
    result["cross_role_budgets"]={}
    for name,a,b in (("baseline","k0","a0"),("intervention","k1","a1")):
        prior=Fraction(parents["property_"+name]["result"]["property_error_budget"])
        bound=min(Fraction(1),prior+err[a]+err[b])
        require(all(abs(coarse[a][j]-coarse[b][j])<=bound for j in ci),
                "coarse cross-role property budget violated")
        result["cross_role_budgets"][name]={"fine":rational_text(prior),"coarse":rational_text(bound)}
    result["coarse_cq1_status"]="NOT_EVALUATED"
    return result

def verify_approximate_quotient(raw,submitted,budget):
    obj,upraw,c=parse_request(raw)
    q=c.quotient
    s=q.upstream
    got=bounded_provider_json(submitted,MAX_RECEIPT)
    keys(got,("format","request_identity","reference","geometry","upstream_receipt","nodes",
              "law_scope","margin_scope","status","scope_status","lean_status",
              "empirical_identification","scientific_claims_verified","origin_authenticated",
              "independent_acceptance"))
    r3=got["upstream_receipt"]
    up=verify_property_budget(upraw,canonical_bytes(r3),budget)
    require(up["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE","R3 verification failed")
    parents=parent_records(r3)
    require(type(got["nodes"]) is list and len(got["nodes"])==5,"wrong R4c graph inventory")
    nodes=[]
    for spec,record in zip(ROLES,got["nodes"][:4]):
        role,pid,key=spec
        role_charge(budget,c)
        keys(record,("id","rule","role","request_identity","fine_source_identity",
                     "coarse_source_identity","parents","parent_receipts",
                     "coarse_provider_receipt","property","region","receipt_sha256"))
        native=record["coarse_provider_receipt"]
        check_finite_receipt(c.model(role),native)
        require(native["lean_status"]=="NOT_EXECUTED" and native["scientific_claims_verified"] is False,
                "coarse proof status promotion")
        K=_matrix(parents[role]["provider_receipt"]["kernel"])
        C=_matrix(native["kernel"])
        def checked(selected,coarse_indices,receipt):
            return check_role(K,C,s.states,q.coarse_states,q.projection,q.fibers,selected,
                [q.coarse_states[i] for i in coarse_indices],s.horizon,receipt)
        prop=checked(s.property_set,q.coarse_property,record["property"])
        region=checked(s.region,q.coarse_region,record["region"])
        _same(prop["fine_table"],parents[pid]["result"][key],"fine property table is not R3")
        _same(prop["projected_rows"],region["projected_rows"],"region uses different projected law")
        _same(prop["row_tv"],region["row_tv"],"region uses different error budget")
        node=role_record(obj,c,spec,parents,native,prop,region)
        _same(record,node,"wrong role, subject, edge or receipt")
        nodes.append(node)
    margin_charge(budget,c)
    node=margin_record(obj,c,nodes,_verified_margins(c,parents,nodes))
    _same(got["nodes"][4],node,"false attained margin or inherited budget")
    nodes.append(node)
    rebuilt=outer_receipt(obj,c,r3,nodes)
    require(encode_receipt(rebuilt)==canonical_bytes(got),"wrong approximate quotient envelope")
    return {"status":"VERIFIED_EXACT_RATIONAL_CANDIDATE","request_identity":request_identity(obj),
            "upstream_receipt_sha256":up["receipt_sha256"],"receipt_sha256":digest(rebuilt),
            "checked_nodes":14,**scope()}
