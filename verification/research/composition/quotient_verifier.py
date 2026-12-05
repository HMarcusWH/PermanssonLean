"""Independent R4a consumer. No producer/executor imports or claimed theorem status."""
from fractions import Fraction
from permansson_app.receipts.quotients import check_quotient
from permansson_app.finite_world import exact_result
from permansson_app.identity import canonical_bytes, rational_text
from .contracts import keys, require, scope, digest
from .finite_subject import bounded_provider_json
from .property_budget_verifier import verify_property_budget
from .provider_verifier import _table, _wire
from .quotient_contracts import (parse_request, PAIRS, ROLES, pair_charge, role_charge,
    aggregate_charge, upstream_records, pair_record, node_record, margin_record,
    outer_receipt, encode_receipt, request_identity, MAX_RECEIPT)

def _matrix(rows,n):
    require(type(rows) is list and len(rows)==n and
            all(type(r) is list and len(r)==n for r in rows),"matrix shape")
    K=[[exact_result(v,probability=True) for v in row] for row in rows]
    require(all(sum(row,Fraction(0))==1 for row in K),"matrix normalization")
    return K

def verify_exact_quotient(raw,submitted,budget):
    obj,upraw,q=parse_request(raw)
    s=q.upstream
    got=bounded_provider_json(submitted,MAX_RECEIPT)
    keys(got,("format","request_identity","reference","geometry","upstream_receipt",
              "pair_receipts","nodes","law_scope","margin_scope","status","scope_status",
              "lean_status","empirical_identification","scientific_claims_verified",
              "origin_authenticated","independent_acceptance"))
    upstream=got["upstream_receipt"]
    check=verify_property_budget(upraw,canonical_bytes(upstream),budget)
    require(check["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE","upstream not verified")
    parents=upstream_records(upstream)
    require(type(got["pair_receipts"]) is list and len(got["pair_receipts"])==2,"pair inventory")
    pairs={}
    for (pair,_,_),record in zip(PAIRS,got["pair_receipts"]):
        pair_charge(budget,q)
        keys(record,("id","request_identity","receipt","receipt_sha256"))
        native=record["receipt"]
        result=check_quotient(q.legacy(pair),native)
        require(result["status"]=="PASS" and result["verified_profiles"]==2,"native quotient not verified")
        expected=pair_record(pair,q,native)
        require(canonical_bytes(record)==canonical_bytes(expected),"wrong paired quotient receipt")
        pairs[pair]=expected
    require(type(got["nodes"]) is list and len(got["nodes"])==5,"wrong R4 graph inventory")
    fine,coarse,nodes={},{},[]
    for spec,record in zip(ROLES,got["nodes"][:4]):
        role,pair,member,prop,key=spec
        role_charge(budget,q)
        profile=next(p for p in pairs[pair]["receipt"]["profiles"] if p["id"]==member)
        require(profile["source_identity"]==s.model(role).semantic_id(),"foreign quotient model")
        K=_matrix(parents[role]["provider_receipt"]["kernel"],len(s.states))
        C=_matrix(profile["coarse_kernel"],len(q.coarse_states))
        # Explicit cross-link: compare ALL fiber sums from the verified R1 matrix,
        # not merely the legacy quotient receipt's independent source evaluation.
        for i,row in enumerate(K):
            for c,fiber in enumerate(q.fibers):
                require(sum((row[j] for j in fiber),Fraction(0))==C[q.projection[i]][c],
                        "quotient not bound to actual upstream matrix")
        F=_table(K,s.states,s.property_set,s.horizon)
        V=_table(C,q.coarse_states,[q.coarse_states[c] for c in q.coarse_property],s.horizon)
        FR=_table(K,s.states,s.region,s.horizon)
        CR=_table(C,q.coarse_states,[q.coarse_states[c] for c in q.coarse_region],s.horizon)
        require(_wire(F)==parents[prop]["result"][key],"R3 property table mismatch")
        require(all(F[t][i]==V[t][c] and FR[t][i]==CR[t][c]
                    for t in range(s.horizon+1) for i,c in enumerate(q.projection)),
                "actual prefix value transport failed")
        # Legacy parser sorts its region-domain comparison; do not relabel it B1.
        fi=pairs[pair]["receipt"]["comparison_fine_indices"]
        ci=pairs[pair]["receipt"]["comparison_coarse_indices"]
        require(profile["fine_values"]==[rational_text(FR[-1][i]) for i in fi] and
                profile["coarse_values"]==[rational_text(CR[-1][i]) for i in ci],
                "legacy region values not linked")
        fine[role],coarse[role]=F[-1],V[-1]
        result={"coarse_kernel":_wire(C),"fine_property_table":_wire(F),
                "coarse_property_table":_wire(V),"coarse_region_table":_wire(CR)}
        expected=node_record(obj,q,spec,parents,pairs[pair],result)
        require(canonical_bytes(record)==canonical_bytes(expected),"wrong role, subject, edge or table")
        nodes.append(expected)
    aggregate_charge(budget,q)
    indices=[s.states.index(y) for y in s.comparison]
    result={}
    for label,a,b in PAIRS:
        f=[abs(fine[a][i]-fine[b][i]) for i in indices]
        c=[abs(coarse[a][j]-coarse[b][j]) for j in q.comparison_image]
        require(set(f)==set(c) and min(f)==min(c),"effect image or finite minimum changed")
        result[label]={"fine_effects":list(map(rational_text,f)),
                       "coarse_effects":list(map(rational_text,c)),
                       "finite_margin":rational_text(min(c))}
    tr=parents["transport"]["provider_receipt"]
    require(result["original"]["finite_margin"]==parents["cq1"]["provider_receipt"]["uniform_margin"],
            "original margin not linked")
    lower=exact_result(tr["transported_margin"],probability=True)
    require(exact_result(result["approximate"]["finite_margin"],probability=True)>=lower,
            "retained margin lower bound violated")
    result["retained_lower_bound"]=tr["transported_margin"]
    for role in ("baseline","intervention"):
        result[role+"_property_budget"]=parents["property_"+role]["result"]["property_error_budget"]
    for i,c in enumerate(q.comparison_image):
        for label,a,b in (("baseline","k0","a0"),("intervention","k1","a1")):
            require(abs(coarse[a][c]-coarse[b][c])<=exact_result(result[label+"_property_budget"],probability=True),
                    "coarse value exceeds retained role-specific budget")
    result["coarse_cq1_status"]="NOT_EVALUATED"
    node=margin_record(obj,q,nodes,result)
    require(canonical_bytes(got["nodes"][4])==canonical_bytes(node),"false finite margin or status")
    nodes.append(node)
    rebuilt=outer_receipt(obj,q,upstream,list(pairs.values()),nodes)
    require(encode_receipt(rebuilt)==canonical_bytes(got),"wrong quotient envelope or image")
    return {"status":"VERIFIED_EXACT_RATIONAL_CANDIDATE","request_identity":request_identity(obj),
            "upstream_receipt_sha256":check["receipt_sha256"],"receipt_sha256":digest(rebuilt),
            "checked_nodes":14,**scope()}
