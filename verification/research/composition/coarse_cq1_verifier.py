"""Independent consumer: exact four-source binding and both paired CQ-1 checks."""
from fractions import Fraction
from permansson_app.receipts.finite_world import check_finite_receipt
from permansson_app.receipts.cq1 import check_cq1
from permansson_app.identity import canonical_bytes, rational_text
from .contracts import require,keys,digest,scope
from .finite_subject import bounded_provider_json
from .quotient_verifier import verify_exact_quotient
from .coarse_cq1_contracts import (parse_request,ROLES,PAIRS,records,source_charge,pair_charge,
    source_record,pair_record,outer_receipt,encode_receipt,request_identity,MAX_RECEIPT)

def _same(got,want,label):
    require(canonical_bytes(got)==canonical_bytes(want),label)

def _check_link(receipt,request,parents,a,b,coarse):
    base=parents["quotient_"+a]["result"]
    treated=parents["quotient_"+b]["result"]
    # The R4a proof binds these actual full property tables to the same matrices.
    key="coarse_property_table" if coarse else "fine_property_table"
    inventory=tuple(
        (s,x) for s in request["baseline"]["states"]["strategic"] for x in request["baseline"]["states"]["world"])
    f,t=base[key][-1],treated[key][-1]
    expected=[]
    for y in request["comparison"]:
        i=inventory.index(tuple(y))
        expected.append({"state":y,"baseline_property":f[i],"intervened_property":t[i],
                         "effect":rational_text(abs(Fraction(f[i])-Fraction(t[i])))})
    _same(receipt["comparison_effects"],expected,"CQ1 full comparison values not linked")
    if coarse:
        v=base["coarse_region_table"][-1]
        _same(receipt["region_survival"],[{"state":y,"survival":v[inventory.index(tuple(y))]}
               for y in request["region"]],"CQ1 coarse region persistence not linked")
    else:
        # Legacy exact quotient pair receipt evaluates all fine region states.
        label="original" if a=="k0" else "approximate"
        native=parents["_pair_"+label]
        indices=native["comparison_fine_indices"]
        vals=native["profiles"][0]["fine_values"]
        _same(receipt["region_survival"],[
            {"state":y,"survival":vals[indices.index(inventory.index(tuple(y)))]}
            for y in request["region"]],"CQ1 fine region persistence not linked")

def verify_coarse_cq1(raw,submitted,budget):
    obj,upraw,c=parse_request(raw)
    got=bounded_provider_json(submitted,MAX_RECEIPT)
    keys(got,("format","request_identity","reference","upstream_receipt","nodes","law_scope",
              "margin_scope","status","scope_status","lean_status","empirical_identification",
              "scientific_claims_verified","origin_authenticated","independent_acceptance"))
    up=got["upstream_receipt"]
    checked=verify_exact_quotient(upraw,canonical_bytes(up),budget)
    require(checked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE","R4a not verified")
    parents=records(up)
    for rec in up["pair_receipts"]:
        parents["_pair_"+rec["id"]]=rec["receipt"]
    require(type(got["nodes"]) is list and len(got["nodes"])==6,"coarse graph inventory")
    nodes=[]
    for role,record in zip(ROLES,got["nodes"][:4]):
        source_charge(budget,c)
        keys(record,("id","rule","role","request_identity","source_identity","parents","parent_receipts",
                     "provider_receipt","receipt_sha256"))
        native=record["provider_receipt"]
        check_finite_receipt(c.model(role),native)
        require(native["lean_status"]=="NOT_EXECUTED" and native["scientific_claims_verified"] is False,
                "coarse kernel proof status promotion")
        _same(native["kernel"],parents["quotient_"+role]["result"]["coarse_kernel"],
              "coarse alpha/P/U does not induce exact quotient matrix")
        node=source_record(obj,c,role,parents,native)
        _same(record,node,"coarse kernel role, source, digest or edge mismatch")
        parents[node["id"]]=node
        nodes.append(node)
    for pair,record in zip(PAIRS,got["nodes"][4:]):
        pair_charge(budget,c)
        label,a,b,_=pair
        keys(record,("id","rule","pair","request_identity","target","parents","parent_receipts",
                     "fine_receipt","coarse_receipt","fine_comparison_witnesses","coarse_comparison_witnesses",
                     "finite_margin","scope_status","receipt_sha256"))
        tr=parents["transport"]["provider_receipt"]
        eta=c.quotient.upstream.eta if label=="original" else Fraction(tr["transported_eta"])
        fine,coarse=record["fine_receipt"],record["coarse_receipt"]
        if label=="original":
            _same(fine,parents["cq1"]["provider_receipt"],"original fine CQ1 is not upstream receipt")
        margin=parents["quotient_margin"]["result"][label]["finite_margin"]
        for is_coarse,receipt in ((False,fine),(True,coarse)):
            request=c.cq1_request(pair,is_coarse,eta)
            result=check_cq1(request,receipt)
            require(result["status"]=="PASS" and
                    result["certificate_status"]=="FINITE_CONSTITUTIVE_CERTIFICATE" and
                    receipt["uniform_margin"]==margin,"independent paired CQ1 check failed")
            _check_link(receipt,request,parents,a,b,is_coarse)
        require(label=="original" or Fraction(margin)>=Fraction(tr["transported_margin"]),
                "approximate attained margin below inherited lower bound")
        node=pair_record(obj,c,pair,parents,fine,coarse)
        _same(record,node,"coarse CQ1 witness, role, label, parent or result mismatch")
        parents[node["id"]]=node
        nodes.append(node)
    rebuilt=outer_receipt(obj,up,nodes)
    require(encode_receipt(rebuilt)==canonical_bytes(got),"wrong coarse CQ1 envelope")
    return {"status":"VERIFIED_EXACT_RATIONAL_CANDIDATE","request_identity":request_identity(obj),
            "upstream_receipt_sha256":checked["receipt_sha256"],"receipt_sha256":digest(rebuilt),
            "checked_nodes":20,**scope()}
