"""Reuse exact numeric kernel and CQ-1 producers; no proof-status promotion."""
from fractions import Fraction
from permansson_app.receipts.finite_world import emit_finite_receipt
from permansson_app.engines.cq1 import propose_cq1
from .contracts import require
from .finite_subject import bounded_provider_json
from .quotient_contracts import MAX_RECEIPT as MAX_R4A_RECEIPT
from .quotient_producer import propose_exact_quotient
from .coarse_cq1_contracts import (parse_request,ROLES,PAIRS,records,source_charge,pair_charge,
    source_record,pair_record,outer_receipt,encode_receipt)

def propose_coarse_cq1(raw,budget):
    obj,upraw,c=parse_request(raw)
    up=bounded_provider_json(propose_exact_quotient(upraw,budget),MAX_R4A_RECEIPT)
    parents=records(up)
    nodes=[]
    for role in ROLES:
        source_charge(budget,c)
        receipt=emit_finite_receipt(c.model(role))
        require(receipt["kernel"]==parents["quotient_"+role]["result"]["coarse_kernel"],
                "literal coarse model does not induce quotient matrix")
        node=source_record(obj,c,role,parents,receipt)
        parents[node["id"]]=node
        nodes.append(node)
    for pair in PAIRS:
        pair_charge(budget,c)
        label=pair[0]
        eta=c.quotient.upstream.eta if label=="original" else Fraction(
            parents["transport"]["provider_receipt"]["transported_eta"])
        fine=parents["cq1"]["provider_receipt"] if label=="original" else propose_cq1(c.cq1_request(pair,False,eta))
        coarse=propose_cq1(c.cq1_request(pair,True,eta))
        margin=parents["quotient_margin"]["result"][label]["finite_margin"]
        require(all(r["certificate_status"]=="FINITE_CONSTITUTIVE_CERTIFICATE" and
                    r["uniform_margin"]==margin for r in (fine,coarse)),"paired CQ1 gate or margin failed")
        node=pair_record(obj,c,pair,parents,fine,coarse)
        parents[node["id"]]=node
        nodes.append(node)
    return encode_receipt(outer_receipt(obj,up,nodes))
