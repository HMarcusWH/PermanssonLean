"""Independent consumer of the closed provider graph.

No import of engines, producer or executor. Each legacy receipt is checked
against the exact reconstructed node input; then its premise link is checked
against the already verified ordered matrix/receipt. Hashes are identity only.
"""
from fractions import Fraction
from permansson_app.finite_world import exact_result
from permansson_app.identity import canonical_bytes, rational_text
from permansson_app.receipts.finite_world import check_finite_receipt
from permansson_app.receipts.finite_survival import check_survival_receipt
from permansson_app.receipts.cq1 import check_cq1
from permansson_app.receipts.cq1_transport import check_cq1_transport
from .contracts import keys, require, digest, scope
from .finite_subject import parse_finite_subject, bounded_provider_json, MAX_RECEIPT_BYTES
from .provider_contracts import node_record, outer_receipt, encode_receipt
from .provider_registry import GRAPH

Q=Fraction

def _same(got, expected, message):
    require(canonical_bytes(got)==canonical_bytes(expected),message)

def _table(K, states, inside, h):
    # Recompute the link from the literal *already verified* matrix, not
    # a call to the upstream producer. Includes the initial observation.
    selected={states.index(y) for y in inside}
    values=[Q(int(i in selected)) for i in range(len(states))]
    rows=[values]
    for _ in range(h):
        values=[sum((K[i][j]*values[j] for j in selected),Q(0))
                if i in selected else Q(0) for i in range(len(states))]
        require(all(0<=v<=1 for v in values),"invalid matrix-linked prefix value")
        rows.append(values)
    return rows

def _row_tv(K,A):
    return [sum((abs(x-y) for x,y in zip(k,a)),Q(0))/2 for k,a in zip(K,A)]

def _wire(rows):
    return [[rational_text(v) for v in row] for row in rows]

def verify_providers(raw, submitted, budget):
    subject=parse_finite_subject(raw)
    got=bounded_provider_json(submitted,MAX_RECEIPT_BYTES)
    keys(got,("format","request_identity","reference","nodes","status",
              "scope_status","lean_status","empirical_identification",
              "scientific_claims_verified","origin_authenticated","independent_acceptance"))
    require(type(got["nodes"]) is list and len(got["nodes"])==len(GRAPH),"incomplete or oversized graph")
    records,matrices={},{}
    for spec,record in zip(GRAPH,got["nodes"]):
        node,kind,parents=spec
        budget.charge(1+len(parents))
        keys(record,("id","kind","provider","node_input_identity","subject_identity",
                     "parents","parent_receipts","guarantee","provider_receipt","receipt_sha256"))
        require(record["id"]==node and record["kind"]==kind and record["parents"]==list(parents),
                "wrong node, order, rule or dependency")
        require(all(p in records for p in parents),"missing checked premise")
        result=record["provider_receipt"]
        request=subject.node_input(node)
        require(type(result) is dict,"provider result must be object")
        require(result.get("lean_status")=="NOT_EXECUTED","provider proof-status promotion")
        if kind!="kernel":
            require(result.get("exact_GR_or_PR_certified") is False,"provider exact-regime promotion")
        if kind!="survival":
            require(result.get("scientific_claims_verified") is False and
                    result.get("empirical_identification")=="NOT_IDENTIFIED","provider scientific-status promotion")
        else:
            require(type(result.get("horizon")) is int,"survival horizon type mismatch")
        if kind=="kernel":
            check_finite_receipt(subject.model(node),result)
            matrices[node]=[[exact_result(v,probability=True) for v in row] for row in result["kernel"]]
            guarantee={"id":"literal_induced_kernel","role":node,
                       "model_identity":subject.model(node).semantic_id()}
        elif kind=="survival":
            check_survival_receipt(request,result)
            for role,key in (("k0","baseline_survival"),("k1","treated_survival")):
                rows=_table(matrices[role],subject.states,subject.region,subject.horizon)
                _same(result[key],_wire(rows),"survival is not linked to preceding matrix")
            guarantee={"id":"prefix_region_survival_table","horizon":subject.horizon,
                       "region":request["region"],"comparison":request["comparison_states"]}
        elif kind=="cq1":
            check_cq1(request,result)
            require(result["certificate_status"]=="FINITE_CONSTITUTIVE_CERTIFICATE","CQ-1 not certified")
            previous=records["survival"]["provider_receipt"]["baseline_survival"][-1]
            expected=[{"state":list(y),"survival":previous[subject.states.index(y)]}
                      for y in subject.region]
            _same(result["region_survival"],expected,"region retention premise mismatch")
            b=_table(matrices["k0"],subject.states,subject.property_set,subject.horizon)[-1]
            j=_table(matrices["k1"],subject.states,subject.property_set,subject.horizon)[-1]
            effects=[]
            for y in subject.comparison:
                i=subject.states.index(y)
                effects.append({"state":list(y),"baseline_property":rational_text(b[i]),
                      "intervened_property":rational_text(j[i]),"effect":rational_text(abs(b[i]-j[i]))})
            _same(result["comparison_effects"],effects,"property or complete comparison premise mismatch")
            guarantee={"id":"finite_cq1_realized_certificate","property_set":request["property_set"],
                       "comparison":request["comparison"],"horizon":subject.horizon,
                       "eta":rational_text(subject.eta),"margin":result["uniform_margin"]}
        else:
            previous=records["cq1"]["provider_receipt"]
            _same(result.get("cq1_receipt"),previous,"embedded receipt is not preceding CQ-1")
            check_cq1_transport(request,result)
            require(result["transport_status"]=="TRANSPORTED_FINITE_CONSTITUTIVE_CERTIFICATE",
                    "transport not certified")
            budgets=[]
            for original,approx,label in (("k0","a0","baseline"),("k1","a1","intervention")):
                tv=_row_tv(matrices[original],matrices[approx])
                delta=max(tv)
                env=1-(1-delta)**subject.horizon
                _same(result["row_tv_"+label],[rational_text(v) for v in tv],"row TV premise mismatch")
                _same(result["delta_"+label],rational_text(delta),"delta premise mismatch")
                _same(result["envelope_"+label],rational_text(env),"envelope premise mismatch")
                budgets.append((delta,env))
            e0,eJ=budgets[0][1],budgets[1][1]
            eta=min(Q(1),subject.eta+e0)
            margin=exact_result(previous["uniform_margin"],probability=True)-e0-eJ
            require(margin>0,"remaining bound is not positive")
            _same(result["transported_eta"],rational_text(eta),"wrong propagated persistence error")
            _same(result["transported_margin"],rational_text(margin),"wrong propagated margin")
            guarantee={"id":"transported_finite_cq1_realized_certificate",
                       "property_set":request["cq1"]["property_set"],
                       "comparison":request["cq1"]["comparison"],"horizon":subject.horizon,
                       "eta":rational_text(eta),"margin_lower_bound":rational_text(margin),
                       "baseline_budget":{"delta":rational_text(budgets[0][0]),"envelope":rational_text(e0)},
                       "intervention_budget":{"delta":rational_text(budgets[1][0]),"envelope":rational_text(eJ)}}
        expected=node_record(subject,node,kind,parents,records,result,guarantee)
        _same(record,expected,"wrong source pin, subject, edge, guarantee, digest or provenance")
        records[node]=expected
    expected=outer_receipt(subject,records)
    require(encode_receipt(expected)==canonical_bytes(got),"wrong outer receipt or scope")
    return {"status":"VERIFIED_EXACT_RATIONAL_CANDIDATE","request_identity":subject.identity(),
            "receipt_sha256":digest(expected),"checked_nodes":len(records),**scope()}
