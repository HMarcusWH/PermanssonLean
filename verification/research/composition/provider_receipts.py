"""Producer only: delegates existing providers; never certifies its own results."""
from permansson_app.receipts.finite_world import emit_finite_receipt
from permansson_app.engines.finite_survival import propose_finite_survival
from permansson_app.engines.cq1 import propose_cq1
from permansson_app.engines.cq1_transport import propose_cq1_transport
from .finite_subject import parse_finite_subject
from .provider_contracts import node_record, outer_receipt, encode_receipt, require, canonical_bytes
from .provider_registry import GRAPH

def propose_providers(raw, budget):
    subject=parse_finite_subject(raw)
    records={}
    for node,kind,parents in GRAPH:
        budget.charge(1+len(parents))
        request=subject.node_input(node)
        if kind=="kernel":
            result=emit_finite_receipt(subject.model(node))
            guarantee={"id":"literal_induced_kernel","role":node,
                       "model_identity":result["model_semantic_identity"]}
        elif kind=="survival":
            result=propose_finite_survival(request)
            guarantee={"id":"prefix_region_survival_table","horizon":subject.horizon,
                       "region":request["region"],"comparison":request["comparison_states"]}
        elif kind=="cq1":
            result=propose_cq1(request)
            require(result["certificate_status"]=="FINITE_CONSTITUTIVE_CERTIFICATE","CQ-1 not certified")
            guarantee={"id":"finite_cq1_realized_certificate","property_set":request["property_set"],
                       "comparison":request["comparison"],"horizon":subject.horizon,
                       "eta":result["eta"],"margin":result["uniform_margin"]}
        else:
            result=propose_cq1_transport(request)
            require(result["transport_status"]=="TRANSPORTED_FINITE_CONSTITUTIVE_CERTIFICATE",
                    "transport not certified")
            require(canonical_bytes(result["cq1_receipt"])==canonical_bytes(records["cq1"]["provider_receipt"]),
                    "regenerated CQ-1 differs from preceding receipt")
            guarantee={"id":"transported_finite_cq1_realized_certificate",
                       "property_set":request["cq1"]["property_set"],
                       "comparison":request["cq1"]["comparison"],"horizon":subject.horizon,
                       "eta":result["transported_eta"],"margin_lower_bound":result["transported_margin"],
                       "baseline_budget":{"delta":result["delta_baseline"],"envelope":result["envelope_baseline"]},
                       "intervention_budget":{"delta":result["delta_intervention"],"envelope":result["envelope_intervention"]}}
        records[node]=node_record(subject,node,kind,parents,records,result,guarantee)
    return encode_receipt(outer_receipt(subject,records))
