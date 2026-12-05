"""R4b: explicit independent coarse typed sources, inherited geometry and label."""
from dataclasses import dataclass
from math import lcm
from permansson_app.finite_world import parse_finite_world, compare_strategic_intervention
from permansson_app.identity import canonical_bytes, semantic_identity, rational_text
from .contracts import keys, require, digest, scope
from .finite_subject import bounded_provider_json, MAX_COMMON_DENOMINATOR_BITS
from .quotient_contracts import parse_request as parse_r4a, MAX_REQUEST as MAX_R4A_REQUEST, MAX_RECEIPT as MAX_R4A_RECEIPT

REQUEST="Permansson.Research.CoarseCQ1CompositionRequest.v1"
RECEIPT="Permansson.Research.CoarseCQ1CompositionReceipt.v1"
REGISTRY="Permansson.Research.CoarseCQ1CompositionRegistry.v1"
SCOPE="STAGED_NEUTRAL_COARSE_REALIZED_CQ1"
BASE_COMMIT="fd29636c7a4da3b5f27e3a0025164f484fc3e286"
BASE_TREE="94af7113dd5e7b59a7e80f08ba130b3cf61d7179"
MAX_REQUEST=MAX_R4A_REQUEST+32768
MAX_RECEIPT=MAX_R4A_RECEIPT+192*1024
ROLES=("k0","k1","a0","a1")
PAIRS=(("original","k0","k1","cq1"),("approximate","a0","a1","transport"))
PROVIDERS=(
    ("PermanssonResearch/Composition/ExactQuotientBinding.lean","d129a41a2a862e79a4dfd0034d1bd715b0ff0224"),
    ("PermanssonResearch/Composition/QuotientPropertyTransport.lean","9c621598ee5bad82b96e3902dad3502a32e156d6"),
    ("PermanssonResearch/ApplicationBridge/FiniteScoreReceipt.lean","8913156660aa15ae1795e29d916e661ecac15b2b"),
    ("PermanssonResearch/Composition/InducedKernelBinding.lean","2015eb03b66e220d3bb66949b5cc45f4b2f76486"),
    ("PermanssonResearch/Composition/FiniteProviderSubject.lean","6968ecd5dbae4a465560614e427a1df8592fdb5e"),
    ("verification/research/composition/quotient_verifier.py","fdde77de31db2da170a350b5085399366a404050"),
    ("apps/permansson/application-successor/src/permansson_app/receipts/cq1.py","e8e1dc72f1c235e56a2bcf6b5205fba29c8bf2f3"),
    ("apps/permansson/application-successor/src/permansson_app/receipts/finite_world.py","550c26641726b45b976f3de7b7886e10b06b8060"),
)
LAW_SCOPE="EXPLICIT_COARSE_ALPHA_P_U_INDUCED_REALIZED_MODELS"
MARGIN_SCOPE="EXACT_ATTAINED_FINE_COARSE_FINITE_CQ1_MARGIN"

def reference():
    return {"repository":"HMarcusWH/PermanssonLean","commit":BASE_COMMIT,"tree":BASE_TREE,"registry":REGISTRY,
            "identity_status":"REFERENCE_ONLY_NOT_AUTHENTICATED",
            "providers":[{"path":p,"git_blob":s} for p,s in PROVIDERS]}

def graph():
    return [{"id":"coarse_"+r,"rule":"R4B_LITERAL_COARSE_INDUCED_KERNEL","parents":["quotient_"+r]}
            for r in ROLES]+[
        {"id":"coarse_cq1_"+label,"rule":"R4B_PAIRED_REALIZED_CQ1",
         "parents":["coarse_"+a,"coarse_"+b,"quotient_margin",p]}
        for label,a,b,p in PAIRS]

def wire_registry():
    return {"format":REGISTRY,"active":False,"scope":SCOPE,"reference":reference(),
            "upstream_registry":"Permansson.Research.ExactQuotientCompositionRegistry.v1",
            "graph":graph(),"law_scope":LAW_SCOPE,"comparison":"EXACT_ORDERED_IMAGE_WITH_TWO_DISTINCT_STARTS",
            "margin_scope":MARGIN_SCOPE,"budget_profile":"QUOTIENT_DETERMINISTIC_V1_MAX_1024",
            "deferred":["R4C_APPROXIMATE_QUOTIENT","R5","R6","R7","GENERIC_METRIC","OS_BUDGET","A02","A09"]}

@dataclass(frozen=True)
class CoarseSubject:
    quotient: object
    models: tuple

    def model(self,role):
        return self.models[ROLES.index(role)]

    def cq1_request(self,pair,coarse,eta):
        label,a,b,_=pair
        q=self.quotient
        s=q.upstream
        if coarse:
            models=(self.model(a),self.model(b))
            to_states=lambda ii:[list(q.coarse_states[i]) for i in ii]
            R,B,C,Q=map(to_states,(q.coarse_region,q.coarse_basin,q.comparison_image,q.coarse_property))
        else:
            models=(s.model(a),s.model(b))
            R,B,C,Q=([list(y) for y in xs] for xs in (s.region,s.basin,s.comparison,s.property_set))
        return {"format":"Permansson.App.FiniteCQ1Request.v1",
                "baseline":models[0].canonical_data(),
                "intervention":{"target":s.target,"treated":models[1].canonical_data()},
                "region":R,"basin":B,"comparison":C,"property_set":Q,"horizon":s.horizon,
                "eta":rational_text(eta)}

def parse_request(raw):
    obj=bounded_provider_json(raw,MAX_REQUEST)
    keys(obj,("format","registry","scope","upstream_request","coarse_models"))
    require((obj["format"],obj["registry"],obj["scope"])==(REQUEST,REGISTRY,SCOPE),
            "unsupported coarse CQ1 scope")
    upstream=canonical_bytes(obj["upstream_request"])
    old,_,q=parse_r4a(upstream)
    require(len(q.comparison_image)>=2,"coarse CQ1 requires two distinct comparison starts")
    keys(obj["coarse_models"],ROLES)
    models=tuple(parse_finite_world(obj["coarse_models"][r]) for r in ROLES)
    maps=old["quotient"]
    s=q.upstream
    common=s.eta.denominator
    for role,model in zip(ROLES,models):
        require(canonical_bytes(obj["coarse_models"][role])==canonical_bytes(model.canonical_data()),
                "noncanonical coarse source")
        require(model.strategic==tuple(maps["strategic_states"]) and
                model.world==tuple(maps["world_states"]) and model.actions==s.models[0].actions,
                "coarse coordinate or action inventory mismatch")
        for table in (model.alpha,model.P,model.U):
            for row in table.values():
                for v in row:
                    common=lcm(common,v.denominator)
                    require(common.bit_length()<=MAX_COMMON_DENOMINATOR_BITS,"coarse rational preflight exceeded")
    base,treated,a0,a1=models
    compare_strategic_intervention(base,treated,s.target)
    compare_strategic_intervention(a0,a1,s.target)
    for m in (a0,a1):
        require(all(getattr(m,k)==getattr(base,k) for k in ("strategic","world","actions","feasible","P")),
                "coarse approximate pair changes held-fixed fields")
    return obj,upstream,CoarseSubject(q,models)

def wrap_request(upstream,coarse_models):
    raw=canonical_bytes({"format":REQUEST,"registry":REGISTRY,"scope":SCOPE,
                         "upstream_request":upstream,"coarse_models":coarse_models})
    parse_request(raw)
    return raw

def request_identity(obj):
    return semantic_identity("coarse-cq1-composition",obj)

def source_charge(budget,c):
    budget.charge(2+len(c.quotient.coarse_states)**2)

def pair_charge(budget,c):
    q=c.quotient
    budget.charge(5+len(q.coarse_region)+len(q.comparison_image)+
                  len(q.upstream.region)+len(q.upstream.comparison))

def records(up):
    r3=up["upstream_receipt"]
    return {n["id"]:n for n in [*r3["upstream_receipt"]["nodes"],*r3["nodes"],*up["nodes"]]}

def source_record(obj,c,role,parents,receipt):
    parent="quotient_"+role
    body={"id":"coarse_"+role,"rule":"R4B_LITERAL_COARSE_INDUCED_KERNEL","role":role,
          "request_identity":request_identity(obj),"source_identity":c.model(role).semantic_id(),
          "parents":[parent],"parent_receipts":[parents[parent]["receipt_sha256"]],
          "provider_receipt":receipt}
    return {**body,"receipt_sha256":digest(body)}

def pair_record(obj,c,pair,parents,fine,coarse):
    label,a,b,p=pair
    refs=["coarse_"+a,"coarse_"+b,"quotient_margin",p]
    q=c.quotient
    body={"id":"coarse_cq1_"+label,"rule":"R4B_PAIRED_REALIZED_CQ1","pair":label,
          "request_identity":request_identity(obj),"target":q.upstream.target,
          "parents":refs,"parent_receipts":[parents[r]["receipt_sha256"] for r in refs],
          "fine_receipt":fine,"coarse_receipt":coarse,
          "fine_comparison_witnesses":[list(y) for y in q.upstream.comparison[:2]],
          "coarse_comparison_witnesses":[list(q.coarse_states[i]) for i in q.comparison_image[:2]],
          "finite_margin":coarse["uniform_margin"],
          "scope_status":"FINITE_REALIZED_PAIR_NUMERIC_NOT_LEAN"}
    return {**body,"receipt_sha256":digest(body)}

def outer_receipt(obj,up,nodes):
    return {"format":RECEIPT,"request_identity":request_identity(obj),"reference":reference(),
            "upstream_receipt":up,"nodes":nodes,"law_scope":LAW_SCOPE,"margin_scope":MARGIN_SCOPE,
            "status":"UNVERIFIED_CANDIDATE",**scope()}

def encode_receipt(obj):
    raw=canonical_bytes(obj)
    bounded_provider_json(raw,MAX_RECEIPT)
    return raw
