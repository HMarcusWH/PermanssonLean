"""R4a closed exact finite composition contract; no coarse structural certification."""
from dataclasses import dataclass
from permansson_app.engines.quotients import parse_quotient, FORMAT as LEGACY_FORMAT
from permansson_app.identity import canonical_bytes, semantic_identity
from .contracts import digest, keys, require, scope
from .finite_subject import bounded_provider_json
from .property_budget_contracts import parse_request as parse_r3, MAX_R3_REQUEST, MAX_R3_RECEIPT

REQUEST = "Permansson.Research.ExactQuotientCompositionRequest.v1"
RECEIPT = "Permansson.Research.ExactQuotientCompositionReceipt.v1"
REGISTRY = "Permansson.Research.ExactQuotientCompositionRegistry.v1"
SCOPE = "STAGED_NEUTRAL_EXACT_FINITE_QUOTIENT"
BASE_COMMIT = "d184184cab2430083c014483c107b0d040afe4af"
BASE_TREE = "c792e6fb79e79203a3e1d04533d854a9e6a1937d"
MAX_REQUEST = MAX_R3_REQUEST + 4096
MAX_RECEIPT = MAX_R3_RECEIPT + 192 * 1024
MAX_WORK_R4 = 1024
ROLES = (
    ("k0", "original", "baseline", "property_baseline", "original_table"),
    ("k1", "original", "treated", "property_intervention", "original_table"),
    ("a0", "approximate", "baseline", "property_baseline", "approximate_table"),
    ("a1", "approximate", "treated", "property_intervention", "approximate_table"),
)
PAIRS = (("original", "k0", "k1"), ("approximate", "a0", "a1"))
PROVIDERS = (
    ("PermanssonResearch/ApplicationBridge/QuotientReceipt.lean", "253b314478639cd91791b72eb3d0a51ae417df30"),
    ("PermanssonResearch/ApplicationBridge/FiniteScoreReceipt.lean", "8913156660aa15ae1795e29d916e661ecac15b2b"),
    ("PermanssonResearch/Composition/PrefixPropertyBudget.lean", "ff3008efaa781df205744d0ebd2b264b3d6d895e"),
    ("apps/permansson/application-successor/src/permansson_app/engines/quotients.py", "a7718df37f776af1dcd41e7bc30ea43d850d8a0f"),
    ("apps/permansson/application-successor/src/permansson_app/receipts/quotients.py", "21c64204cdf3705312e99b04ab999df2ece165d7"),
    ("verification/research/composition/property_budget_producer.py", "5bc6d309c4273c21d451436a0660533318544638"),
    ("verification/research/composition/property_budget_verifier.py", "7fa8f52b1dd0bc7b7d62e0550bb2397184112cfb"),
    ("verification/research/composition/property_budget_emit.py", "6936bc41688c2ebd039fec8f20ebb88831e43f65"),
)
LAW_SCOPE = "TYPE_RESPECTING_INDUCED_MARKOV_QUOTIENT_NOT_COARSE_ALPHA_P_U"
MARGIN_SCOPE = "FINITE_EFFECT_IMAGE_ONLY_COARSE_CQ1_NOT_EVALUATED"

def reference():
    return {"repository":"HMarcusWH/PermanssonLean","commit":BASE_COMMIT,"tree":BASE_TREE,
            "registry":REGISTRY,"identity_status":"REFERENCE_ONLY_NOT_AUTHENTICATED",
            "providers":[{"path":p,"git_blob":s} for p,s in PROVIDERS]}

def graph():
    return [{"id":"quotient_"+r,"rule":"R4_EXACT_INDUCED_QUOTIENT","parents":[r,prop]}
            for r,_,_,prop,_ in ROLES] + [
        {"id":"quotient_margin","rule":"R4_FINITE_EFFECT_IMAGE",
         "parents":["quotient_"+r for r,_,_,_,_ in ROLES]}]

def wire_registry():
    return {"format":REGISTRY,"active":False,"scope":SCOPE,"reference":reference(),
            "upstream_registry":"Permansson.Research.PrefixPropertyBudgetRegistry.v1",
            "graph":graph(),"law_scope":LAW_SCOPE,"property_kind":"PREFIX_SURVIVAL_INDICATOR",
            "comparison":"EXACT_ORDERED_FIRST_OCCURRENCE_IMAGE",
            "budget_profile":"QUOTIENT_DETERMINISTIC_V1_MAX_1024",
            "deferred":["COARSE_CQ1","APPROXIMATE_QUOTIENT","R5","R6","R7",
                        "GENERIC_METRIC","OS_BUDGET","A02","A09"]}

class QuotientWorkBudget:
    """Versioned deterministic work counter shared across all numeric passes.
    The preceding WorkBudget/128 contract is unchanged. Not OS isolation."""
    def __init__(self, limit=MAX_WORK_R4):
        require(type(limit) is int and 1 <= limit <= MAX_WORK_R4, "invalid R4 work limit")
        self.remaining = limit
        self.used = 0

    def charge(self, cost):
        require(type(cost) is int and 0 < cost <= self.remaining, "shared R4 work budget exhausted")
        self.remaining -= cost
        self.used += cost

@dataclass(frozen=True)
class QuotientSubject:
    upstream: object
    coarse_states: tuple
    projection: tuple
    fibers: tuple
    coarse_region: tuple
    coarse_property: tuple
    coarse_basin: tuple
    comparison_image: tuple
    legacy_requests: tuple
    maps: bytes

    def legacy(self, pair):
        return bounded_provider_json(self.legacy_requests[0 if pair=="original" else 1], MAX_REQUEST)

    def geometry(self):
        return {"coarse_state_order":[list(y) for y in self.coarse_states],
                "fine_to_coarse_indices":list(self.projection),
                "fibers":[list(f) for f in self.fibers],
                "region_image":list(self.coarse_region),"property_image":list(self.coarse_property),
                "basin_image":list(self.coarse_basin),
                "comparison_fine":[list(y) for y in self.upstream.comparison],
                "comparison_image":list(self.comparison_image),
                "comparison_collapsed":len(self.comparison_image)<len(self.upstream.comparison)}

def _image(subject, proj, states):
    return tuple(dict.fromkeys(proj[subject.states.index(y)] for y in states))

def _saturated(subject, proj, states, label):
    image = _image(subject, proj, states)
    require(set(states)=={y for i,y in enumerate(subject.states) if proj[i] in image},
            label+" does not descend to complete fibers")
    return image

def parse_request(raw):
    obj = bounded_provider_json(raw, MAX_REQUEST)
    keys(obj, ("format","registry","scope","upstream_request","quotient"))
    require((obj["format"],obj["registry"],obj["scope"])==(REQUEST,REGISTRY,SCOPE),
            "unsupported exact quotient composition scope")
    upstream = canonical_bytes(obj["upstream_request"])
    _, _, s = parse_r3(upstream)
    requests=[]
    parsed=[]
    for _, old, new in PAIRS:
        # Legacy quotient checker requires comparison to be saturated and inside
        # its region. Use the complete REGION here, not a replacement B1.
        # The composition's comparison is carried separately in exact order.
        legacy={"format":LEGACY_FORMAT,"baseline":s.model(old).canonical_data(),
                "interventions":[{"id":"treated","target":s.target,
                                  "model":s.model(new).canonical_data()}],
                "quotient":obj["quotient"],"region":[list(y) for y in s.region],
                "comparison_states":[list(y) for y in s.region],
                "horizon":s.horizon,"value_type":"survival_horizon"}
        q=parse_quotient(legacy)
        require(q.fine_states==s.states,"quotient source state order mismatch")
        parsed.append(q)
        requests.append(canonical_bytes(legacy))
    q, a=parsed
    require((q.coarse_states,q.coarse_index,q.fibers)==(a.coarse_states,a.coarse_index,a.fibers),
            "incompatible paired quotient geometry")
    proj=q.coarse_index
    region=_saturated(s,proj,s.region,"region")
    prop=_saturated(s,proj,s.property_set,"property")
    comparison=_image(s,proj,s.comparison)
    require(bool(comparison),"empty comparison image")
    return obj,upstream,QuotientSubject(s,q.coarse_states,proj,q.fibers,region,prop,
                _image(s,proj,s.basin),comparison,tuple(requests),canonical_bytes(obj["quotient"]))

def wrap_request(upstream, quotient):
    raw=canonical_bytes({"format":REQUEST,"registry":REGISTRY,"scope":SCOPE,
                         "upstream_request":upstream,"quotient":quotient})
    parse_request(raw)
    return raw

def request_identity(obj):
    return semantic_identity("exact-finite-quotient-composition",obj)

def pair_charge(budget, q):
    budget.charge(2+len(q.upstream.states)*len(q.coarse_states))

def role_charge(budget, q):
    budget.charge(3+len(q.upstream.states)*len(q.coarse_states)
                  +(q.upstream.horizon+1)*len(q.coarse_states))

def aggregate_charge(budget, q):
    budget.charge(5+len(q.upstream.comparison)+len(q.comparison_image))

def pair_record(pair, q, receipt):
    body={"id":pair,"request_identity":semantic_identity("finite-typed-induced-quotient",q.legacy(pair)),
          "receipt":receipt}
    return {**body,"receipt_sha256":digest(body)}

def node_record(obj,q,spec,parents,pair,result):
    role,pair_id,member,prop,_=spec
    body={"id":"quotient_"+role,"rule":"R4_EXACT_INDUCED_QUOTIENT","role":role,
          "pair":pair_id,"member":member,"source_identity":q.upstream.model(role).semantic_id(),
          "request_identity":request_identity(obj),"subject_identity":q.upstream.identity(),
          "quotient_identity":semantic_identity("typed-quotient",bounded_provider_json(q.maps,MAX_REQUEST)),
          "horizon":q.upstream.horizon,"parents":[role,prop],
          "parent_receipts":[parents[p]["receipt_sha256"] for p in (role,prop)],
          "pair_receipt_sha256":pair["receipt_sha256"],"result":result}
    return {**body,"receipt_sha256":digest(body)}

def margin_record(obj,q,nodes,result):
    body={"id":"quotient_margin","rule":"R4_FINITE_EFFECT_IMAGE",
          "request_identity":request_identity(obj),"subject_identity":q.upstream.identity(),
          "parents":[n["id"] for n in nodes],"parent_receipts":[n["receipt_sha256"] for n in nodes],
          "result":result}
    return {**body,"receipt_sha256":digest(body)}

def upstream_records(r3):
    return {n["id"]:n for n in [*r3["upstream_receipt"]["nodes"],*r3["nodes"]]}

def outer_receipt(obj,q,upstream,pairs,nodes):
    return {"format":RECEIPT,"request_identity":request_identity(obj),"reference":reference(),
            "geometry":q.geometry(),"upstream_receipt":upstream,"pair_receipts":pairs,"nodes":nodes,
            "law_scope":LAW_SCOPE,"margin_scope":MARGIN_SCOPE,
            "status":"UNVERIFIED_CANDIDATE",**scope()}

def encode_receipt(obj):
    raw=canonical_bytes(obj)
    bounded_provider_json(raw,MAX_RECEIPT)
    return raw
