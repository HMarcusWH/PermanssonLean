"""Versioned, inactive R3 extension of the exact R1/R2 finite-provider graph.

The same declared prefix indicator, horizon and complete comparison domain
are inherited from the verified upstream request; no arbitrary property or
metric conversion. Framing is not a mathematical checker or authentication.
"""
from permansson_app.identity import canonical_bytes, semantic_identity
from .contracts import digest, keys, require, scope
from .finite_subject import parse_finite_subject, bounded_provider_json, MAX_REQUEST_BYTES, MAX_RECEIPT_BYTES

REQUEST = "Permansson.Research.PrefixPropertyBudgetRequest.v1"
RECEIPT = "Permansson.Research.PrefixPropertyBudgetReceipt.v1"
REGISTRY = "Permansson.Research.PrefixPropertyBudgetRegistry.v1"
SCOPE = "STAGED_NEUTRAL_FINITE_PREFIX_TV"
MAX_R3_REQUEST = MAX_REQUEST_BYTES + 1024
MAX_R3_RECEIPT = MAX_RECEIPT_BYTES + 64 * 1024
ROLES = (("baseline", "k0", "a0"), ("intervention", "k1", "a1"))
BASE_COMMIT = "8b2983c1bf140ec27aad550b09b294aae6f45e60"
BASE_TREE = "e8a4f9025742c271b5a9eea4ee3184c71f69f71a"
PROVIDERS = (
    ("PermanssonResearch/ApplicationBridge/FiniteScoreReceipt.lean", "8913156660aa15ae1795e29d916e661ecac15b2b"),
    ("PermanssonResearch/ApplicationBridge/QuantitativeReceipt.lean", "47eaf72f406073c2922f98d1223c2290abacc737"),
    ("PermanssonResearch/ApplicationBridge/CQ1TransportReceipt.lean", "6021486ba310c899b81b7ebe50fad818c4dafd66"),
    ("PermanssonResearch/ConstitutiveQuasi/BoundedTV.lean", "1f92e36c112aa0ea741e758d89100018bb1445ac"),
    ("PermanssonResearch/Composition/FiniteProviderPipeline.lean", "0525af794b03409b01f48afe19cc3f32369c4368"),
    ("verification/research/composition/provider_verifier.py", "0f9308bbd915b5931f50deafe0c5cbae67972372"),
)

def reference():
    return {"repository":"HMarcusWH/PermanssonLean", "commit":BASE_COMMIT,
            "tree":BASE_TREE, "registry":REGISTRY,
            "identity_status":"REFERENCE_ONLY_NOT_AUTHENTICATED",
            "providers":[{"path":p,"git_blob":s} for p,s in PROVIDERS]}

def wire_registry():
    return {"format":REGISTRY,"active":False,"scope":SCOPE,"reference":reference(),
            "upstream_registry":"Permansson.Research.FiniteProviderRegistry.v1",
            "graph":[{"id":"property_"+role,"rule":"R3_PREFIX_EVENT_TV",
                      "parents":[original,approximate,"transport"]}
                     for role,original,approximate in ROLES],
            "property_kind":"PREFIX_SURVIVAL_INDICATOR","metric":"EVENT_TV",
            "normalization":"UNIT_INTERVAL","horizon":"INHERITED_0_TO_6",
            "comparison":"EXACT_ORDERED_UPSTREAM_B1",
            "deferred":["GENERIC_METRIC","R4","R5","R6","R7","OS_BUDGET","A09"]}

def parse_request(raw):
    obj=bounded_provider_json(raw,MAX_R3_REQUEST)
    keys(obj,("format","registry","scope","upstream_request"))
    require(obj["format"]==REQUEST and obj["registry"]==REGISTRY and obj["scope"]==SCOPE,
            "unsupported property-budget version or scope")
    upstream=canonical_bytes(obj["upstream_request"])
    subject=parse_finite_subject(upstream)
    return obj,upstream,subject

def request_identity(obj):
    return semantic_identity("finite-prefix-property-budget",obj)

def wrap_request(upstream):
    obj={"format":REQUEST,"registry":REGISTRY,"scope":SCOPE,"upstream_request":upstream}
    raw=canonical_bytes(obj)
    parse_request(raw)
    return raw

def charge(budget, subject):
    # One node, three edges, full state and comparison inventory per pass.
    # This deterministic shared counter is not OS resource isolation.
    budget.charge(4+len(subject.states)+len(subject.comparison))

def role_record(subject, role, original, approximate, records, result):
    parents=(original,approximate,"transport")
    body={"id":"property_"+role, "rule":"R3_PREFIX_EVENT_TV", "role":role,
          "subject_identity":subject.identity(),
          "original_model":subject.model(original).semantic_id(),
          "approximate_model":subject.model(approximate).semantic_id(),
          "property_kind":"PREFIX_SURVIVAL_INDICATOR", "metric":"EVENT_TV",
          "normalization":"UNIT_INTERVAL", "horizon":subject.horizon,
          "property_set":[list(y) for y in subject.property_set],
          "comparison":[list(y) for y in subject.comparison],
          "parents":list(parents),
          "parent_receipts":[records[p]["receipt_sha256"] for p in parents],
          "result":result}
    return {**body,"receipt_sha256":digest(body)}

def outer_receipt(obj, upstream, nodes):
    return {"format":RECEIPT,"request_identity":request_identity(obj),
            "reference":reference(),"upstream_receipt":upstream,"nodes":nodes,
            "status":"UNVERIFIED_CANDIDATE",**scope()}

def encode_receipt(obj):
    raw=canonical_bytes(obj)
    require(len(raw)<=MAX_R3_RECEIPT,"property-budget receipt byte limit")
    bounded_provider_json(raw,MAX_R3_RECEIPT)
    return raw
