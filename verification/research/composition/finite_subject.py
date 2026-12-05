"""Immutable literal request for a fixed finite-provider graph, checkout only.

This intentionally smaller common scope uses only finite exact probability
tables, point starts and a fixed prefix event. No external data or search for
an intervention, empirical claim, arbitrary graph or proof-status override.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from permansson_app.finite_world import FiniteWorld, parse_finite_world, compare_strategic_intervention, exact_ratio
from permansson_app.identity import canonical_bytes, semantic_identity, rational_text
from .contracts import bounded_json, keys, require
from .provider_registry import FORMAT as REGISTRY

REQUEST = "Permansson.Research.FiniteProviderRequest.v1"
RECEIPT = "Permansson.Research.FiniteProviderReceipt.v1"
MAX_REQUEST_BYTES = 65536
MAX_RECEIPT_BYTES = 262144
MAX_STATES = 6
MAX_ACTIONS = 3
MAX_HORIZON = 6
MAX_COMMON_DENOMINATOR_BITS = 64
ROLES = ("k0","k1","a0","a1")
SCOPE = "STAGED_NEUTRAL_FINITE_ARITHMETIC"
MAX_JSON_DEPTH = 24
MAX_JSON_ITEMS = 40000

def bounded_provider_json(raw, maximum):
    obj=bounded_json(raw,maximum)
    todo=[(obj,0)]
    seen=0
    while todo:
        value,depth=todo.pop()
        seen+=1
        require(seen<=MAX_JSON_ITEMS and depth<=MAX_JSON_DEPTH,"provider JSON structure limit")
        if type(value) is dict:
            todo.extend((v,depth+1) for v in value.values())
        elif type(value) is list:
            todo.extend((v,depth+1) for v in value)
    return obj

def _subset(raw, states, label, minimum=1):
    require(type(raw) is list and minimum <= len(raw) <= len(states), "invalid "+label)
    out = []
    for row in raw:
        require(type(row) is list and len(row)==2 and all(type(x) is str for x in row),
                "invalid state pair")
        pair = tuple(row)
        require(pair in states and pair not in out, "foreign or duplicate "+label)
        out.append(pair)
    return tuple(out)

@dataclass(frozen=True)
class FiniteSubject:
    literal: bytes
    models: tuple[FiniteWorld, ...]
    states: tuple[tuple[str,str], ...]
    region: tuple[tuple[str,str], ...]
    basin: tuple[tuple[str,str], ...]
    comparison: tuple[tuple[str,str], ...]
    property_set: tuple[tuple[str,str], ...]
    horizon: int
    eta: Fraction
    target: str

    def wire(self):
        return bounded_provider_json(self.literal,MAX_REQUEST_BYTES)

    def identity(self):
        return semantic_identity("finite-provider-composition",self.wire())

    def model(self, role):
        return self.models[ROLES.index(role)]

    def node_input(self, node):
        t = self.wire()["transport"]
        q = t["cq1"]
        if node == "k0": return q["baseline"]
        if node == "k1": return q["intervention"]["treated"]
        if node == "a0": return t["approximate"]["baseline"]
        if node == "a1": return t["approximate"]["treated"]
        if node == "survival":
            return {"format":"Permansson.App.FiniteSurvivalComparison.v1",
                    "baseline":q["baseline"],"treated":q["intervention"]["treated"],
                    "target":self.target,"region":q["region"],
                    "comparison_states":q["comparison"],"horizon":self.horizon}
        if node == "cq1": return q
        if node == "transport": return t
        raise ValueError("unregistered node")

    def node_identity(self, node):
        return semantic_identity("finite-provider-node",
                {"scope":SCOPE,"node":node,"input":self.node_input(node)})

def parse_finite_subject(raw):
    obj = bounded_provider_json(raw, MAX_REQUEST_BYTES)
    keys(obj,("format","registry","scope","transport"))
    require(obj["format"]==REQUEST and obj["registry"]==REGISTRY and obj["scope"]==SCOPE,
            "unknown composition format, scope or registry")
    t = obj["transport"]
    keys(t,("format","cq1","approximate"))
    require(t["format"]=="Permansson.App.CQ1TransportRequest.v1","wrong transport format")
    q = t["cq1"]
    keys(q,("format","baseline","intervention","region","basin","comparison","property_set","horizon","eta"))
    require(q["format"]=="Permansson.App.FiniteCQ1Request.v1","wrong CQ-1 format")
    keys(q["intervention"],("target","treated"))
    keys(t["approximate"],("baseline","treated"))
    target = q["intervention"]["target"]
    require(type(target) is str and target in ("alpha","U","alpha+U"),"unsupported intervention label")
    literals=(q["baseline"],q["intervention"]["treated"],t["approximate"]["baseline"],t["approximate"]["treated"])
    models=tuple(parse_finite_world(m) for m in literals)
    # Require the canonical source representation, not an ambiguous alias.
    for literal,model in zip(literals,models):
        require(canonical_bytes(literal)==canonical_bytes(model.canonical_data()),
                "source model must use canonical ordered exact representation")
    b,j,a0,a1=models
    states=tuple((s,x) for s in b.strategic for x in b.world)
    require(1<=len(states)<=MAX_STATES and len(b.actions)<=MAX_ACTIONS,"staged finite dimensions exceeded")
    compare_strategic_intervention(b,j,target)
    compare_strategic_intervention(a0,a1,target)
    for m in (a0,a1):
        require(all(getattr(m,k)==getattr(b,k) for k in ("strategic","world","actions","feasible","P")),
                "approximate source changes held-fixed fields or state order")
    region=_subset(q["region"],states,"region")
    basin=_subset(q["basin"],states,"basin")
    comparison=_subset(q["comparison"],states,"comparison",minimum=2)
    prop=_subset(q["property_set"],states,"property")
    require(set(comparison)<=set(basin)<=set(region),"incomplete comparison-domain inclusion")
    h=q["horizon"]
    require(type(h) is int and 0<=h<=MAX_HORIZON,"staged horizon out of scope")
    eta=exact_ratio(q["eta"],probability=True)
    require(rational_text(eta)==q["eta"],"noncanonical eta")
    common=eta.denominator
    for m in models:
        for table in (m.alpha,m.P,m.U):
            for row in table.values():
                for v in row:
                    common=lcm(common,v.denominator)
                    require(common.bit_length()<=MAX_COMMON_DENOMINATOR_BITS,"rational preflight exceeded")
    return FiniteSubject(canonical_bytes(obj),models,states,region,basin,comparison,prop,h,eta,target)
