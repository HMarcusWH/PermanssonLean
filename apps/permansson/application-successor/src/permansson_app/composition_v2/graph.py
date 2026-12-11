"""Reuse both original R1–R5 passes with one cumulative arithmetic allowance.

The public execution boundary is successor_candidate_v2.run. This function
must be called once in its fresh isolated, task-restricted worker. No custom
graph, executable, checkout path, rule or provider is accepted.
"""
from ..identity import canonical_bytes
from ..strict_json import strict_loads
from .receivers import source_boundary
from .source_pins import BASE_COMMIT, BUNDLE_SHA256
from hashlib import sha256
import re

FORMAT = "Permansson.App.NativeFiniteGraphCandidate.v2"
MAX_REQUEST = 512 * 1024
MAX_WORK = 5_000_000
GRAPH_REQUEST = "Permansson.App.CompositionGraphRequest.v2"
GRAPH_RECEIPT = "Permansson.App.CompositionGraphEvidence.v2"
MODEL_BUNDLE = "Permansson.App.CompositionModelBundle.v2"
MODEL_ROLES = ("reference", "intervention", "approximate", "approximate_intervention")


def compute_installed(raw_request, *, work_limit=MAX_WORK):
    if type(raw_request) is not bytes or len(raw_request) > MAX_REQUEST:
        raise ValueError("native graph requires bounded literal request bytes")
    if type(work_limit) is not int or not 1 <= work_limit <= MAX_WORK:
        raise ValueError("native graph work allowance exceeds fixed profile")
    with source_boundary():
        from verification.research.composition.native_graph import execute
        wire, check = execute(raw_request, work_limit=work_limit)
    return {
        "format": FORMAT,
        "source_mode": "PACKAGED_FIXED_SOURCE_CLOSURE",
        "source_commit": BASE_COMMIT,
        "source_bundle_sha256": BUNDLE_SHA256,
        "result": strict_loads(wire, max_bytes=2 * 1024 * 1024),
        "independent_check": check,
        "shared_work_limit": work_limit,
        "lean_execution": "NOT_EXECUTED",
        "release_authorized": False,
    }


def _digest(value):
    return sha256(canonical_bytes(value)).hexdigest()


def _registered():
    from . import r6, r7
    return {r6.RULE: r6, r7.RULE: r7}


def _parse_graph(request):
    """Two receiver-owned edges consume one identical typed model subject.

    There is no rule transporting a discrete prefix result into a clock-law
    result. Each edge proves its own guarantee; the graph only conjoins them.
    """
    if (type(request) is not dict or set(request) != {"format", "models", "nodes", "outputs"}
            or request["format"] != GRAPH_REQUEST or len(canonical_bytes(request)) > MAX_REQUEST):
        raise ValueError("invalid bounded registered composition graph")
    models = request["models"]
    if (type(models) is not dict or set(models) != {"format", "comparison", *MODEL_ROLES}
            or models["format"] != MODEL_BUNDLE):
        raise ValueError("composition needs the complete four-role source model bundle")
    from ..finite_world import parse_finite_world
    for role in MODEL_ROLES:
        parse_finite_world(models[role])
    nodes, outputs = request["nodes"], request["outputs"]
    rules = _registered()
    if type(nodes) is not list or not 1 <= len(nodes) <= len(rules):
        raise ValueError("graph requires one or two registered mathematical edges")
    parent = _digest(models)
    names, used_rules = set(), set()
    for node in nodes:
        if type(node) is not dict or set(node) != {"id", "rule", "parents", "subject"}:
            raise ValueError("unknown graph node fields")
        name, rule = node["id"], node["rule"]
        if (type(name) is not str or re.fullmatch(r"[a-z][a-z0-9_]{0,39}", name) is None
                or name == "models" or name in names or type(rule) is not str
                or rule not in rules or rule in used_rules):
            raise ValueError("unknown, repeated or unsafe graph node/rule")
        # The registered topology has only these root-to-guarantee edges.
        # Caller-chosen edges, cycles and foreign parent receipts are refused.
        if node["parents"] != {"models": parent}:
            raise ValueError("unregistered edge or substituted model parent digest")
        subject = node["subject"]
        if type(subject) is not dict or any(
                key not in subject or canonical_bytes(subject[key]) != canonical_bytes(models[key])
                for key in (*MODEL_ROLES, "comparison")):
            raise ValueError("child role, comparison domain or original model differs from its parent")
        names.add(name); used_rules.add(rule)
    if type(outputs) is not list or outputs != [node["id"] for node in nodes]:
        raise ValueError("every selected guarantee must occur once in the declared output order")
    return models, nodes, rules, parent


def compute_graph(request, expected=None):
    _, nodes, rules, parent = _parse_graph(request)
    received = []
    for node in nodes:
        adapter = rules[node["rule"]]
        evidence = adapter.receive(node["subject"])
        received.append({"id": node["id"], "rule": node["rule"], "parents": {"models": parent},
                         "subject_sha256": _digest(node["subject"]),
                         "receipt_sha256": _digest(evidence), "receipt": evidence,
                         "receiving_contract": adapter.CONTRACT,
                         "lean_execution": "NOT_EXECUTED"})
    result = {"format": GRAPH_RECEIPT, "request_sha256": _digest(request),
              "models_sha256": parent, "nodes": received, "outputs": request["outputs"],
              "guarantee_scope": "CONJUNCTION_OF_REGISTERED_ACTUAL_LAW_GUARANTEES",
              "cross_property_transport": "NOT_ASSERTED", "enforcement": "OUTER_SINGLE_WORKER_REQUIRED",
              "release_authorized": False}
    if expected is not None and canonical_bytes(expected) != canonical_bytes(result):
        raise ValueError("graph receipt, parent, property, result or authority differs")
    return result


def emit_graph_source(request, receipt):
    compute_graph(request, receipt)
    _, nodes, rules, _ = _parse_graph(request)
    imports, bodies, goals, declarations = set(), [], [], []
    for node, observed in zip(nodes, receipt["nodes"]):
        source, goal, declaration, _ = rules[node["rule"]].receiving_source(node["subject"], observed["receipt"])
        body = []
        for line in source.splitlines():
            if line.startswith("import "):
                imports.add(line)
            else:
                body.append(line)
        bodies.append("\n".join(body)); goals.append("(" + goal + ")"); declarations.append(declaration)
    goal = " ∧ ".join(goals)
    proof = declarations[0] if len(declarations) == 1 else "⟨" + ", ".join(declarations) + "⟩"
    namespace = "PermanssonResearch.ApplicationBridge.ReifiedCompositionV2"
    source = ("\n".join(sorted(imports)) + "\n" + "\n".join(bodies) +
              f"\n-- Exact graph subject SHA-256: {_digest(request)}\nnamespace {namespace}\n" +
              f"theorem checked_graph : {goal} := {proof}\n#print axioms checked_graph\nend {namespace}\n")
    if len(source.encode()) > 1024 * 1024:
        raise ValueError("composed receiving source exceeds its fixed byte budget")
    return source
