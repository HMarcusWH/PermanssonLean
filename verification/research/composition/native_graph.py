"""Fixed, receiver-owned native R1–R5 graph for finite research requests."""
from fractions import Fraction
from hashlib import sha256

from permansson_app.engines.belief_tree import parse_belief_tree
from permansson_app.identity import canonical_bytes

from . import approx_quotient_contracts as quotient
from .approx_quotient_producer import propose_approximate_quotient
from .approx_quotient_verifier import verify_approximate_quotient
from .complete_belief import check_complete, propose_complete
from .contracts import bounded_json, digest, keys, require
from .observe_first_residence import selected_residence_law
from .residence_flow import checked_residence_flow

REQUEST = 'Permansson.Research.NativeFiniteGraphRequest.v1'
RECEIPT = 'Permansson.Research.NativeFiniteGraphReceipt.v1'
MAX_REQUEST = 512 * 1024
MAX_RECEIPT = 2 * 1024 * 1024
MAX_WORK = 5_000_000
ROLES = ('k0', 'k1', 'a0', 'a1')


class SharedWork:
    def __init__(self, limit=MAX_WORK):
        require(type(limit) is int and 1 <= limit <= MAX_WORK, 'invalid shared work limit')
        self.remaining = limit
        self.used = 0

    def charge(self, cost):
        require(type(cost) is int and 0 < cost <= self.remaining, 'shared graph budget exhausted')
        self.remaining -= cost
        self.used += cost


def parse(raw):
    request = bounded_json(raw, MAX_REQUEST)
    keys(request, ('format', 'quotient', 'coarse_role', 'belief', 'residence'))
    require(request['format'] == REQUEST and request['coarse_role'] in ROLES, 'unregistered graph')
    quotient_raw = canonical_bytes(request['quotient'])
    _, _, subject = quotient.parse_request(quotient_raw)
    problem = parse_belief_tree(request['belief'])
    source = subject.model(request['coarse_role'])
    require(canonical_bytes(source.canonical_data()) == canonical_bytes(problem.model.canonical_data()),
            'R5 must consume the declared coarse role and its exact controlled P/U and menus')
    event = request['residence']
    keys(event, ('target_states', 'deadline', 'duration'))
    targets = event['target_states']
    require(type(targets) is list and all(type(z) is list and len(z) == 2 and
            all(type(label) is str for label in z) and tuple(z) in problem.states for z in targets)
            and len({tuple(z) for z in targets}) == len(targets), 'invalid physical event domain')
    require(all(type(event[k]) is int and event[k] >= 0 for k in ('deadline', 'duration'))
            and event['deadline'] + event['duration'] == problem.horizon, 'invalid event horizon')
    # Reserve for the whole branching calculation before invoking a provider.
    # Deterministic structural units, including all potentially live path prefixes.
    n, o, a, h = len(problem.states), len(problem.observations), len(problem.model.actions), problem.horizon
    search = n*n*sum((a*o)**d for d in range(h+1))
    paths = n*sum((n*o)**d for d in range(h+1))
    return request, quotient_raw, 1 + search + paths


def summarize(request, upstream, provider, budget, charge, residence):
    budget.charge(3*charge)  # unnormalized DP, native receipt replay, and physical path replay
    belief = check_complete(request['belief'], provider)
    role = request['coarse_role']
    parent = upstream['nodes'][ROLES.index(role)]
    require(parent['role'] == role and parent['coarse_source_identity'] == belief['source_model'],
            'checked coarse source identity mismatch')
    event = (residence(request['belief'], provider, **request['residence'])
             if provider is not None else None)
    if event is not None:
        require(event['terminal_joint_law'] == belief['selected_terminal_law']
                and Fraction(event['first_entry']) <= Fraction(event['retryable']),
                'physical event or selected law disagreement')
    return {'format': RECEIPT, 'request_sha256': digest(request), 'quotient_receipt': upstream,
            'belief_receipt': provider, 'belief': belief, 'residence': event,
            'edges': {'belief_source': {'coarse_role': role, 'receipt_sha256': parent['receipt_sha256']},
                      'residence_policy': belief['provider_sha256']},
            'evidence': 'RESEARCH_NUMERIC', 'independent_acceptance': False}


def propose(raw, budget):
    request, qraw, charge = parse(raw)
    upstream = bounded_json(propose_approximate_quotient(qraw, budget), quotient.MAX_RECEIPT)
    budget.charge(charge)
    provider = propose_complete(request['belief'])
    wire = canonical_bytes(summarize(request, upstream, provider, budget, charge, selected_residence_law))
    require(len(wire) <= MAX_RECEIPT, 'integrated receipt limit')
    return wire


def verify(raw, wire, budget):
    request, qraw, charge = parse(raw)
    obj = bounded_json(wire, MAX_RECEIPT)
    keys(obj, ('format', 'request_sha256', 'quotient_receipt', 'belief_receipt', 'belief', 'residence',
               'edges', 'evidence', 'independent_acceptance'))
    upstream = obj['quotient_receipt']
    result = verify_approximate_quotient(qraw, canonical_bytes(upstream), budget)
    rebuilt = summarize(request, upstream, obj['belief_receipt'], budget, charge, checked_residence_flow)
    require(canonical_bytes(obj) == canonical_bytes(rebuilt), 'integrated receipt disagreement')
    return {'format': 'Permansson.Research.NativeFiniteGraphCheck.v1',
            'receipt_bytes_sha256': sha256(wire).hexdigest(),
            'request_bytes_sha256': sha256(raw).hexdigest(), 'upstream_checked_nodes': result['checked_nodes'],
            'checked_role': request['coarse_role'], 'shared_work_units': budget.used}


def execute(raw, work_limit=MAX_WORK):
    budget = SharedWork(work_limit)
    wire = propose(raw, budget)
    return wire, verify(raw, wire, budget)
