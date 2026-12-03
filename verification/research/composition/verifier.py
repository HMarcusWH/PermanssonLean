"""Independent consumer: imports no producer or executor.
Recomputes each mathematical obligation, dependency and provenance."""
from fractions import Fraction
from .contracts import (RECEIPT, MAX_RECEIPT_BYTES, WorkBudget, bounded_json, canonical_bytes,
                        parse_request, require, checked_result, digest, scope, reference,
                        receipt_bytes, rational_text)

def verify(raw, submitted, budget: WorkBudget):
    req = parse_request(raw)
    got = bounded_json(submitted, MAX_RECEIPT_BYTES)
    expected_nodes, previous, root_terms = [], {}, {}
    for n in req.nodes:
        budget.charge(1 + len(n.parents))
        source,target = n.subject.start,n.subject.end
        delta = source.value-target.value
        distance = checked_result(max(delta,-delta))
        require(distance <= n.bound, "actual mathematical inequality is false")
        if n.rule == "literal_abs_bound":
            terms = {n.name:1}
        else:
            first,second = [previous[p] for p in n.parents]
            require(first[0].subject.start == source and first[0].subject.end == second[0].subject.start
                    and second[0].subject.end == target, "invalid typed intermediate")
            total = checked_result(sum((parent[0].bound for parent in (first,second)),Fraction(0)))
            require(total == n.bound, "wrong additive bound")
            terms = {}
            for p in n.parents:
                for root,count in root_terms[p].items():
                    terms[root] = terms.get(root,0)+count
        content = {"node_id":n.name,"rule":n.rule,"subject_identity":n.subject.identity(),
                   "node_identity":digest(n.wire()),"parent_receipts":[previous[p][1] for p in n.parents],
                   "guarantee":{"id":"absolute_distance_le","bound":rational_text(n.bound)},
                   "actual_distance":rational_text(distance),"root_multiplicity":dict(sorted(terms.items()))}
        identity = digest(content)
        expected_nodes.append({**content,"receipt_sha256":identity})
        previous[n.name],root_terms[n.name] = (n,identity),terms
    expected = {"format":RECEIPT,"request_identity":req.identity(),"reference":reference(),
                "nodes":expected_nodes,"status":"UNVERIFIED_CANDIDATE",**scope()}
    require(receipt_bytes(expected) == canonical_bytes(got),
            "receipt mismatch: subject, source, premise, result, provenance or scope")
    return {"status":"VERIFIED_EXACT_RATIONAL_CANDIDATE","request_identity":req.identity(),
            "receipt_sha256":digest(expected),"checked_nodes":len(expected_nodes),**scope()}
