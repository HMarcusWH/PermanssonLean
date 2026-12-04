"""Candidate producer. Independent verification is required separately."""
from collections import Counter
from .contracts import (RECEIPT, WorkBudget, parse_request, checked_result,
                        require, digest, scope, reference, receipt_bytes, rational_text)

def propose(raw, budget: WorkBudget):
    req = parse_request(raw)
    records, nodes, lineage = {}, {}, {}
    for node in req.nodes:
        budget.charge(1 + len(node.parents))
        s = node.subject
        actual = checked_result(abs(s.start.value-s.end.value))
        if node.rule == "literal_abs_bound":
            require(actual <= node.bound, "literal bound is false")
            terms = Counter({node.name:1})
        else:
            left, right = (nodes[p] for p in node.parents)
            require(left.subject.start == s.start and right.subject.end == s.end
                    and left.subject.end == right.subject.start, "triangle subjects do not match")
            require(node.bound == checked_result(left.bound+right.bound), "wrong exact sum")
            terms = lineage[left.name] + lineage[right.name]
        payload = {"node_id":node.name, "rule":node.rule,
                   "subject_identity":s.identity(), "node_identity":digest(node.wire()),
                   "parent_receipts":[records[p]["receipt_sha256"] for p in node.parents],
                   "guarantee":{"id":"absolute_distance_le","bound":rational_text(node.bound)},
                   "actual_distance":rational_text(actual),
                   "root_multiplicity":dict(sorted(terms.items()))}
        records[node.name] = {**payload,"receipt_sha256":digest(payload)}
        nodes[node.name], lineage[node.name] = node, terms
    return receipt_bytes({"format":RECEIPT,"request_identity":req.identity(),
                          "reference":reference(),"nodes":list(records.values()),
                          "status":"UNVERIFIED_CANDIDATE",**scope()})
