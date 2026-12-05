"""Shared wire framing, not a local mathematical verifier."""
from permansson_app.identity import canonical_bytes
from .contracts import digest, require, scope, WorkBudget
from .finite_subject import RECEIPT, MAX_RECEIPT_BYTES
from .provider_registry import provider, reference

def encode_receipt(obj):
    raw=canonical_bytes(obj)
    require(len(raw)<=MAX_RECEIPT_BYTES,"provider receipt byte limit")
    return raw

def node_record(subject, node, kind, parents, records, result, guarantee):
    body={"id":node,"kind":kind,"provider":provider(kind),
          "node_input_identity":subject.node_identity(node),
          "subject_identity":subject.identity(),
          "parents":list(parents),
          "parent_receipts":[records[p]["receipt_sha256"] for p in parents],
          "guarantee":guarantee,"provider_receipt":result}
    return {**body,"receipt_sha256":digest(body)}

def outer_receipt(subject, records):
    return {"format":RECEIPT,"request_identity":subject.identity(),"reference":reference(),
            "nodes":list(records.values()),"status":"UNVERIFIED_CANDIDATE",**scope()}
