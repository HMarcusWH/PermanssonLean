"""Staged in-process composition; no release or CLI route."""
from .contracts import MAX_WORK, WorkBudget
from .producer import propose
from .verifier import verify

def execute(raw, *, work_limit=MAX_WORK):
    budget = WorkBudget(work_limit)
    candidate = propose(raw,budget)
    checked = verify(raw,candidate,budget)
    return candidate,checked
