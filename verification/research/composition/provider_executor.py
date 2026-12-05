"""Staged in-process candidate only; one work counter across both passes."""
from .contracts import WorkBudget, MAX_WORK
from .provider_receipts import propose_providers
from .provider_verifier import verify_providers

def execute_providers(raw, *, work_limit=MAX_WORK):
    budget=WorkBudget(work_limit)
    candidate=propose_providers(raw,budget)
    checked=verify_providers(raw,candidate,budget)
    return candidate,checked
