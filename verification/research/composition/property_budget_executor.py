"""One deterministic work counter across R1/R2 and R3 producer/consumer."""
from .contracts import WorkBudget, MAX_WORK
from .property_budget_producer import propose_property_budget
from .property_budget_verifier import verify_property_budget

def execute_property_budget(raw, *, work_limit=MAX_WORK):
    budget=WorkBudget(work_limit)
    candidate=propose_property_budget(raw,budget)
    checked=verify_property_budget(raw,candidate,budget)
    return candidate,checked
