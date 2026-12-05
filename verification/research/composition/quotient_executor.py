"""One versioned work counter spans R1 through R4 proposal and independent check."""
from .quotient_contracts import QuotientWorkBudget, MAX_WORK_R4
from .quotient_producer import propose_exact_quotient
from .quotient_verifier import verify_exact_quotient

def execute_exact_quotient(raw, *, work_limit=MAX_WORK_R4):
    budget=QuotientWorkBudget(work_limit)
    candidate=propose_exact_quotient(raw,budget)
    checked=verify_exact_quotient(raw,candidate,budget)
    return candidate,{**checked,"shared_work_units":budget.used}
