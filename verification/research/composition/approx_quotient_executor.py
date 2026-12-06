"""One deterministic counter shared by R3 and the R4c proposal/consumer."""
from .quotient_contracts import QuotientWorkBudget, MAX_WORK_R4
from .approx_quotient_producer import propose_approximate_quotient
from .approx_quotient_verifier import verify_approximate_quotient

def execute_approximate_quotient(raw,*,work_limit=MAX_WORK_R4):
    budget=QuotientWorkBudget(work_limit)
    candidate=propose_approximate_quotient(raw,budget)
    checked=verify_approximate_quotient(raw,candidate,budget)
    return candidate,{**checked,"shared_work_units":budget.used}
