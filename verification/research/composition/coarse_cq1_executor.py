"""One unchanged R4 versioned work counter across R1–R4b numerical passes."""
from .quotient_contracts import QuotientWorkBudget,MAX_WORK_R4
from .coarse_cq1_producer import propose_coarse_cq1
from .coarse_cq1_verifier import verify_coarse_cq1

def execute_coarse_cq1(raw,*,work_limit=MAX_WORK_R4):
    budget=QuotientWorkBudget(work_limit)
    wire=propose_coarse_cq1(raw,budget)
    checked=verify_coarse_cq1(raw,wire,budget)
    return wire,{**checked,"shared_work_units":budget.used}
