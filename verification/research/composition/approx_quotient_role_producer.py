"""R4c1 exact finite arithmetic, not a compiler or external proof receipt.

Given a *verified* fine matrix, an independently verified coarse matrix and
a declared type-respecting projection, calculate a proposed role record.
The independent consumer must recheck the underlying source and this record.
"""
from fractions import Fraction
from permansson_app.engines.cq1 import killed_survival
from permansson_app.identity import rational_text
from .contracts import require

def propose_role(K,C,states,coarse_states,projection,fibers,selected,coarse_selected,horizon):
    pushed = [[sum((row[j] for j in f),Fraction(0)) for f in fibers] for row in K]
    row_errors = [sum((abs(v-C[projection[i]][c]) for c,v in enumerate(row)),Fraction(0))/2
                  for i,row in enumerate(pushed)]
    delta = max(row_errors)
    bounds = [1-(1-delta)**t for t in range(horizon+1)]
    fine = [killed_survival(K,states,selected,t) for t in range(horizon+1)]
    coarse = [killed_survival(C,coarse_states,coarse_selected,t) for t in range(horizon+1)]
    errors = [[abs(row[i]-coarse[t][c]) for i,c in enumerate(projection)]
              for t,row in enumerate(fine)]
    require(all(v <= bounds[t] for t,row in enumerate(errors) for v in row),
            "projected property exceeds geometric envelope")
    wire=lambda rows:[list(map(rational_text,row)) for row in rows]
    return {"projected_rows":wire(pushed),"row_tv":list(map(rational_text,row_errors)),
            "defect":rational_text(delta),"envelope":list(map(rational_text,bounds)),
            "fine_table":wire(fine),"coarse_table":wire(coarse),"errors":wire(errors)}
