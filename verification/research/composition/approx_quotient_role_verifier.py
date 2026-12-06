"""Independent R4c1 finite role verifier, with no producer import.

A literal result is an arithmetic candidate only. Neither typed source
admissibility nor an upstream receipt can be inferred from these matrices.
"""
from fractions import Fraction
from permansson_app.identity import canonical_bytes, rational_text
from .contracts import require, keys

def checked_matrix(rows,n):
    require(type(rows) in (tuple,list) and len(rows)==n and n>0,"invalid square matrix")
    K=[]
    for row in rows:
        require(type(row) in (tuple,list) and len(row)==n,"invalid row shape")
        require(all(type(v) is Fraction and 0<=v<=1 for v in row),"non-rational probability")
        require(sum(row,Fraction(0))==1,"non-stochastic row")
        K.append(tuple(row))
    return tuple(K)

def _table(K,chosen,h):
    v=[Fraction(i in chosen) for i in range(len(K))]
    rows=[v]
    for _ in range(h):
        v=[sum((p*x for p,x in zip(K[i],v)),Fraction(0)) if i in chosen else Fraction(0)
           for i in range(len(K))]
        rows.append(v)
    return rows

def check_role(K,C,states,coarse_states,projection,fibers,selected,coarse_selected,horizon,receipt):
    n,m=len(states),len(coarse_states)
    require(1<=m<n<=6 and type(horizon) is int and 0<=horizon<=6,
            "unsupported finite role dimensions")
    require(len(set(states))==n and len(set(coarse_states))==m,"duplicate state")
    K,C=checked_matrix(K,n),checked_matrix(C,m)
    require(len(projection)==n and all(type(c) is int and 0<=c<m for c in projection)
            and set(projection)==set(range(m)),"non-surjective projection")
    expected_fibers=tuple(tuple(i for i,c in enumerate(projection) if c==j) for j in range(m))
    require(type(fibers) in (tuple,list) and len(fibers)==m and
            all(type(f) in (tuple,list) and len(f)>0 and
                all(type(i) is int and 0<=i<n for i in f) for f in fibers),
            "invalid typed fiber inventory")
    require(tuple(tuple(f) for f in fibers)==expected_fibers,"incomplete fiber inventory")
    require(len(set(selected))==len(selected)>0 and set(selected)<=set(states) and
            len(set(coarse_selected))==len(coarse_selected)>0 and
            set(coarse_selected)<=set(coarse_states),"invalid selected state set")
    coarse_set={i for i,s in enumerate(coarse_states) if s in coarse_selected}
    fine_set={i for i,s in enumerate(states) if s in selected}
    require(fine_set=={i for i,c in enumerate(projection) if c in coarse_set},
            "property does not descend to complete fibers")
    rows=[]
    for row in K:
        out=[Fraction(0) for _ in range(m)]
        for j,p in enumerate(row):
            out[projection[j]]+=p
        rows.append(out)
    defects=[]
    for i,row in enumerate(rows):
        # Equivalent event-TV form: sum of positive differences.
        defects.append(sum((max(Fraction(0),p-q) for p,q in zip(row,C[projection[i]])),Fraction(0)))
    delta=max(defects)
    bounds=[1-(1-delta)**t for t in range(horizon+1)]
    fine,coarse=_table(K,fine_set,horizon),_table(C,coarse_set,horizon)
    errors=[[abs(fine[t][i]-coarse[t][c]) for i,c in enumerate(projection)]
            for t in range(horizon+1)]
    require(all(e<=bounds[t] for t,row in enumerate(errors) for e in row),
            "geometric property bound violated")
    wire=lambda rows:[list(map(rational_text,row)) for row in rows]
    expected={"projected_rows":wire(rows),"row_tv":list(map(rational_text,defects)),
              "defect":rational_text(delta),"envelope":list(map(rational_text,bounds)),
              "fine_table":wire(fine),"coarse_table":wire(coarse),"errors":wire(errors)}
    keys(receipt,expected)
    require(canonical_bytes(receipt)==canonical_bytes(expected),"false or foreign role arithmetic")
    return expected
