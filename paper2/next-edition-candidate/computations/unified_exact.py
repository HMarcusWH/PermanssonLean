"""Independent exact calculations for the new manuscript examples.

These are finite neutral examples, not application qualification or empirical
inference. Uses only Python's standard library and runs outside a checkout.
"""
from fractions import Fraction as F
import json


def normalize(entries, labels):
    counts={label:F(0) for label in labels}
    for label,value in entries:
        if label not in counts or value<0: raise ValueError('invalid labelled mass')
        counts[label]+=value
    total=sum(counts.values())
    if total<=0: raise ValueError('zero total')
    return {k:v/total for k,v in counts.items()},total


def tv(p,q):
    if set(p)!=set(q): raise ValueError('carrier mismatch')
    return sum(abs(p[k]-q[k]) for k in p)/2


def abs_interval(lo,hi):
    if lo>hi: raise ValueError('reversed interval')
    return (-hi if hi<0 else lo if lo>0 else F(0),max(abs(lo),abs(hi)))


def calculate():
    first,total=normalize([('a',F(2)),('a',F(1)),('b',F(3))],['a','b'])
    second,other=normalize([('a',F(1)),('b',F(1))],['a','b'])
    assert first==second=={'a':F(1,2),'b':F(1,2)} and total!=other
    killed={k:v if k=='a' else F(0) for k,v in first.items()}
    assert sum(killed.values())==F(1,2)
    pairs=[(0,0),(0,1),(1,0),(1,1)]
    p={k:F(k[0]==k[1],2) for k in pairs};q={k:F(k[0]!=k[1],2) for k in pairs}
    assert tv(p,q)==1
    for axis in (0,1):
        assert [sum(v for k,v in p.items() if k[axis]==z) for z in (0,1)]==[F(1,2),F(1,2)]
        assert [sum(v for k,v in q.items() if k[axis]==z) for z in (0,1)]==[F(1,2),F(1,2)]
    loss=1-(1-F(1,10))**3
    assert loss==F(271,1000) and 1-2*loss==F(229,500)
    absolute=[abs_interval(F(-3,5),F(-2,5)),abs_interval(F(1,3),F(1,2))]
    assert min(x[0] for x in absolute)==F(1,3)
    assert abs_interval(F(-1,10),F(1,5))[0]==0
    # max 2*x + y, x+y<=1, x,y>=0: x=(1,0), y_dual=2.
    optimum=F(2);primal=(F(1),F(0));dual=F(2)
    assert sum(primal)<=1 and dual>=2 and dual>=1
    assert 2*primal[0]+primal[1]==dual==optimum
    # For any real feasible point, weak duality gives 2*x+y<=2*(x+y)<=2.
    return {'format':'Permansson.NextEdition.NeutralExamples.v2',
            'normalized_law':{k:str(v) for k,v in first.items()},'raw_totals':[str(total),str(other)],
            'joint_TV':str(tv(p,q)),'one_leg_loss':str(loss),'two_leg_margin_lower':str(1-2*loss),
            'absolute_uniform_lower':str(min(x[0] for x in absolute)),
            'lp_maximum':'2','arithmetic':'fractions.Fraction',
            'kernel_execution':False,'application_qualification':False,'empirical_claim':False}


if __name__=='__main__':
    print(json.dumps(calculate(),indent=2,sort_keys=True))
