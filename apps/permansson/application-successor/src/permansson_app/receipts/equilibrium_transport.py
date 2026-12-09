"""Recompute R6 by primitive forward propagation and common row mass."""
from fractions import Fraction

from ..engines.equilibrium_transport import parse
from ..identity import canonical_bytes, rational_text, semantic_identity


def verify(subject, receipt):
    worlds, states, starts, region, horizon, game = parse(subject)
    p,q,R,C,eps = game
    utilities = [sum(p[i]*q[j]*matrix[i][j] for i in range(len(p)) for j in range(len(q)))
                 for matrix in (R,C)]
    deviations = [max(sum(q[j]*R[i][j] for j in range(len(q))) for i in range(len(p))),
                  max(sum(p[i]*C[i][j] for i in range(len(p))) for j in range(len(q)))]
    regret = [val-mean for val,mean in zip(deviations,utilities)]
    if max(regret)>eps:
        return False

    budgets, prefix = [], []
    for v,w in zip(worlds[:2],worlds[2:]):
        residual = Fraction(1)
        fields = {}
        for name in ("alpha","P","U"):
            first,second = getattr(v,name),getattr(w,name)
            common = min(sum(map(min, first[key],second[key])) for key in first)
            fields[name] = rational_text(1-common)
            residual *= common
        loss = 1-residual**horizon
        prefix.append(loss)
        budgets.append(dict(fields, joint=rational_text(1-residual), prefix=rational_text(loss)))

    def survive(w, start):
        mass = {start: Fraction(1)} if start in region else {}
        for _ in range(horizon):
            following = {}
            for (s,x),prob in mass.items():
                for a,ap in zip(w.actions, w.alpha[s,x]):
                    for xp,wp in zip(w.world, w.P[s,x,a]):
                        for sp,up in zip(w.strategic, w.U[s,x,a,xp]):
                            target = (sp,xp)
                            if target in region:
                                following[target] = following.get(target,0) + prob*ap*wp*up
            mass = following
        return sum(mass.values(),Fraction(0))

    effects, original, approximate = [], [], []
    for y in starts:
        a,b,c,d = [survive(w,y) for w in worlds]
        original.append(abs(a-b))
        approximate.append(abs(c-d))
        effects.append(dict(start=list(y),reference=rational_text(abs(a-b)),approximate=rational_text(abs(c-d))))
    lower = min(original)-sum(prefix)
    expected = {"subject":semantic_identity("R6",subject),"regret_original_units":list(map(rational_text,regret)),
                "legs":budgets, "effects":effects, "lower":rational_text(lower),"positive_transport":lower>0}
    return lower <= min(approximate) and canonical_bytes(receipt) == canonical_bytes(expected)
