"""Reflect a checked R6 candidate into literal Lean input for the receiving port."""
import argparse
from fractions import Fraction
from pathlib import Path

from ..engines.equilibrium_transport import parse
from ..generalized_candidate import compute
from ..strict_json import strict_read
from .finite_emit import rational_expr

MODULE = "PermanssonResearch.ApplicationBridge.ReifiedR6"


def vector(entries):
    return "!["+ ", ".join(entries) + "]"


def literal_table(axes, leaf, keys=()):
    if not axes:
        return rational_expr(leaf(keys))
    return vector([literal_table(axes[1:],leaf,(*keys,k)) for k in axes[0]])


def world_lines(name,w):
    S,X,A = w.strategic,w.world,w.actions
    if len(S)*len(X)*len(A)*(1+len(X)*(1+len(S))) > 1500:
        raise ValueError("R6 receiving source exceeds its literal table budget")
    alpha = literal_table((S,X,A),lambda t:w.alpha[t[:2]][A.index(t[2])])
    physical = literal_table((S,X,A,X),lambda t:w.P[t[:3]][X.index(t[3])])
    update = literal_table((S,X,A,X,S),lambda t:w.U[t[:4]][S.index(t[4])])
    return [f"def {name} : FiniteWorldInput {len(S)} {len(X)} {len(A)} where",
            "  feasible := fun _ _ _ => True",
            f"  alpha := {alpha}",f"  world := {physical}", f"  update := {update}",
            "  alpha_nonneg := by decide +kernel","  alpha_zero_of_infeasible := by simp",
            "  world_nonneg := by decide +kernel","  update_nonneg := by decide +kernel",
            "  alpha_sum_one := by decide +kernel","  world_sum_one := by decide +kernel",
            "  update_sum_one := by decide +kernel"]


def emit_source(request, receipt):
    compute(request, receipt)
    if request["capability"] != "equilibrium_transport" or request["mode"] != "exact":
        raise ValueError("the R6 port accepts checked equilibrium transport instances")
    worlds, states, starts, region, horizon, (p,q,R,C,eps) = parse(request["subject"])
    out = ["import PermanssonResearch.Composition.EquilibriumSurvivalPort",
           f"namespace {MODULE}", "open PermanssonResearch.ApplicationBridge",
           "open PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt",
           "open PermanssonResearch.Composition.EquilibriumTransport",
           "set_option autoImplicit false", "set_option maxRecDepth 8192"]
    for name,w in zip(("refWorld","refActionWorld","approxWorld","approxActionWorld"),worlds):
        out.extend(world_lines(name,w))
    ns,nx,m,n = len(worlds[0].strategic), len(worlds[0].world), len(p),len(q)
    def row(policy,idx):
        return vector([rational_expr(v) for v in policy])+" "+idx
    def matrix(mat):
        return vector([vector([rational_expr(v) for v in line]) for line in mat])+" a b"
    def point(y):
        return f"({worlds[0].strategic.index(y[0])}, {worlds[0].world.index(y[1])})"
    def points(ys):
        return "{"+", ".join(point(y) for y in ys)+"}"
    def budget(leg):
        return "⟨"+", ".join(rational_expr(Fraction(leg[k])) for k in ("alpha","P","U"))+"⟩"
    result = receipt["result"]
    ref = min(Fraction(item["reference"]) for item in result["effects"])
    out += [f"def rows : Receipt {ns} {nx} {m} {n} where",
            "  refBase := refWorld", "  refAction := refActionWorld",
            "  approxBase := approxWorld", "  approxAction := approxActionWorld",
            "  referenceFeasible := rfl", "  approximateFeasible := rfl", "  commonFeasible := rfl",
            "  rowPayoff := fun _ a b => "+matrix(R), "  colPayoff := fun _ b a => "+matrix(C),
            "  rowPolicy := fun _ a => "+row(p,"a"),"  colPolicy := fun _ b => "+row(q,"b"),
            "  epsilon := "+rational_expr(eps), "  baseErrors := "+budget(result["legs"][0]),
            "  treatedErrors := "+budget(result["legs"][1]),
            f"def subject : Subject {ns} {nx} {m} {n} where", "  rows := rows",
            "  comparison := "+points(starts), "  property := "+points(region),
            f"  horizon := {horizon}", "  first := "+point(starts[0]),"  second := "+point(starts[1]),
            "  first_mem := by decide +kernel","  second_mem := by decide +kernel",
            "  two_starts := by decide +kernel", "  referenceMargin := "+rational_expr(ref),
            "theorem premises_checked : decide (Premises subject) = true := by decide +kernel",
            "theorem original_margin_transport : Guarantee subject := checked_port subject premises_checked",
            "theorem lower_arithmetic : subject.referenceMargin - (prefixLoss rows.baseErrors subject.horizon +",
            "    prefixLoss rows.treatedErrors subject.horizon) = "+rational_expr(Fraction(result["lower"]))+
            " := by decide +kernel", "#print axioms original_margin_transport","#print axioms lower_arithmetic",
            f"end {MODULE}"]
    source = "\n".join(out)+"\n"
    if len(source.encode())>512*1024:
        raise ValueError("R6 source exceeds bounded reflection scope")
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("request","receipt","output"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    _,request = strict_read(args.request)
    _,receipt = strict_read(args.receipt)
    source = emit_source(request,receipt)
    with args.output.open("x",encoding="utf-8") as stream:
        stream.write(source)


if __name__ == "__main__":
    main()
