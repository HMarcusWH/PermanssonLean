"""Emit a consumer-owned Lean instance for a supported generalized candidate receipt."""
import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path

from ..generalized_candidate import compute
from ..history_contract import parse
from ..strict_json import strict_read
from .ct_budget_emit import emit_budget
from .ct_interval_emit import emit_endpoint
from .ct_killed_emit import emit_killed
from .equilibrium_transport import emit_source


def history_source(request, receipt):
    """Reflect the complete one-tick marked law for a two-state deterministic protocol."""
    subject, result = parse(request["subject"]), receipt["result"]
    if (subject.horizon != 1 or len(subject.states) != 2 or len(subject.labels) != 2 or
            len(subject.marks) != 2 or set(subject.pair) != set(subject.states) or
            any(len(row) != 1 or row[0][2] != 1 for states in subject.rows.values()
                for row in states.values())):
        raise ValueError("the history proof profile requires two states, labels and marks, deterministic rows, and one tick")

    def bit(domain, value):
        return ("false", "true")[domain.index(value)]

    name = "History_" + subject.digest
    lines = ["import PermanssonResearch.HistorySemantics.Signature",
             "open PermanssonResearch.ActionTrace PermanssonResearch.HistorySemantics",
             f"namespace {name}", "noncomputable def kernel : Bool → Bool → Row (Bool × Bool)"]
    for label, state in product(subject.labels, subject.states):
        mark, target, _ = subject.rows[label][state][0]
        lines.append(f"  | {bit(subject.labels,label)}, {bit(subject.states,state)} => "
                     f"Row.pure ({bit(subject.marks,mark)}, {bit(subject.states,target)})")
    same = str(subject.readouts[subject.states[0]] == subject.readouts[subject.states[1]]).lower()
    lines.extend(["noncomputable def model : Protocol Bool Bool Bool Bool :=",
                  f"  ⟨(fun s => s && !{same}), {bit(subject.labels,subject.baseline)}, kernel⟩"])
    for li, label in enumerate(subject.labels):
        for si, state in enumerate(subject.pair):
            for wi, word in enumerate(result["words"]):
                mass = Fraction(result["laws"][label][si][wi])
                if mass not in (0, 1):
                    raise ValueError("non-deterministic law in selected history receipt")
                decl = f"marked_{li}_{si}_{wi}"
                lines += [f"theorem {decl} :",
                          f"    (future model 1 (fun _ => {bit(subject.labels,label)}) {bit(subject.states,state)}).expect",
                          f"      (fun w => if w 0 = {bit(subject.marks,word[0])} then 1 else 0) = {mass} := by",
                          "  simp [future, model, kernel]", f"#print axioms {decl}"]
    return "\n".join([*lines, f"end {name}", ""])


def instance(request, receipt):
    """The verifier reconstructs the exact receipt before selecting a proof scope."""
    compute(request, receipt)
    capability = request["capability"]
    if capability == "equilibrium_transport":
        return emit_source(request, receipt)
    if capability == "history_quotient":
        return history_source(request, receipt)
    if capability == "ct_uniformization":
        if request["subject"]["quantity"] == "killed":
            return emit_killed(request["subject"], receipt["result"])
        if request["subject"]["quantity"] in ("error", "margin"):
            return emit_budget(request["subject"], receipt["result"])
        return emit_endpoint(request["subject"], receipt["result"])
    raise ValueError("no receiving Lean instance for this capability")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("request", "receipt", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    source = instance(strict_read(args.request)[1], strict_read(args.receipt)[1])
    with args.output.open("x", encoding="utf-8") as output:
        output.write(source)


if __name__ == "__main__":
    main()
