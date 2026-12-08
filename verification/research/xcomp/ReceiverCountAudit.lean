import PermanssonResearch.Compatibility.FFBBPSelectedCounts
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let name := `PermanssonResearch.Compatibility.SelectedCounts.selected
  let info ← getConstInfo name
  unless info.isTheorem do throwError "expected theorem"
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do throwError "undeclared axiom {ax}"
  let record := Json.mkObj [("declaration", toJson name.toString), ("type", toJson (reprStr info.type)),
    ("universes", toJson (info.levelParams.map Name.toString)),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort (· < ·)))]
  liftIO <| IO.println ("XCOMP_RECEIVER " ++ record.compress)
