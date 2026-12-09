"""Literal receiving source for the full selected finite rational history model.

No proof result is returned here: generated source must be compiled and its
axioms audited by the receiving executor. The old binary one-tick route is
unchanged. All names, rows, readouts, initial masses, labels, marks, restart
states, stages, horizons, comparison states and checked partition rounds are
bound to the original subject.
"""
from fractions import Fraction
import json

from ..history_contract import parse
from ..receipts.history_evidence_v2 import MODULE, verify
from .control_emit import _fin_case, _finset, _nat_case
from .finite_emit import rational_expr

MAX_SOURCE_BYTES = 1024 * 1024


def emit_source(subject, evidence):
    if not verify(subject, evidence):
        raise ValueError("history reflection requires the independently verified complete evidence")
    parsed = parse(subject)
    result, trace = evidence["result"], evidence["refinement_trace"]
    ns, nj, nm = len(parsed.states), len(parsed.labels), len(parsed.marks)
    state_id = {name: i for i, name in enumerate(parsed.states)}
    mark_id = {name: i for i, name in enumerate(parsed.marks)}
    readouts = list(dict.fromkeys(parsed.readouts[s] for s in parsed.states))
    nclasses = len(result["classes"])
    namespace = "HistoryV2_" + parsed.digest
    lines = [
        f"import {MODULE}",
        "open PermanssonResearch.ActionTrace PermanssonResearch.HistorySemantics",
        "open PermanssonResearch.ApplicationBridge.HistoryQuotientReceiptV2",
        "set_option autoImplicit false",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 8000000",
        f"namespace {namespace}",
        "-- Exact declared symbol order: " + json.dumps({
            "states": parsed.states, "labels": parsed.labels, "marks": parsed.marks,
            "readouts": readouts, "comparison": parsed.comparison,
        }, sort_keys=True, separators=(",", ":")),
        f"-- Subject SHA-256: {parsed.digest}",
    ]

    def vector(name, values, domain, codomain):
        lines.append(f"def {name} : Fin {domain} → {codomain} := fun i => "
                     + _fin_case("i", list(values), domain))

    label_rows = []
    for label in parsed.labels:
        state_rows = []
        for state in parsed.states:
            term = "(0 : ℚ)"
            for mark, target, weight in reversed(parsed.rows[label][state]):
                term = (f"(if e = (({mark_id[mark]} : Fin {nm}), ({state_id[target]} : Fin {ns})) "
                        f"then {rational_expr(weight)} else {term})")
            state_rows.append(term)
        label_rows.append(_fin_case("s", state_rows, ns))
    lines += [
        f"def mass : Fin {nj} → Fin {ns} → Fin {nm} × Fin {ns} → ℚ := fun j s e => "
            + _fin_case("j", label_rows, nj),
        "theorem rows_checked : RowChecks mass := by decide +kernel",
    ]
    vector("readout", map(str, (readouts.index(parsed.readouts[s]) for s in parsed.states)), ns, "ℕ")
    lines.append(f"def baseline : Fin {nj} := {parsed.labels.index(parsed.baseline)}")
    lines.append("noncomputable def model := protocol mass rows_checked readout baseline")
    vector("initial", (rational_expr(parsed.initial[s]) for s in parsed.states), ns, "ℚ")
    lines += [
        "theorem initial_nonnegative : ∀ s, 0 ≤ initial s := by decide +kernel",
        "theorem initial_total : ∑ s, initial s = 1 := by decide +kernel",
        "noncomputable def initialLaw := realRow initial initial_nonnegative initial_total",
    ]
    vector("restart", (str(state_id[s]) for s in parsed.pair), 2, f"Fin {ns}")
    vector("support", (rational_expr(Fraction(v)) for v in result["pair_support"]), 2, "ℚ")
    lines += [
        f"theorem support_checked : ∀ i, pastMass mass baseline initial {parsed.stage} (restart i) = support i := by decide +kernel",
        "theorem support_positive : ∀ i, 0 < support i := by decide +kernel",
        "theorem actual_restart_support (i : Fin 2) :",
        f"    0 < (pastLaw model initialLaw {parsed.stage}).mass (restart i) := by",
        "  dsimp only [model, initialLaw]",
        "  rw [pastMass_actual, support_checked]",
        "  exact_mod_cast support_positive i",
    ]

    for k, blocks in enumerate(trace):
        code = {s: state_id[block[0]] for block in blocks for s in block}
        vector(f"code{k}", (str(code[s]) for s in parsed.states), ns, f"Fin {ns}")
        lines.append(f"theorem code{k}_idempotent : ∀ s, code{k} (code{k} s) = code{k} s := by decide +kernel")
        if k == 0:
            lines += [
                "theorem readout_seed : ∀ x y, code0 x = code0 y ↔ readout x = readout y := by decide +kernel",
                "theorem round0 : Setoid.ker code0 = partition model 0 := by",
                "  apply Setoid.ext",
                "  intro x y",
                "  exact readout_seed x y",
            ]
        else:
            lines += [
                f"theorem refinement{k} : RefinementChecks mass code{k-1} code{k} := by decide +kernel",
                f"theorem round{k} : Setoid.ker code{k} = partition model {k} := by",
                f"  have h := checked_refinement mass rows_checked readout baseline code{k-1} code{k}",
                f"    code{k-1}_idempotent refinement{k}",
                f"  change Setoid.ker code{k} = refinesStep model (partition model {k-1})",
                f"  rw [← round{k-1}]",
                "  exact h",
            ]
    last = len(trace) - 1
    lines += [
        f"theorem final_fixed_check : RefinementChecks mass code{last} code{last} := by decide +kernel",
        f"theorem final_readout : ∀ x y, code{last} x = code{last} y → readout x = readout y := by decide +kernel",
        f"theorem exact_stable_partition : Setoid.ker code{last} = stablePartition model := by",
        f"  apply stable_eq_of_round model code{last} {last} round{last}",
        "  · exact final_readout",
        f"  · exact checked_refinement mass rows_checked readout baseline code{last} code{last}",
        f"      code{last}_idempotent final_fixed_check",
        f"theorem every_marked_property (n : ℕ) (labels : Fin n → Fin {nj})",
        f"    (score : (Fin n → Fin {nm}) → ℕ → ℝ) (x y : Fin {ns})",
        f"    (same : code{last} x = code{last} y) :",
        "    markedValue model n labels score x = markedValue model n labels score y :=",
        f"  same_class_value model code{last} exact_stable_partition n labels score x y same",
        # Match the classical quotient enumeration used by RegimeTransport,
        # without replacing the computable decision instances of literal checks.
        "open scoped Classical in",
        f"theorem quotient_property (n : ℕ) (labels : Fin n → Fin {nj})",
        f"    (score : (Fin n → Fin {nm}) → ℕ → ℝ) (state : Fin {ns}) :",
        "    markedValue (coarseProtocol model) n labels score (Quotient.mk _ state) =",
        "      markedValue model n labels score state := markedValue_transport model n labels score state",
    ]

    blocks = result["classes"]
    class_index = {state: i for i, block in enumerate(blocks) for state in block}
    vector("representative", (str(state_id[block[0]]) for block in blocks), nclasses, f"Fin {ns}")
    vector("classIndex", (str(class_index[s]) for s in parsed.states), ns, f"Fin {nclasses}")
    vector("classReadout", (str(readouts.index(name)) for name in result["readouts"]), nclasses, "ℕ")
    lines += [
        "theorem readout_table : ∀ c, readout (representative c) = classReadout c := by decide +kernel",
        f"def comparison : Finset (Fin {ns}) := {_finset([state_id[s] for s in parsed.comparison], ns)}",
        f"def comparisonImage : Finset (Fin {nclasses}) := {_finset(result['comparison_image'], nclasses)}",
        "theorem comparison_image : comparison.image classIndex = comparisonImage := by decide +kernel",
    ]
    coarse_tables = []
    for label in parsed.labels:
        by_class = []
        for row in result["quotient_rows"][label]:
            by_mark = [_fin_case("d", [rational_expr(Fraction(v)) for v in
                                       row[m*nclasses:(m+1)*nclasses]], nclasses) for m in range(nm)]
            by_class.append(_fin_case("m", by_mark, nm))
        coarse_tables.append(_fin_case("c", by_class, nclasses))
    lines += [
        f"def quotientTable : Fin {nj} → Fin {nclasses} → Fin {nm} → Fin {nclasses} → ℚ := fun j c m d => "
            + _fin_case("j", coarse_tables, nj),
        "theorem quotient_table_checked : ∀ j c m d,",
        f"    aggregate mass code{last} j (representative c) (m, representative d) = quotientTable j c m d := by decide +kernel",
        f"theorem quotient_rows_actual (j : Fin {nj}) (c : Fin {nclasses}) (m : Fin {nm}) (d : Fin {nclasses}) :",
        f"    ((model.row j (representative c)).map (fun e => (e.1, code{last} e.2))).mass (m, representative d) =",
        "      (quotientTable j c m d : ℝ) := by",
        "  dsimp only [model]",
        "  rw [aggregate_actual, quotient_table_checked]",
    ]

    laws = []
    for label in parsed.labels:
        laws.append(_fin_case("i", [_nat_case("k", [rational_expr(Fraction(v)) for v in row], "0")
                                    for row in result["laws"][label]], 2))
    lines += [
        f"def wordIndex (word : Fin {parsed.horizon} → Fin {nm}) : ℕ :=",
        f"  ∑ i : Fin {parsed.horizon}, (word i).val * {nm}^({parsed.horizon}-1-i.val)",
        f"def literalLaw : Fin {nj} → Fin 2 → ℕ → ℚ := fun j i k => " + _fin_case("j", laws, nj),
        f"theorem complete_laws_checked : ∀ j i (word : Fin {parsed.horizon} → Fin {nm}),",
        f"    wordMass mass j {parsed.horizon} word (restart i) = literalLaw j i (wordIndex word) := by decide +kernel",
        f"theorem actual_complete_law (j : Fin {nj}) (i : Fin 2) (word : Fin {parsed.horizon} → Fin {nm}) :",
        f"    (future model {parsed.horizon} (fun _ => j) (restart i)).mass word =",
        "      (literalLaw j i (wordIndex word) : ℝ) := by",
        "  dsimp only [model]",
        "  rw [wordMass_actual, complete_laws_checked]",
        "theorem signature_checked : (readout (restart 0) = readout (restart 1) ∧",
        f"    ∀ j (word : Fin {parsed.horizon} → Fin {nm}), literalLaw j 0 (wordIndex word) = literalLaw j 1 (wordIndex word)) ↔",
        f"      {str(result['equal_signature']).lower()} = true := by decide +kernel",
        "theorem exact_signature :",
        f"    (signature model {parsed.horizon} (restart 0) = signature model {parsed.horizon} (restart 1)) ↔",
        f"      {str(result['equal_signature']).lower()} = true := by",
        "  dsimp only [model]",
        "  rw [signature_iff_wordMass]",
        "  simp_rw [complete_laws_checked]",
        "  simpa using signature_checked",
    ]
    tvs = []
    for label in parsed.labels:
        left, right = result["laws"][label]
        tvs.append(sum((abs(Fraction(p)-Fraction(q)) for p, q in zip(left, right)), Fraction(0))/2)
    vector("labelTV", (rational_expr(value) for value in tvs), nj, "ℚ")
    lines += [
        f"def maxTV : ℚ := {rational_expr(Fraction(result['max_tv']))}",
        "theorem label_tv_checked : ∀ j,",
        f"    (∑ word : Fin {parsed.horizon} → Fin {nm}, |literalLaw j 0 (wordIndex word) - literalLaw j 1 (wordIndex word)|) / 2 = labelTV j := by decide +kernel",
        "theorem exact_maximum_tv : (∀ j, labelTV j ≤ maxTV) ∧ (∃ j, labelTV j = maxTV) := by decide +kernel",
        f"theorem actual_label_halfL1 (j : Fin {nj}) :",
        f"    (∑ word : Fin {parsed.horizon} → Fin {nm}, |(future model {parsed.horizon} (fun _ => j) (restart 0)).mass word -",
        f"      (future model {parsed.horizon} (fun _ => j) (restart 1)).mass word|) / 2 = (labelTV j : ℝ) := by",
        "  simp_rw [actual_complete_law]",
        "  exact_mod_cast label_tv_checked j",
        "#print axioms actual_restart_support",
        "#print axioms exact_stable_partition",
        "#print axioms every_marked_property",
        "#print axioms quotient_property",
        "#print axioms quotient_rows_actual",
        "#print axioms actual_complete_law",
        "#print axioms exact_signature",
        "#print axioms actual_label_halfL1",
        f"end {namespace}",
        "",
    ]
    source = "\n".join(lines)
    if len(source.encode("utf-8")) > MAX_SOURCE_BYTES:
        raise ValueError("literal history source exceeds the receiving-source byte budget")
    return source
