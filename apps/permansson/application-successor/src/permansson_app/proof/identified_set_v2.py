"""Reflect an entire declared rational family and all comparison starts in Lean.

Every hidden model is embedded in a common finite carrier by zero prior mass
and absorbing padding states. Original states, observations and all actions
are retained literally. The appended coverage theorem keeps the actual
count-law hypothesis visible; a timestamp string cannot discharge it.
"""
from fractions import Fraction
from hashlib import sha256

from ..composition_v2.identified_set import compute
from ..identity import canonical_bytes
from ..identification.checker import model_tables
from .finite_emit import rational_expr

MODULE = "PermanssonResearch.ApplicationBridge.IdentifiedSetReceiptV2"
MAX_SOURCE_BYTES = 1024 * 1024
MAX_RECEIVING_SAMPLES = 128


def _q(value):
    return rational_expr(Fraction(value))


def _vector(values):
    return "![" + ", ".join(values) + "]"


def emit_source(subject, evidence):
    compute(subject, evidence)
    design, data = subject["design"], subject["data"]
    models, starts, actions, categories, rows = (evidence["model_ids"], design["starts"],
                                                design["actions"], design["categories"], sorted(design["rows"]))
    nm, ns, na, nc, nr = map(len, (models, starts, actions, categories, rows))
    ny = max(len(design["models"][m]["states"]) for m in models)
    if data["kind"] == "categorical_counts" and any(design["rows"][r]["n"] > MAX_RECEIVING_SAMPLES for r in rows):
        raise ValueError("receiving count reflection supports at most 128 draws per row; numeric scope is separate")
    namespace = "IdentifiedSet_" + evidence["subject_sha256"]
    lines = [f"import {MODULE}", f"open {MODULE}", "open MeasureTheory", "open scoped BigOperators ENNReal",
             "set_option autoImplicit false", "set_option maxRecDepth 8192", f"namespace {namespace}"]
    literals = []
    source_lengths = []
    for model_id in models:
        states, prior, moves, sensors, reward = model_tables(design["models"][model_id], design)
        length = len(states)
        source_lengths.append(length)
        p = _vector([_vector([_q(prior[s][states[z]] if z < length else 0)
                               for z in range(ny)]) for s in starts])
        move = _vector([_vector([_vector([_q(moves[a][states[z]][states[y]] if z < length and y < length
                                               else int(z == y) if z >= length else 0)
                                            for y in range(ny)]) for z in range(ny)]) for a in actions])
        sensor = _vector([_vector([_vector([_q(sensors[a][states[y]][c] if y < length else int(j == 0))
                                              for j, c in enumerate(categories)]) for y in range(ny)]) for a in actions])
        rewards = _vector([_q(reward[states[y]] if y < length else 0) for y in range(ny)])
        literals.append("{ prior := " + p + ", transition := " + move + ", sensor := " + sensor +
                        ", reward := " + rewards + " }")
    lines += [f"def models : Fin {nm} → Model {ns} {na} {ny} {nc} := {_vector(literals)}",
              "theorem valid_models : ∀ m, Valid (models m) := by decide +kernel",
              f"def rowStart : Fin {nr} → Fin {ns} := " + _vector([str(starts.index(design["rows"][r]["start"])) for r in rows]),
              f"def rowAction : Fin {nr} → Fin {na} := " + _vector([str(actions.index(design["rows"][r]["action"])) for r in rows]),
              f"def baseline : Fin {na} := {actions.index(design['reference'])}",
              f"def intervention : Fin {na} := {actions.index(design['intervention'])}",
              f"def sampleSize : Fin {nr} → ℕ := " + _vector([str(design["rows"][r]["n"]) for r in rows]),
              f"def alpha : ℚ := {_q(design['alpha'])}"]
    if data["kind"] == "exact_law":
        observed = _vector([_vector([_q(data["rows"][r][c]) for c in categories]) for r in rows])
        lines += [f"def suppliedLaw : Fin {nr} → Fin {nc} → ℚ := {observed}",
                  f"def compatible (m : Fin {nm}) : Prop := ExactCompatible (models m) rowStart rowAction suppliedLaw"]
    else:
        counts = _vector([_vector([str(data["rows"][r][c]) for c in categories]) for r in rows])
        lines += [f"def suppliedCounts : Fin {nr} → Fin {nc} → ℕ := {counts}",
                  f"def compatible (m : Fin {nm}) : Prop := CountCompatible (models m) rowStart rowAction sampleSize suppliedCounts alpha"]
    admitted = _vector(["true" if m in evidence["numeric"]["accepted_models"] else "false" for m in models])
    effects = _vector([_vector([_q(t["effects"][s]) for s in starts]) for t in evidence["table"]])
    observed = _vector([_vector([_vector([_q(t["observed"][r][c]) for c in categories]) for r in rows])
                        for t in evidence["table"]])
    lines += [f"instance (m : Fin {nm}) : Decidable (compatible m) := by unfold compatible; infer_instance",
              f"def admitted : Fin {nm} → Bool := {admitted}",
              "theorem selected_models : ∀ m, admitted m = true ↔ compatible m := by decide +kernel",
              f"def observationTable : Fin {nm} → Fin {nr} → Fin {nc} → ℚ := {observed}",
              "theorem exact_observations : ∀ m r c, observation (models m) (rowStart r) (rowAction r) c =",
              "    observationTable m r c := by decide +kernel",
              f"def effectTable : Fin {nm} → Fin {ns} → ℚ := {effects}",
              "theorem exact_effects : ∀ m s, effect (models m) s baseline intervention = effectTable m s := by decide +kernel",
              "theorem actual_observations (m) (r) (c) :",
              "    (observationRow (models m) (valid_models m) (rowStart r) (rowAction r)).mass c =",
              "      (observationTable m r c : ℝ) := by",
              "  rw [observation_actual, exact_observations]",
              "#print axioms selected_models", "#print axioms actual_observations"]
    bounds = evidence["numeric"]["bounds"]
    declarations = ["selected_models", "actual_observations", "exact_effects"]
    if bounds is None:
        lines += ["theorem empty_compatible_set : ¬ ∃ m, compatible m := by decide +kernel",
                  "#print axioms empty_compatible_set"]
        declarations.append("empty_compatible_set")
    else:
        lo, hi, gap = (_q(bounds[k]) for k in ("signed_lower", "signed_upper", "min_absolute"))
        lines += [f"def lower : ℚ := {lo}", f"def upper : ℚ := {hi}", f"def gap : ℚ := {gap}",
                  "theorem all_bounds : BoundsCheck models admitted baseline intervention lower upper gap := by decide +kernel",
                  "theorem actual_bounds (m) (s) (member : compatible m) :",
                  "    (lower : ℝ) ≤ actualEffect (models m) (valid_models m) s baseline intervention ∧",
                  "    actualEffect (models m) (valid_models m) s baseline intervention ≤ (upper : ℝ) ∧",
                  "    (gap : ℝ) ≤ |actualEffect (models m) (valid_models m) s baseline intervention| := by",
                  "  exact checked_actual_bounds models valid_models admitted baseline intervention lower upper gap",
                  "    all_bounds m s ((selected_models m).mpr member)"]
        declarations.append("actual_bounds")
        for side in ("lower", "upper"):
            m, s = bounds[side + "_witness"]
            mi, si = models.index(m), starts.index(s)
            lines += [f"theorem {side}_attained : compatible {mi} ∧",
                      f"    actualEffect (models {mi}) (valid_models {mi}) {si} baseline intervention = ({side} : ℝ) := by",
                      "  constructor", "  · decide +kernel", "  · rw [effect_actual]",
                      f"    have h : effect (models {mi}) {si} baseline intervention = {side} := by decide +kernel",
                      "    exact_mod_cast h"]
            declarations.append(side + "_attained")
        witness = evidence["absolute_minimum_witness"]
        mi, si = models.index(witness["model_id"]), starts.index(witness["start"])
        lines += [f"theorem absolute_minimum_attained : compatible {mi} ∧",
                  f"    |actualEffect (models {mi}) (valid_models {mi}) {si} baseline intervention| = (gap : ℝ) := by",
                  "  constructor", "  · decide +kernel", "  · rw [effect_actual]",
                  f"    have h : |effect (models {mi}) {si} baseline intervention| = gap := by decide +kernel",
                  "    exact_mod_cast h"]
        declarations.append("absolute_minimum_attained")
        zero = bounds["zero_witness"]
        if zero is not None:
            mi, si = models.index(zero[0]), starts.index(zero[1])
            lines += [f"theorem zero_witness : compatible {mi} ∧",
                      f"    actualEffect (models {mi}) (valid_models {mi}) {si} baseline intervention = 0 := by",
                      "  constructor", "  · decide +kernel", "  · rw [effect_actual]",
                      f"    have h : effect (models {mi}) {si} baseline intervention = 0 := by decide +kernel",
                      "    exact_mod_cast h"]
            declarations.append("zero_witness")
        signs = bounds["signs"]
        lines += ["theorem exact_sign_set : ∀ m s, admitted m = true → " +
                  " ∨ ".join("effect (models m) s baseline intervention " +
                              ("< 0" if sign == -1 else "= 0" if sign == 0 else "> 0") for sign in signs) +
                  " := by decide +kernel"]
        declarations.append("exact_sign_set")
        lines += ["#print axioms " + name for name in declarations if name not in ("selected_models", "actual_observations", "exact_effects")]
    coverage = evidence["numeric"]["evidence"] == "prospective_conditional_coverage"
    if coverage:
        lines += ["theorem conditional_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)",
                  f"    (truth : Fin {nm}) (count : (i : Fin {nr} × Fin {nc}) → Ω → Fin (sampleSize i.1 + 1))",
                  "    (atomLaw : ∀ i (k : Fin (sampleSize i.1 + 1)), μ {ω | count i ω = k} =",
                  "      PermanssonResearch.Identification.binomialAtom (sampleSize i.1) k",
                  "        (ENNReal.ofReal ((observation (models truth) (rowStart i.1) (rowAction i.1) i.2 : ℚ) : ℝ))) :",
                  "    μ {ω | ∃ i, PermanssonResearch.Identification.binomialAtom (sampleSize i.1) (count i ω)",
                  "        (ENNReal.ofReal ((observation (models truth) (rowStart i.1) (rowAction i.1) i.2 : ℚ) : ℝ)) ≤",
                  f"      ENNReal.ofReal (alpha : ℝ) / Fintype.card (Fin {nr} × Fin {nc}) /",
                  "        ((sampleSize i.1 + 1 : ℕ) : ℝ≥0∞)} ≤ ENNReal.ofReal (alpha : ℝ) := by",
                  f"  exact PermanssonResearch.Identification.categorical_exclusion_le (I := Fin {nr} × Fin {nc}) μ",
                  f"    (fun i : Fin {nr} × Fin {nc} => sampleSize i.1) count",
                  f"    (fun i : Fin {nr} × Fin {nc} => ENNReal.ofReal ((observation (models truth) (rowStart i.1) (rowAction i.1) i.2 : ℚ) : ℝ))",
                  "    (ENNReal.ofReal (alpha : ℝ)) atomLaw", "#print axioms conditional_coverage"]
        declarations.append("conditional_coverage")
        lines += [
            "-- The literal rational checker is bounded on its own actual rejection event.",
            "theorem conditional_literal_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)",
            f"    (truth : Fin {nm}) (count : (i : Fin {nr} × Fin {nc}) → Ω → Fin (sampleSize i.1 + 1))",
            "    (atomLaw : ∀ i (k : Fin (sampleSize i.1 + 1)), μ {ω | count i ω = k} =",
            "      ENNReal.ofReal ((countMass (sampleSize i.1) k",
            "        (observation (models truth) (rowStart i.1) (rowAction i.1) i.2) : ℚ) : ℝ)) :",
            "    μ {ω | ¬ CountCompatible (models truth) rowStart rowAction sampleSize",
            "      (fun r c => count (r,c) ω) alpha} ≤ ENNReal.ofReal (alpha : ℝ) := by",
            "  simpa only [CountCompatible, not_forall, not_lt, Prod.exists,",
            "    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using",
            f"    rational_count_exclusion_le (I := Fin {nr} × Fin {nc}) μ",
            f"      (fun i : Fin {nr} × Fin {nc} => sampleSize i.1) count",
            f"      (fun i : Fin {nr} × Fin {nc} => observation (models truth) (rowStart i.1) (rowAction i.1) i.2) alpha atomLaw",
            "#print axioms conditional_literal_coverage",
        ]
        declarations.append("conditional_literal_coverage")
    source = "\n".join([*lines, f"end {namespace}", ""])
    if len(source.encode()) > MAX_SOURCE_BYTES:
        raise ValueError("literal identified-set source exceeds the receiving source budget")
    metadata = {"format": "Permansson.App.IdentifiedSetLeanCandidate.v2",
                "subject_sha256": evidence["subject_sha256"], "evidence_sha256": sha256(canonical_bytes(evidence)).hexdigest(),
                "source_sha256": sha256(source.encode()).hexdigest(), "module": MODULE,
                "declarations": [namespace + "." + name for name in declarations],
                "model_ids": models, "starts": starts, "hidden_source_lengths": source_lengths,
                "hidden_carrier_size": ny, "padding": "ZERO_PRIOR_ABSORBING_UNREACHABLE_ROWS",
                "coverage_premise": "ACTUAL_REGISTERED_COUNT_LAWS_REQUIRED" if coverage else "NOT_REQUESTED",
                "compiler_status": "NOT_EXECUTED", "empirical_model_membership": "NOT_ESTABLISHED"}
    return source, metadata
