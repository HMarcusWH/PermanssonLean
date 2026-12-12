"""Reflect complete-domain actual same-clock interval compositions into Lean."""
from fractions import Fraction

from ..composition_v2.clock_margin import ROLES, compute, parse
from ..finite_world import induced_kernel
from .ct_interval_emit import _real
from .equilibrium_transport import world_lines
from .finite_emit import rational_expr

MODULE = "PermanssonResearch.ApplicationBridge.ReifiedFullClockR7V2"


def _vec(items):
    return "![" + ", ".join(items) + "]"


def emit_source(raw, evidence):
    compute(raw, evidence)
    worlds, states, starts, initials, requests, domain = parse(raw)
    ns, nx = len(worlds[0].strategic), len(worlds[0].world)
    N, time, rate = raw["order"], Fraction(raw["time"]), Fraction(raw["clock_rate"])
    kind = raw["property"]["kind"]
    aliases = ("B", "J", "C", "D")
    out = ["import PermanssonResearch.ContinuousTime.FullDomainIntervalPortV2",
           "import PermanssonResearch.Composition.EquilibriumTransportBinding", "import Mathlib.Tactic",
           "open MeasureTheory Set PermanssonResearch.ApplicationBridge",
           "open PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt",
           "open PermanssonResearch.Composition.FinitePrimitiveSurvival",
           "open PermanssonResearch.Composition.EquilibriumTransport",
           "open PermanssonResearch.ContinuousTime",
           "open PermanssonResearch.ContinuousTime.FullDomainIntervalPortV2",
           f"namespace {MODULE}", "set_option maxRecDepth 16384", "set_option maxHeartbeats 8000000",
           f"noncomputable def r : PositiveRate := ⟨{_real(rate)}, by norm_num⟩"]
    def point(y):
        return f"({worlds[0].strategic.index(y[0])}, {worlds[0].world.index(y[1])})"
    def table(vals, real=False):
        formatter = _real if real else rational_expr
        return _vec([_vec([formatter(Fraction(vals[s*nx+x])) for x in range(nx)]) for s in range(ns)])
    def state_def(name, vals, real=False):
        return f"{'noncomputable ' if real else ''}def {name} (y : State {ns} {nx}) : {'ℝ' if real else 'ℚ'} := {table(vals, real)} y.1 y.2"
    def cases(var):
        return f"obtain ⟨s,x⟩ := {var}\n  fin_cases s <;> fin_cases x <;> "
    sums = "Fintype.sum_prod_type, Fin.sum_univ_succ"
    for alias, world in zip(aliases, worlds):
        out.extend(world_lines("w" + alias, world))
        out += [f"noncomputable def generator{alias} := generator (typedMatrix w{alias}) r.val",
                f"theorem generator{alias}_valid : IsGenerator generator{alias} := generator_isGenerator (typed_stochastic w{alias}) (by norm_num [r])"]
    out += ["theorem reference_role_checked : HeldKernels wB wJ := by decide +kernel",
            "theorem approximate_role_checked : HeldKernels wC wD := by decide +kernel"]
    if kind == "killed":
        mask = raw["property"]["region"]
        region = "{" + ", ".join(point(y) for y, keep in zip(states, mask) if keep) + "}"
        out += [f"def Q : Finset (State {ns} {nx}) := {region if any(mask) else '∅'}"]
    else:
        out.append(state_def("g", raw["property"]["score"], True))
        bound = Fraction(raw["property"].get("score_bound", "1"))
        a = -bound if kind == "signed_endpoint" else Fraction(0)
        b = bound if kind == "signed_endpoint" else max(map(Fraction, raw["property"]["score"]))
    for alias, world, data in zip(aliases, worlds, evidence["points"]):
        K = induced_kernel(world)
        vals = tuple(Fraction(int(keep)) for keep in mask) if kind == "killed" else tuple(map(Fraction, raw["property"]["score"]))
        terms = []
        for k in range(N+1):
            v = f"v{alias}{k}"
            out.append(state_def(v, vals, kind != "killed"))
            if kind == "killed":
                body = "rw [survive]" if k == 0 else f"rw [survive]\n  simp_rw [values{alias}{k-1}]"
                previous = "" if k == 0 else f", v{alias}{k-1}"
                numeric = (f"norm_num [w{alias}, Q, {v}{previous}, FiniteWorldInput.inducedAtom, "
                           f"FiniteWorldInput.controlledAtom, {sums}]")
                out += [f"private theorem values{alias}{k} (y : State {ns} {nx}) : survive w{alias} Q {k} y = {v} y := by",
                        "  " + body, "  " + cases("y") + numeric]
            else:
                if k == 0:
                    # The two unapplied score functions have definitionally
                    # equal bodies. Check that equality when applying the identity.
                    body = "rw [pow_zero]; exact Matrix.one_mulVec g"
                else:
                    body = (f"rw [pow_succ' (typedMatrix w{alias}) {k-1}, ← Matrix.mulVec_mulVec, values{alias}{k-1}]\n"
                            f"  funext y\n  {cases('y')}norm_num [typedMatrix, w{alias}, {v}, v{alias}{k-1}, "
                            f"FiniteWorldInput.inducedAtom, FiniteWorldInput.controlledAtom, Matrix.mulVec, dotProduct, {sums}]")
                out += [f"private theorem values{alias}{k} : ((typedMatrix w{alias})^{k}).mulVec g = {v} := by", "  " + body]
                # simp normalizes the first power before some surrounding
                # rewrites; retain its literal matrix form as well.
                if k == 1:
                    out += [f"private theorem first{alias} : (typedMatrix w{alias}).mulVec g = {v} := by simpa using values{alias}{k}"]
                    terms.append(f"first{alias}")
            terms += [f"values{alias}{k}", v]
            vals = tuple(sum(p*v for p, v in zip(row, vals)) if kind != "killed" or mask[i] else Fraction(0)
                         for i, row in enumerate(K))
        lo = [point_data["evidence"]["interval"][0] for point_data in data["points"]]
        hi = [point_data["evidence"]["interval"][1] for point_data in data["points"]]
        out += [state_def(f"l{alias}", lo, True), state_def(f"u{alias}", hi, True)]
        actual = f"killedValue w{alias} r {_real(time)} Q" if kind == "killed" else f"endpointValue w{alias} r {_real(time)} g"
        out += [f"noncomputable def point{alias} : State {ns} {nx} → ℝ := {actual}"]
        numeric = (f"norm_num [r, l{alias}, u{alias}, expLower, expUpper, expPartial, expTail, "
                   f"{'survivalPartial' if kind == 'killed' else 'endpointPartial'}, coefficient, "
                   f"Finset.sum_range_succ, Nat.factorial_succ, {', '.join(terms)}"
                   f"{'' if kind == 'killed' else ', g'}]")
        out += [f"theorem point_bounds{alias} (y : State {ns} {nx}) : l{alias} y ≤ point{alias} y ∧ point{alias} y ≤ u{alias} y := by"]
        if kind == "killed":
            out += [f"  change l{alias} y ≤ {actual} y ∧ {actual} y ≤ u{alias} y",
                    f"  apply actual_killed_enclosure w{alias} Q y r (by norm_num) {N} (by norm_num [r])",
                    "  · " + cases("y").replace("\n", "\n  ") + numeric,
                    "  · " + cases("y").replace("\n", "\n  ") + numeric]
        else:
            out += [f"  change l{alias} y ≤ {actual} y ∧ {actual} y ≤ u{alias} y",
                    f"  apply actual_endpoint_enclosure (a := {_real(a)}) (b := {_real(b)}) w{alias} r (by norm_num) (by norm_num) (by norm_num) {N} (by norm_num [r]) g y",
                    "  · intro i\n    " + cases("i").replace("\n", "\n  ") + "norm_num [g]",
                    "  · intro i\n    " + cases("i").replace("\n", "\n  ") + "norm_num [g]",
                    "  · " + cases("y").replace("\n", "\n  ") + numeric,
                    "  · " + cases("y").replace("\n", "\n  ") + numeric]
    # The source constructs each requested initial-law mixture explicitly and
    # proves its value is the weighted combination used by the receiver.
    for index, (_, weights) in enumerate(initials):
        out += [state_def(f"initial{index}", weights),
                f"theorem initial{index}_nonneg : ∀ y : State {ns} {nx}, 0 ≤ initial{index} y := by decide +kernel",
                f"theorem initial{index}_sum : ∑ y, initial{index} y = 1 := by decide +kernel"]
        for alias in aliases:
            name = f"mix{alias}{index}"
            if kind == "killed":
                law = f"fun y : State {ns} {nx} => clockSkeletonLaw (model w{alias}) (Measure.dirac y)"
                out += [f"local instance clock_prob{alias}{index} (y : State {ns} {nx}) : IsProbabilityMeasure (clockSkeletonLaw (model w{alias}) (Measure.dirac y)) := by unfold clockSkeletonLaw; infer_instance"]
                event = f"{{p | ∀ s ∈ Icc 0 {_real(time)}, visibleAt r s p ∈ (↑Q : Set _)}}"
                value = f"({name}Law).real {event}"
                identity = f"mixture_event initial{index} initial{index}_nonneg ({law}) (measurable_through_time r (by norm_num) MeasurableSet.of_discrete)"
            else:
                law = f"fun y : State {ns} {nx} => endpointLaw w{alias} r {_real(time)} y"
                value = f"∫ z, g z ∂{name}Law"
                identity = f"mixture_integral initial{index} initial{index}_nonneg ({law}) g (fun _ => Integrable.of_finite)"
            out += [f"noncomputable def {name}Law := mixture initial{index} ({law})",
                    f"theorem {name}_probability : IsProbabilityMeasure {name}Law := mixture_probability initial{index} initial{index}_nonneg initial{index}_sum ({law})",
                    f"noncomputable def {name} : ℝ := {value}",
                    f"theorem {name}_identity : {name} = ∑ y, (initial{index} y : ℝ) * point{alias} y := by",
                    f"  exact {identity}"]
            row = evidence["domain"][len(starts)+index]["values"][ROLES[aliases.index(alias)]]
            out += [f"theorem {name}_bounds : {_real(Fraction(row[0]))} ≤ {name} ∧ {name} ≤ {_real(Fraction(row[1]))} := by",
                    f"  rw [{name}_identity]",
                    f"  have h := weighted_enclosure initial{index} initial{index}_nonneg point_bounds{alias}",
                    f"  norm_num [initial{index}, l{alias}, u{alias}, {sums}] at h ⊢ <;> exact h"]
    d = len(domain)
    for alias, role in zip(aliases, ROLES):
        entries = [f"point{alias} {point(y)}" for y in starts] + [f"mix{alias}{i}" for i in range(len(initials))]
        lower = [_real(Fraction(row["values"][role][0])) for row in evidence["domain"]]
        upper = [_real(Fraction(row["values"][role][1])) for row in evidence["domain"]]
        out += [f"noncomputable def value{alias} : Fin {d} → ℝ := {_vec(entries)}",
                f"noncomputable def lower{alias} : Fin {d} → ℝ := {_vec(lower)}",
                f"noncomputable def upper{alias} : Fin {d} → ℝ := {_vec(upper)}",
                f"theorem domain_bounds{alias} (i : Fin {d}) : lower{alias} i ≤ value{alias} i ∧ value{alias} i ≤ upper{alias} i := by",
                "  fin_cases i"]
        for y in starts:
            out += [f"  · simpa [lower{alias}, upper{alias}, value{alias}, l{alias}, u{alias}] using point_bounds{alias} {point(y)}"]
        for i in range(len(initials)):
            out += [f"  · simpa [lower{alias}, upper{alias}, value{alias}] using mix{alias}{i}_bounds"]
    ref_lo = Fraction(evidence["reference_margin_interval"][0])
    app_lo, app_hi = map(Fraction, evidence["approximate_margin_interval"])
    eB = Fraction(evidence["actual_observable_error_upper"]["baseline"])
    eJ = Fraction(evidence["actual_observable_error_upper"]["intervention"])
    out += [f"noncomputable def subject : FullDomainIntervalPortV2.Subject (Fin {d}) where",
            "  referenceBaseline := valueB", "  referenceIntervention := valueJ", "  approximateBaseline := valueC",
            "  approximateIntervention := valueD", f"  referenceMargin := {_real(ref_lo)}",
            f"  baselineError := {_real(eB)}", f"  interventionError := {_real(eJ)}",
            f"  lower := {_real(app_lo)}", f"  upper := {_real(app_hi)}",
            "theorem premises_checked : FullDomainIntervalPortV2.Premises subject := by",
            "  refine ⟨?_, ?_, ?_, ?_, ?_⟩"]
    simplify = "absLower, absUpper, " + ", ".join(f"{prefix}{alias}" for alias in aliases for prefix in ("lower", "upper"))
    for left, right, side in (("B", "J", 1), ("B", "C", 2), ("J", "D", 2), ("C", "D", 1)):
        out += ["  · intro i", f"    have h := (difference_enclosure (domain_bounds{left} i) (domain_bounds{right} i)).{side}",
                "    dsimp only [subject]", f"    fin_cases i <;> norm_num [{simplify}] at h ⊢ <;> linarith [h]"]
    witness = evidence["minimum_upper_witness"]
    out += [f"  · refine ⟨{witness}, ?_⟩", f"    have h := (difference_enclosure (domain_boundsC {witness}) (domain_boundsD {witness})).2",
            "    dsimp only [subject]", f"    norm_num [{simplify}] at h ⊢ <;> exact h",
            "theorem actual_complete_domain_margin : FullDomainIntervalPortV2.Guarantee subject := FullDomainIntervalPortV2.checked_port subject premises_checked",
            "theorem transport_lower_arithmetic : subject.referenceMargin-subject.baselineError-subject.interventionError = " +
            _real(Fraction(evidence["transport_lower"])) + " := by norm_num [subject]",
            "#print axioms actual_complete_domain_margin", "#print axioms transport_lower_arithmetic", f"end {MODULE}"]
    source = "\n".join(out) + "\n"
    if len(source.encode()) > 2 * 1024 * 1024:
        raise ValueError("full-domain clock receiving source exceeds its literal budget")
    return source, {"module": MODULE, "claim": "ACTUAL_COMPLETE_DOMAIN_ABSOLUTE_MARGIN_AND_TWO_LEG_TRANSPORT",
                    "quantity": kind, "comparison_count": d, "native_lean": "NOT_EXECUTED",
                    "initial_law_scope": evidence["initial_law_scope"], "source_bytes": len(source.encode())}
