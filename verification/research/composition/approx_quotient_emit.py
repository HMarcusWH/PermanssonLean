"""Literal fixed-profile R4c source candidate.

The existing generic 1..2-coordinate source emitter is not widened.
The independently verified R4c receipt is reflected into the named static
2x3 fine / 1x3 coarse neutral model. Every typed primitive, all eight
induced matrices, full geometry, role defects, projected rows, tables,
and finite minima are checked in Lean. No arbitrary Lean input is accepted.
"""
from hashlib import sha256
from permansson_app.identity import canonical_bytes, rational_text
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import rational_expr
from permansson_app.proof.control_emit import _fin_case, _nat_case, _finset
from .contracts import require
from .finite_subject import bounded_provider_json
from .quotient_contracts import QuotientWorkBudget
from .approx_quotient_contracts import parse_request, parent_records, MAX_RECEIPT
from .approx_quotient_verifier import verify_approximate_quotient

MODULE = "PermanssonResearch.Composition.ReifiedApproximateQuotient"
NAMES = ("literal_fine_feasibility", "literal_coarse_feasibility",
         "literal_primitives", "literal_matrices", "literal_geometry",
         "literal_role_defects", "literal_prefix_tables", "literal_effects",
         "literal_margin_budgets", "literal_composition",
         "literal_coarse_original", "literal_coarse_approximate",
         "literal_actual_original_margin", "literal_actual_approximate_margin")
FIELDS = ("K0", "K1", "A0", "A1")
TABLE_FIELDS = ("originalBase", "originalTreated", "approximateBase", "approximateTreated")
DEFECT_FIELDS = ("defect0", "defectJ", "defectA0", "defectAJ")
FINE = ("fine0", "fine1", "fineA0", "fineA1")
COARSE = ("coarseK0", "coarseK1", "coarseKA0", "coarseKA1")
ROLES = ("k0", "k1", "a0", "a1")
MAX_SOURCE_BYTES = 1024 * 1024

def emit_approximate_quotient_source(raw, wire):
    checked = verify_approximate_quotient(raw, wire, QuotientWorkBudget())
    obj, upraw, c = parse_request(raw)
    got = bounded_provider_json(wire, MAX_RECEIPT)
    q = c.quotient
    s = q.upstream
    dims = lambda model: (len(model.strategic), len(model.world), len(model.actions))
    require(all(dims(s.model(r)) == (2,3,2) and dims(c.model(r)) == (1,3,2)
                for r in ROLES) and s.horizon == 2 and s.target == "alpha",
            "fixed R4c replay scope: 2x3 fine, 1x3 coarse, 2 actions, horizon 2, alpha")
    rat = lambda v: rational_expr(exact_result(v))
    def nest(values, dimensions, variables):
        if not dimensions:
            return rat(values)
        return _fin_case(variables[0], [nest(x, dimensions[1:], variables[1:]) for x in values], dimensions[0])
    def conjunction(name, clauses, *, split=False):
        require(bool(clauses), "empty generated declaration")
        # Avoid synthesizing one Decidable instance for the large primitive
        # conjunction. Its statement is unchanged; every leaf is kernel checked.
        proof = (["  refine ⟨" + ", ".join(["?_"] * len(clauses)) + "⟩",
                  "  all_goals decide +kernel"] if split else ["  decide +kernel"])
        return ["theorem " + name + " :", "  " + " ∧\n  ".join(clauses) + " := by",
                *proof, ""]
    lines = ["import PermanssonResearch.Composition.ApproxCompositionFixtures", "",
             "namespace " + MODULE,
             "open PermanssonResearch.Composition",
             "open PermanssonResearch.Composition.ApproxCompositionFixture",
             "open PermanssonResearch.ApplicationBridge",
             "open PermanssonResearch.ApplicationBridge.ControlTableReceipt",
             "open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt",
             "open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt",
             "open PermanssonResearch.ReverseSolver",
             "set_option autoImplicit false", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 0", ""]
    clauses = []
    for label, names, size, models in (("fine", FINE, 2, tuple(s.model(r) for r in ROLES)),
                                       ("coarse", COARSE, 1, tuple(c.model(r) for r in ROLES))):
        for model, name in zip(models, names):
            S, X, A = model.strategic, model.world, model.actions
            require(all(model.feasible[u,x] == A for u in S for x in X),
                    "fixed profile requires complete feasible support")
            vals = lambda seq: [rational_text(v) for v in seq]
            alpha = [[vals(model.alpha[u,x]) for x in X] for u in S]
            world = [[[vals(model.P[u,x,a]) for a in A] for x in X] for u in S]
            update = [[[[vals(model.U[u,x,a,xp]) for xp in X] for a in A] for x in X] for u in S]
            clauses += [
                f"(∀ (s : Fin {size}) (x : Fin 3) (a : Fin 2), {name}.alpha s x a = " +
                nest(alpha,(size,3,2),("s","x","a")) + ")",
                f"(∀ (s : Fin {size}) (x : Fin 3) (a : Fin 2) (xp : Fin 3), {name}.world s x a xp = " +
                nest(world,(size,3,2,3),("s","x","a","xp")) + ")",
                f"(∀ (s : Fin {size}) (x : Fin 3) (a : Fin 2) (xp : Fin 3) (sp : Fin {size}), {name}.update s x a xp sp = " +
                nest(update,(size,3,2,3,size),("s","x","a","xp","sp")) + ")"]
        lines += [f"theorem literal_{label}_feasibility (s : Fin {size}) (x : Fin 3) (a : Fin 2) :",
                  "  " + " ∧ ".join(f"{n}.feasible s x a" for n in names) + " := by",
                  "  exact ⟨trivial,trivial,trivial,trivial⟩", ""]
    lines += conjunction("literal_primitives", clauses, split=True)
    parents = parent_records(got["upstream_receipt"])
    nodes = got["nodes"][:4]
    clauses = []
    for role, field, f, g, node in zip(ROLES,FIELDS,FINE,COARSE,nodes):
        K = parents[role]["provider_receipt"]["kernel"]
        C = node["coarse_provider_receipt"]["kernel"]
        for n, owner, model, rows in ((6,"approxPayload.receipt",f,K),(3,"approxGeometry",g,C)):
            expr = nest(rows,(n,n),("i","j"))
            clauses += [f"(∀ (i j : Fin {n}), {owner}.{field}.entry i j = {expr})",
                        f"(∀ (i j : Fin {n}), (inducedMatrix {model}).entry i j = {expr})"]
    lines += conjunction("literal_matrices", clauses)
    geo = got["geometry"]
    indices = lambda seq: [s.states.index(y) for y in seq]
    maps = obj["quotient"]
    sm = [maps["strategic_states"].index(maps["strategic_map"][y]) for y in s.models[0].strategic]
    xm = [maps["world_states"].index(maps["world_map"][y]) for y in s.models[0].world]
    clauses = [
        "approxSubject.region = " + _finset(indices(s.region),6),
        "approxSubject.basin = " + _finset(indices(s.basin),6),
        "approxSubject.comparison = " + _finset(indices(s.comparison),6),
        "approxSubject.propertySet = " + _finset(indices(s.property_set),6),
        "approxSubject.horizon = " + str(s.horizon),
        "approxSubject.target = .alpha",
        "approxSubject.eta = " + rat(rational_text(s.eta)),
        "approxSubject.firstStart = " + str(indices(s.comparison)[0]),
        "approxSubject.secondStart = " + str(indices(s.comparison)[1]),
        "approxGeometry.region = " + _finset(geo["region_image"],3),
        "approxGeometry.basin = " + _finset(geo["basin_image"],3),
        "approxGeometry.comparison = " + _finset(geo["comparison_image"],3),
        "approxGeometry.propertySet = " + _finset(geo["property_image"],3),
        "approxCoarseInputs.firstStart = " + str(q.comparison_image[0]),
        "approxCoarseInputs.secondStart = " + str(q.comparison_image[1]),
        "(∀ y : Fin 2, approxGeometry.strategicMap y = " + _fin_case("y",list(map(str,sm)),2) + ")",
        "(∀ y : Fin 3, approxGeometry.worldMap y = " + _fin_case("y",list(map(str,xm)),3) + ")",
        "(∀ y : Fin 6, approxGeometry.projection y = " + _fin_case("y",list(map(str,q.projection)),6) + ")"]
    lines += conjunction("literal_geometry", clauses)
    clauses = []
    for field, df, node in zip(FIELDS,DEFECT_FIELDS,nodes):
        prop = node["property"]
        K, C = f"approxPayload.receipt.{field}", f"approxGeometry.{field}"
        clauses += [
            f"approxData.{df} = " + rat(prop["defect"]),
            f"(∀ (i : Fin 6) (j : Fin 3), fiberMass {K} approxGeometry.projection i j = " +
            nest(prop["projected_rows"],(6,3),("i","j")) + ")",
            f"(∀ i : Fin 6, projectedRowTV {K} {C} approxGeometry.projection i = " +
            nest(prop["row_tv"],(6,),("i",)) + ")",
            f"(∀ t : Fin 3, env approxData.{df} t.val = " +
            _nat_case("t.val",[rat(v) for v in prop["envelope"]],"(0 : ℚ)") + ")"]
    lines += conjunction("literal_role_defects", clauses)
    clauses = []
    for field, tf, node in zip(FIELDS,TABLE_FIELDS,nodes):
        for scope, selected in (("property","propertySet"),("region","region")):
            for n, which, matrix, domain in ((6,"fine",f"approxPayload.receipt.{field}",f"approxSubject.{selected}"),
                                             (3,"coarse",f"approxGeometry.{field}",f"approxGeometry.{selected}")):
                values = node[scope][which+"_table"]
                expr = _nat_case("t.val",[nest(row,(n,),("y",)) for row in values],"(0 : ℚ)")
                clauses.append(f"(∀ (t : Fin 3) (y : Fin {n}), survival {matrix} {domain} t.val y = {expr})")
            errors = node[scope]["errors"]
            expr = _nat_case("t.val",[nest(row,(6,),("y",)) for row in errors],"(0 : ℚ)")
            clauses.append(f"(∀ (t : Fin 3) (y : Fin 6), |survival approxPayload.receipt.{field} approxSubject.{selected} t.val y - survival approxGeometry.{field} approxGeometry.{selected} t.val (approxGeometry.projection y)| = {expr})")
    lines += conjunction("literal_prefix_tables", clauses)
    result = got["nodes"][4]["result"]
    clauses = []
    for name, a, b in (("original","K0","K1"),("approximate","A0","A1")):
        v = result[name]
        for idx, val in zip(indices(s.comparison),v["fine_effects"]):
            clauses.append(f"finiteEffect approxPayload.receipt.{a} approxPayload.receipt.{b} approxSubject.propertySet approxSubject.horizon {idx} = " + rat(val))
        for idx, val in zip(q.comparison_image,v["coarse_effects"]):
            clauses.append(f"finiteEffect approxGeometry.{a} approxGeometry.{b} approxGeometry.propertySet approxSubject.horizon {idx} = " + rat(val))
    lines += conjunction("literal_effects",clauses)
    t = "approxSubject.horizon"
    e = lambda df: f"env approxData.{df} {t}"
    prior0, priorJ = f"env approxPayload.receipt.delta0 {t}", f"env approxPayload.receipt.deltaJ {t}"
    tr = parents["transport"]["provider_receipt"]
    clauses = [
        "approxPayload.receipt.delta0 = " + rat(tr["delta_baseline"]),
        "approxPayload.receipt.deltaJ = " + rat(tr["delta_intervention"]),
        "approxSubject.kappa = " + rat(result["original"]["fine_margin"]),
        "approxGeometry.originalMargin = " + rat(result["original"]["fine_margin"]),
        "approxGeometry.approximateMargin = " + rat(result["approximate"]["fine_margin"]),
        "approxData.coarseOriginalMargin = " + rat(result["original"]["coarse_margin"]),
        "approxData.coarseApproximateMargin = " + rat(result["approximate"]["coarse_margin"]),
        f"{e('defect0')} + {e('defectJ')} = " + rat(result["original"]["quotient_budget"]),
        f"{e('defectA0')} + {e('defectAJ')} = " + rat(result["approximate"]["quotient_budget"]),
        f"max 0 (approxGeometry.originalMargin - {e('defect0')} - {e('defectJ')}) = " + rat(result["original"]["coarse_lower_bound"]),
        f"max 0 (approxGeometry.approximateMargin - {e('defectA0')} - {e('defectAJ')}) = " + rat(result["approximate"]["coarse_lower_bound"]),
        f"approxSubject.kappa - {prior0} - {priorJ} = " + rat(result["inherited_fine_approximate_lower_bound"]),
        f"max 0 (approxSubject.kappa - {prior0} - {priorJ} - {e('defectA0')} - {e('defectAJ')}) = " + rat(result["coarse_approximate_inherited_lower_bound"]),
        f"min 1 ({e('defect0')} + {prior0} + {e('defectA0')}) = " + rat(result["cross_role_budgets"]["baseline"]["coarse"]),
        f"min 1 ({e('defectJ')} + {priorJ} + {e('defectAJ')}) = " + rat(result["cross_role_budgets"]["intervention"]["coarse"])]
    lines += conjunction("literal_margin_budgets",clauses)
    lines += [
        "theorem literal_composition : ComposedApproxQuotientGuarantee approxPayload approxFineTables approxData approxCoarseInputs :=",
        "  approx_composed","",
        "theorem literal_coarse_original : RealizedPairCQ1 (inducedMatrix coarseK0) (inducedMatrix coarseK1)",
        "    approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet",
        "    approxSubject.horizon 0 approxData.coarseOriginalMargin :=",
        "  coarse_original_certificate","",
        "theorem literal_coarse_approximate : RealizedPairCQ1 (inducedMatrix coarseKA0) (inducedMatrix coarseKA1)",
        "    approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet",
        "    approxSubject.horizon 0 approxData.coarseApproximateMargin :=",
        "  coarse_approximate_certificate","",
        "theorem literal_actual_original_margin : RealizedPairMarginBudget (inducedMatrix fine0) (inducedMatrix fine1)",
        "    (inducedMatrix coarseK0) (inducedMatrix coarseK1)",
        "    approxSubject.region approxSubject.basin approxSubject.comparison approxSubject.propertySet",
        "    approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet",
        "    approxSubject.horizon approxGeometry.originalMargin approxData.coarseOriginalMargin",
        "    (env approxData.defect0 approxSubject.horizon + env approxData.defectJ approxSubject.horizon) :=",
        "  actual_original_margin_correspondence","",
        "theorem literal_actual_approximate_margin : RealizedPairMarginBudget (inducedMatrix fineA0) (inducedMatrix fineA1)",
        "    (inducedMatrix coarseKA0) (inducedMatrix coarseKA1)",
        "    approxSubject.region approxSubject.basin approxSubject.comparison approxSubject.propertySet",
        "    approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet",
        "    approxSubject.horizon approxGeometry.approximateMargin approxData.coarseApproximateMargin",
        "    (env approxData.defectA0 approxSubject.horizon + env approxData.defectAJ approxSubject.horizon) :=",
        "  actual_approximate_margin_correspondence","",
        "end " + MODULE,""]
    names = [MODULE + "." + n for n in NAMES]
    for name in names:
        lines += ["#check @" + name,"#print axioms " + name]
    lines.append("")
    source = "\n".join(lines)
    data = source.encode("utf-8")
    require(len(data) <= MAX_SOURCE_BYTES,"R4c generated source byte limit")
    return source, {"format":"Permansson.Research.ApproximateQuotientLeanSourceCandidate.v1",
        "request_bytes_sha256":sha256(raw).hexdigest(),
        "receipt_bytes_sha256":sha256(wire).hexdigest(),
        "checked_receipt_sha256":checked["receipt_sha256"],
        "upstream_request_bytes_sha256":sha256(upraw).hexdigest(),
        "source_sha256":sha256(data).hexdigest(),
        "theorem_qualified_names":names,"scope":"FIXED_NEUTRAL_2x3_TO_1x3_FOUR_ROLE_SOURCE",
        "lean_status":"NOT_EXECUTED","origin_authenticated":False,
        "independent_acceptance":False,"empirical_identification":"NOT_IDENTIFIED"}
