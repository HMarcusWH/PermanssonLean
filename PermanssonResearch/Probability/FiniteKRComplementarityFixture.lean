import PermanssonResearch.Probability.FiniteKRComplementarity
import PermanssonResearch.Probability.FiniteTransportRegression

/-! Literal distance-three finite probability laws and two different feasible
couplings. All costs and marginal equalities refer to their actual measures. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace PermanssonResearch.Probability.FiniteKR.Fixture
open ActionTrace
set_option autoImplicit false

noncomputable def fixtureMetric : MetricSpace Bool := FiniteTransportRegression.scaledMetric
def fixtureMeasurable : MeasurableSpace Bool := ⊤
attribute [local instance] fixtureMetric fixtureMeasurable

-- The fixture uses the top measurable space, not the ambient Bool instance.
def fixtureDiscrete : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩
attribute [local instance] fixtureDiscrete

theorem metric_distance (i j : Bool) : dist i j = if i = j then 0 else 3 := by
  change dist (if i then (3 : ℝ) else 0) (if j then (3 : ℝ) else 0) = _
  cases i <;> cases j <;> norm_num [Real.dist_eq]

noncomputable def left : Row Bool where
  mass b := if b then 1/4 else 3/4
  nonneg b := by cases b <;> norm_num
  total := by norm_num [Fintype.sum_bool]

noncomputable def right : Row Bool where
  mass b := if b then 3/4 else 1/4
  nonneg b := by cases b <;> norm_num
  total := by norm_num [Fintype.sum_bool]

noncomputable def potential (b : Bool) : ℝ := if b then -3 else 0

noncomputable def excessive (b : Bool) : ℝ := if b then -4 else 0

theorem potential_normalized : potential false = 0 := by norm_num [potential]

theorem potential_admissible : IsKRTest potential := by
  apply FiniteTransport.finite_isKRTest
  apply LipschitzWith.of_dist_le_mul
  intro i j
  cases i <;> cases j <;> norm_num [potential, Real.dist_eq, metric_distance]

theorem excessive_not_admissible : ¬ IsKRTest excessive := by
  intro h
  have he := h.lipschitz.dist_le_mul false true
  norm_num [excessive, Real.dist_eq, metric_distance] at he

noncomputable def plan (bad : Bool) : Row (Bool × Bool) where
  mass z :=
    if z.1 then (if z.2 then (if bad then 0 else 1/4) else (if bad then 1/4 else 0))
    else (if z.2 then (if bad then 3/4 else 1/2) else (if bad then 0 else 1/4))
  nonneg z := by rcases z with ⟨i,j⟩; cases i <;> cases j <;> cases bad <;> norm_num
  total := by cases bad <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem real_mass {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (p : Row T) (x : T) : p.measure.real {x} = p.mass x := by
  classical
  rw [measureReal_def, Row.measure_singleton, ENNReal.toReal_ofReal (p.nonneg x)]

theorem plan_first (bad i : Bool) : (∑ j, (plan bad).mass (i,j)) = left.measure.real {i} := by
  rw [real_mass]
  cases i <;> cases bad <;> norm_num [plan, left, Fintype.sum_bool]

theorem plan_second (bad j : Bool) : (∑ i, (plan bad).mass (i,j)) = right.measure.real {j} := by
  rw [real_mass]
  cases j <;> cases bad <;> norm_num [plan, right, Fintype.sum_bool]

noncomputable def actualCoupling (bad : Bool) : IntegrableCoupling left.measure right.measure where
  law := (plan bad).measure
  isProbability := inferInstance
  first := FiniteTransport.first_marginal _ _ (plan_first bad)
  second := FiniteTransport.second_marginal _ _ (plan_second bad)
  cost_integrable := Integrable.of_finite

theorem actual_atom (bad i j : Bool) :
    (actualCoupling bad).law.real {(i,j)} = (plan bad).mass (i,j) :=
  real_mass (plan bad) (i,j)

theorem good_atom_false_true : (actualCoupling false).law.real {(false,true)} = 1/2 := by
  rw [actual_atom]
  norm_num [plan]

theorem bad_atom_true_false : (actualCoupling true).law.real {(true,false)} = 1/4 := by
  rw [actual_atom]
  norm_num [plan]

theorem actual_cost (bad : Bool) :
    (actualCoupling bad).cost = if bad then 3 else 3/2 := by
  change (∫ z, dist z.1 z.2 ∂(plan bad).measure) = _
  rw [← Row.expect_eq_integral]
  cases bad <;> norm_num [Row.expect, plan, metric_distance, Fintype.sum_prod_type,
    Fintype.sum_bool]

theorem literal_signed (f : Bool → ℝ) :
    signedDual left.measure right.measure f = (f false - f true)/2 := by
  unfold signedDual
  rw [← Row.expect_eq_integral, ← Row.expect_eq_integral]
  simp [Row.expect, left, right, Fintype.sum_bool]
  <;> ring

theorem signed_value : signedDual left.measure right.measure potential = 3/2 := by
  rw [literal_signed]
  norm_num [potential]

theorem reverse_value : signedDual left.measure right.measure (fun y => -potential y) = -(3/2) := by
  rw [signed_neg, signed_value]

theorem good_complementary :
    ∀ i j, 0 < (actualCoupling false).law.real {(i,j)} →
      potential i - potential j = dist i j := by
  intro i j h
  rw [actual_atom] at h
  cases i <;> cases j <;>
    norm_num [plan] at h <;> norm_num [potential, metric_distance]

theorem actual_optimal : (actualCoupling false).cost = couplingW1 left.measure right.measure :=
  (complementary_certifies _ _ _ _ potential_admissible good_complementary).1

theorem actual_dual_attains : signedDual left.measure right.measure potential =
    couplingW1 left.measure right.measure :=
  (complementary_certifies _ _ _ _ potential_admissible good_complementary).2

theorem actual_W1 : couplingW1 left.measure right.measure = 3/2 := by
  rw [← actual_dual_attains, signed_value]

theorem bad_not_optimal : (actualCoupling true).cost ≠ couplingW1 left.measure right.measure := by
  rw [actual_cost, actual_W1]
  norm_num

theorem bad_not_complementary :
    ¬ (∀ i j, 0 < (actualCoupling true).law.real {(i,j)} →
      potential i - potential j = dist i j) := by
  intro h
  have he := h true false (by rw [bad_atom_true_false]; norm_num)
  norm_num [potential, metric_distance] at he

theorem wrong_first_mass :
    (∑ j : Bool, (Row.pure (false,false)).mass (true,j)) ≠ left.measure.real {true} := by
  rw [real_mass]
  norm_num [Row.pure, left, Fintype.sum_bool]

theorem no_norm_one_attainment :
    ¬ ∃ f : Bool → ℝ, (∀ y, |f y| ≤ 1) ∧
        signedDual left.measure right.measure f = couplingW1 left.measure right.measure := by
  rintro ⟨f,hf,he⟩
  rw [literal_signed, actual_W1] at he
  have h1 := (abs_le.mp (hf false)).2
  have h2 := (abs_le.mp (hf true)).1
  linarith

theorem zero_transport : couplingW1 left.measure left.measure = 0 :=
  FiniteTransportRegression.equal_laws_zero _

theorem zero_tied_potentials :
    IsKRTest potential ∧ IsKRTest (fun y => -potential y) ∧
      potential false = 0 ∧ (fun y => -potential y) false = 0 ∧
      signedDual left.measure left.measure potential = couplingW1 left.measure left.measure ∧
      signedDual left.measure left.measure (fun y => -potential y) =
        couplingW1 left.measure left.measure ∧
      potential true ≠ (fun y => -potential y) true := by
  refine ⟨potential_admissible, potential_admissible.neg, potential_normalized,
    ?_, ?_, ?_, ?_⟩
  · norm_num [potential]
  · simp [signedDual, zero_transport]
  · simp [signedDual, zero_transport]
  · norm_num [potential]

end PermanssonResearch.Probability.FiniteKR.Fixture
