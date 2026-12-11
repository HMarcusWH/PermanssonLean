import PermanssonResearch.ContinuousTime.KilledIntervalPort
import PermanssonResearch.Composition.SemanticCompatibility
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! Receiving actual same-clock endpoint or killed-path enclosures at every
finite comparison start. A rational initial law is an explicit finite mixture
of the actual point-started laws. Absolute effects and both role errors are
computed outward from these actual enclosures; a conditional TV expression is
not substituted for a checked comparison. -/
namespace PermanssonResearch.ContinuousTime.FullDomainIntervalPortV2
open MeasureTheory ProbabilityTheory PermanssonLean PermanssonResearch
open ApplicationBridge EquilibriumTransportReceipt _root_.PermanssonResearch.Composition
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {ns nx na : ℕ}

noncomputable def endpointLaw (w : FiniteWorldInput ns nx na) (r : PositiveRate) (t : ℝ)
    (y : State ns nx) : Measure (State ns nx) :=
  (clockSkeletonLaw (model w) (Measure.dirac y)).map (visibleAt r t)

instance endpointLaw_probability (w : FiniteWorldInput ns nx na) (r : PositiveRate) (t : ℝ)
    (y : State ns nx) : IsProbabilityMeasure (endpointLaw w r t y) := by
  let : IsProbabilityMeasure (clockSkeletonLaw (model w) (Measure.dirac y)) := by
    unfold clockSkeletonLaw; infer_instance
  unfold endpointLaw
  infer_instance

noncomputable def endpointValue (w : FiniteWorldInput ns nx na) (r : PositiveRate) (t : ℝ)
    (g : State ns nx → ℝ) (y : State ns nx) : ℝ := ∫ z, g z ∂endpointLaw w r t y

theorem endpointValue_eq (w : FiniteWorldInput ns nx na) (r : PositiveRate) {t : ℝ}
    (ht : 0 ≤ t) (g : State ns nx → ℝ) (y : State ns nx) :
    endpointValue w r t g y = (transition (typedMatrix w) (r.val*t)).mulVec g y := by
  rw [endpointValue, integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro z _
  rw [Measure.real, endpointLaw, actual_typed_endpoint w r ht y z]
  simp [ENNReal.toReal_ofReal ((poissonized_stochastic (typed_stochastic w)
    (mul_nonneg r.pos.le ht)).nonneg y z)]

noncomputable def endpointPartial (w : FiniteWorldInput ns nx na) (g : State ns nx → ℝ)
    (y : State ns nx) (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), coefficient x k * ((typedMatrix w)^k).mulVec g y

theorem actual_endpoint_enclosure (w : FiniteWorldInput ns nx na) (r : PositiveRate)
    {t a b lo hi : ℝ} (ht : 0 ≤ t) (ha : a ≤ 0) (hb : 0 ≤ b) (N : ℕ)
    (h : r.val*t < N+2) (g : State ns nx → ℝ) (y : State ns nx)
    (hga : ∀ i, a ≤ g i) (hgb : ∀ i, g i ≤ b)
    (hlo : lo ≤ max a (min (expLower (r.val*t) N * endpointPartial w g y (r.val*t) N)
      (expUpper (r.val*t) N * endpointPartial w g y (r.val*t) N) +
      a * min 1 (expUpper (r.val*t) N * expTail (r.val*t) N)))
    (hhi : min b (max (expLower (r.val*t) N * endpointPartial w g y (r.val*t) N)
      (expUpper (r.val*t) N * endpointPartial w g y (r.val*t) N) +
      b * min 1 (expUpper (r.val*t) N * expTail (r.val*t) N)) ≤ hi) :
    lo ≤ endpointValue w r t g y ∧ endpointValue w r t g y ≤ hi := by
  classical
  have h_point_expectation (K : Matrix (State ns nx) (State ns nx) ℝ) :
      expectation (fun i => if i = y then 1 else 0) K g = K.mulVec g y := by
    simp [expectation, Matrix.mulVec, dotProduct]
  have hpartial : scorePartial (r.val*t) N (fun i => if i = y then 1 else 0)
      (typedMatrix w) g = endpointPartial w g y (r.val*t) N := by
    simp [scorePartial, endpointPartial, h_point_expectation]
  rw [endpointValue_eq w r ht g y]
  have bounds := finite_score_enclosure (mul_nonneg r.pos.le ht) ha hb N h
    (fun i => if i = y then 1 else 0) (typedMatrix w) g (typed_stochastic w)
    (by intro i; split <;> norm_num) (by simp) hga hgb
    (by simpa only [hpartial] using hlo) (by simpa only [hpartial] using hhi)
  simpa only [h_point_expectation] using bounds

noncomputable def killedValue (w : FiniteWorldInput ns nx na) (r : PositiveRate) (t : ℝ)
    (Q : Finset (State ns nx)) (y : State ns nx) : ℝ :=
  (clockSkeletonLaw (model w) (Measure.dirac y)).real
    {p | ∀ s ∈ Set.Icc 0 t, visibleAt r s p ∈ (↑Q : Set _)}

/-- Explicit finite mixing, rather than a claim about a different unbound initial law. -/
noncomputable def mixture {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (p : ι → ℚ) (law : ι → Measure Ω) : Measure Ω :=
  ∑ i, ENNReal.ofReal (p i : ℝ) • law i

theorem mixture_probability {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (p : ι → ℚ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (law : ι → Measure Ω) [∀ i, IsProbabilityMeasure (law i)] :
    IsProbabilityMeasure (mixture p law) := by
  classical
  constructor
  simp only [mixture, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by exact_mod_cast hp i)]
  have hsum : (∑ i, (p i : ℝ)) = 1 := by exact_mod_cast hp1
  rw [hsum]
  norm_num

theorem mixture_integral {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (p : ι → ℚ) (hp : ∀ i, 0 ≤ p i) (law : ι → Measure Ω)
    (f : Ω → ℝ) (hf : ∀ i, Integrable f (law i)) :
    (∫ z, f z ∂mixture p law) = ∑ i, (p i : ℝ) * ∫ z, f z ∂law i := by
  classical
  rw [mixture, integral_finsetSum_measure (fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by exact_mod_cast hp i), smul_eq_mul]

theorem mixture_event {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (p : ι → ℚ) (hp : ∀ i, 0 ≤ p i) (law : ι → Measure Ω)
    [∀ i, IsFiniteMeasure (law i)] {E : Set Ω} (hE : MeasurableSet E) :
    (mixture p law).real E = ∑ i, (p i : ℝ) * (law i).real E := by
  classical
  simp only [Measure.real, mixture, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by exact_mod_cast hp i)]

theorem weighted_enclosure {ι : Type*} [Fintype ι] (p : ι → ℚ) (hp : ∀ i, 0 ≤ p i)
    {f l u : ι → ℝ} (h : ∀ i, l i ≤ f i ∧ f i ≤ u i) :
    (∑ i, (p i : ℝ)*l i) ≤ (∑ i, (p i : ℝ)*f i) ∧
    (∑ i, (p i : ℝ)*f i) ≤ (∑ i, (p i : ℝ)*u i) := by
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (by exact_mod_cast hp i)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (by exact_mod_cast hp i)

noncomputable def absLower (l u : ℝ) : ℝ := if u < 0 then -u else if 0 < l then l else 0
noncomputable def absUpper (l u : ℝ) : ℝ := max |l| |u|

theorem absolute_enclosure {v l u : ℝ} (hl : l ≤ v) (hu : v ≤ u) :
    absLower l u ≤ |v| ∧ |v| ≤ absUpper l u := by
  constructor
  · unfold absLower
    split
    · exact (neg_le_neg hu).trans (neg_le_abs v)
    · split
      · exact hl.trans (le_abs_self v)
      · exact abs_nonneg v
  · apply abs_le.mpr
    constructor
    · have h := (le_max_left |l| |u|)
      have hn := neg_abs_le l
      unfold absUpper
      linarith
    · exact hu.trans ((le_abs_self u).trans (le_max_right _ _))

theorem difference_enclosure {a b la ua lb ub : ℝ}
    (ha : la ≤ a ∧ a ≤ ua) (hb : lb ≤ b ∧ b ≤ ub) :
    absLower (la-ub) (ua-lb) ≤ |a-b| ∧ |a-b| ≤ absUpper (la-ub) (ua-lb) :=
  absolute_enclosure (by linarith [ha.1, hb.2]) (by linarith [ha.2, hb.1])

noncomputable def minimum {ι : Type*} (f : ι → ℝ) : ℝ := sInf (Set.range f)

theorem minimum_bounds {ι : Type*} [Nonempty ι] {f : ι → ℝ} {lo hi : ℝ}
    (lower : ∀ i, lo ≤ f i) (witness : ∃ i, f i ≤ hi) : lo ≤ minimum f ∧ minimum f ≤ hi := by
  have hn : (Set.range f).Nonempty := Set.range_nonempty f
  have hb : BddBelow (Set.range f) := ⟨lo, by rintro x ⟨i, rfl⟩; exact lower i⟩
  refine ⟨le_csInf hn (by rintro x ⟨i, rfl⟩; exact lower i), ?_⟩
  obtain ⟨i, hi⟩ := witness
  exact (csInf_le hb (Set.mem_range_self i)).trans hi

theorem two_actual_legs {b j b' j' eB eJ m : ℝ}
    (ref : m ≤ |b-j|) (base : |b-b'| ≤ eB) (treated : |j-j'| ≤ eJ) :
    m-eB-eJ ≤ |b'-j'| := by
  have triangle : |b-j| ≤ |b-b'| + |b'-j'| + |j'-j| := by
    calc
      |b-j| = |(b-b') + (b'-j') + (j'-j)| := by congr 1; ring
      _ ≤ |(b-b') + (b'-j')| + |j'-j| := abs_add_le _ _
      _ ≤ |b-b'| + |b'-j'| + |j'-j| := by linarith [abs_add_le (b-b') (b'-j')]
  rw [abs_sub_comm j' j] at triangle
  linarith

structure Subject (ι : Type*) where
  referenceBaseline : ι → ℝ
  referenceIntervention : ι → ℝ
  approximateBaseline : ι → ℝ
  approximateIntervention : ι → ℝ
  referenceMargin : ℝ
  baselineError : ℝ
  interventionError : ℝ
  lower : ℝ
  upper : ℝ

def Premises {ι : Type*} (s : Subject ι) : Prop :=
  (∀ i, s.referenceMargin ≤ |s.referenceBaseline i-s.referenceIntervention i|) ∧
  (∀ i, |s.referenceBaseline i-s.approximateBaseline i| ≤ s.baselineError) ∧
  (∀ i, |s.referenceIntervention i-s.approximateIntervention i| ≤ s.interventionError) ∧
  (∀ i, s.lower ≤ |s.approximateBaseline i-s.approximateIntervention i|) ∧
  (∃ i, |s.approximateBaseline i-s.approximateIntervention i| ≤ s.upper)

def Guarantee {ι : Type*} (s : Subject ι) : Prop :=
  s.lower ≤ minimum (fun i => |s.approximateBaseline i-s.approximateIntervention i|) ∧
  minimum (fun i => |s.approximateBaseline i-s.approximateIntervention i|) ≤ s.upper ∧
  s.referenceMargin-s.baselineError-s.interventionError ≤
    minimum (fun i => |s.approximateBaseline i-s.approximateIntervention i|)

theorem r7Edge {ι : Type*} [Nonempty ι] (s : Subject ι) :
    ExactLink (⟨s, Premises⟩ : Judgement _) ⟨s, Guarantee⟩ where
  sameSubject := rfl
  entails d h := by
    have bound := minimum_bounds h.2.2.2.1 h.2.2.2.2
    refine ⟨bound.1, bound.2, ?_⟩
    exact le_csInf (Set.range_nonempty _) (by
      rintro x ⟨i, rfl⟩
      exact two_actual_legs (h.1 i) (h.2.1 i) (h.2.2.1 i))

theorem checked_port {ι : Type*} [Nonempty ι] (s : Subject ι) (h : Premises s) : Guarantee s :=
  (exactLink_transport (r7Edge s)).implication h

end PermanssonResearch.ContinuousTime.FullDomainIntervalPortV2
