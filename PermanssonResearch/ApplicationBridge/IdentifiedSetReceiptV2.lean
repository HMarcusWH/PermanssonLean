import PermanssonResearch.ApplicationBridge.PrivateStageReceipt
import PermanssonResearch.Identification.FiniteCoverage

/-! Literal one-step hidden-model identification receipts.

Every model has an actual rational prior for every transported start, a full
action transition and an after-transition observation row. Complete literal
rows produce genuine probability rows. Finite table checks bind all accepted
models and every start to the signed and absolute bounds. Sampling coverage
still requires the actual count-law premise of `categorical_exclusion_le`.
No finite bank is asserted to contain the empirical data-generating model.
-/

namespace PermanssonResearch.ApplicationBridge.IdentifiedSetReceiptV2

open PermanssonResearch.ActionTrace
open PermanssonResearch.ApplicationBridge.PrivateStageReceipt
open scoped BigOperators ENNReal

set_option autoImplicit false

structure Model (ns na ny nc : ℕ) where
  prior : Fin ns → Fin ny → ℚ
  transition : Fin na → Fin ny → Fin ny → ℚ
  sensor : Fin na → Fin ny → Fin nc → ℚ
  reward : Fin ny → ℚ

variable {ns na ny nc nm nr : ℕ}

def Valid (m : Model ns na ny nc) : Prop :=
  (∀ s, (∀ y, 0 ≤ m.prior s y) ∧ ∑ y, m.prior s y = 1) ∧
  (∀ a z, (∀ y, 0 ≤ m.transition a z y) ∧ ∑ y, m.transition a z y = 1) ∧
  (∀ a y, (∀ c, 0 ≤ m.sensor a y c) ∧ ∑ c, m.sensor a y c = 1)

instance (m : Model ns na ny nc) : Decidable (Valid m) := by
  unfold Valid
  infer_instance

noncomputable def stateRow (m : Model ns na ny nc) (valid : Valid m)
    (s : Fin ns) (a : Fin na) : Row (Fin ny) :=
  (ratRow (m.prior s) (valid.1 s).1 (valid.1 s).2).bind
    (fun z => ratRow (m.transition a z) (valid.2.1 a z).1 (valid.2.1 a z).2)

noncomputable def observationRow (m : Model ns na ny nc) (valid : Valid m)
    (s : Fin ns) (a : Fin na) : Row (Fin nc) :=
  (stateRow m valid s a).bind
    (fun y => ratRow (m.sensor a y) (valid.2.2 a y).1 (valid.2.2 a y).2)

def observation (m : Model ns na ny nc) (s : Fin ns) (a : Fin na) (c : Fin nc) : ℚ :=
  ∑ y, (∑ z, m.prior s z * m.transition a z y) * m.sensor a y c

def value (m : Model ns na ny nc) (s : Fin ns) (a : Fin na) : ℚ :=
  ∑ y, (∑ z, m.prior s z * m.transition a z y) * m.reward y

def effect (m : Model ns na ny nc) (s : Fin ns) (baseline intervention : Fin na) : ℚ :=
  value m s intervention - value m s baseline

noncomputable def actualEffect (m : Model ns na ny nc) (valid : Valid m)
    (s : Fin ns) (baseline intervention : Fin na) : ℝ :=
  (stateRow m valid s intervention).expect (fun y => (m.reward y : ℝ)) -
  (stateRow m valid s baseline).expect (fun y => (m.reward y : ℝ))

theorem observation_actual (m : Model ns na ny nc) (valid : Valid m)
    (s : Fin ns) (a : Fin na) (c : Fin nc) :
    (observationRow m valid s a).mass c = (observation m s a c : ℝ) := by
  simp [observationRow, stateRow, observation, Row.bind, ratRow]

theorem effect_actual (m : Model ns na ny nc) (valid : Valid m)
    (s : Fin ns) (baseline intervention : Fin na) :
    actualEffect m valid s baseline intervention = (effect m s baseline intervention : ℝ) := by
  simp [actualEffect, stateRow, effect, value, Row.expect, Row.bind, ratRow]

def ExactCompatible (m : Model ns na ny nc) (starts : Fin nr → Fin ns)
    (actions : Fin nr → Fin na) (data : Fin nr → Fin nc → ℚ) : Prop :=
  ∀ r c, observation m (starts r) (actions r) c = data r c

def countMass (n k : ℕ) (p : ℚ) : ℚ :=
  n.choose k * p ^ k * (1 - p) ^ (n - k)

def CountCompatible (m : Model ns na ny nc) (starts : Fin nr → Fin ns)
    (actions : Fin nr → Fin na) (n : Fin nr → ℕ) (data : Fin nr → Fin nc → ℕ)
    (alpha : ℚ) : Prop :=
  ∀ r c, alpha < countMass (n r) (data r c) (observation m (starts r) (actions r) c) *
    (nr * nc * (n r + 1))

instance (m : Model ns na ny nc) (starts : Fin nr → Fin ns) (actions : Fin nr → Fin na)
    (data : Fin nr → Fin nc → ℚ) : Decidable (ExactCompatible m starts actions data) := by
  unfold ExactCompatible
  infer_instance

instance (m : Model ns na ny nc) (starts : Fin nr → Fin ns) (actions : Fin nr → Fin na)
    (n : Fin nr → ℕ) (data : Fin nr → Fin nc → ℕ) (alpha : ℚ) :
    Decidable (CountCompatible m starts actions n data alpha) := by
  unfold CountCompatible
  infer_instance

/-- All accepted models and every transported start are included. -/
def BoundsCheck (models : Fin nm → Model ns na ny nc) (accepted : Fin nm → Bool)
    (baseline intervention : Fin na) (lower upper gap : ℚ) : Prop :=
  ∀ m s, accepted m = true →
    lower ≤ effect (models m) s baseline intervention ∧
    effect (models m) s baseline intervention ≤ upper ∧
    gap ≤ |effect (models m) s baseline intervention|

instance (models : Fin nm → Model ns na ny nc) (accepted : Fin nm → Bool)
    (baseline intervention : Fin na) (lower upper gap : ℚ) :
    Decidable (BoundsCheck models accepted baseline intervention lower upper gap) := by
  unfold BoundsCheck
  infer_instance

theorem checked_actual_bounds (models : Fin nm → Model ns na ny nc)
    (valid : ∀ m, Valid (models m)) (accepted : Fin nm → Bool)
    (baseline intervention : Fin na) (lower upper gap : ℚ)
    (checked : BoundsCheck models accepted baseline intervention lower upper gap)
    (m : Fin nm) (s : Fin ns) (included : accepted m = true) :
    (lower : ℝ) ≤ actualEffect (models m) (valid m) s baseline intervention ∧
    actualEffect (models m) (valid m) s baseline intervention ≤ (upper : ℝ) ∧
    (gap : ℝ) ≤ |actualEffect (models m) (valid m) s baseline intervention| := by
  rw [effect_actual]
  exact_mod_cast checked m s included

/-- The literal rational rejection inequality is the very event bounded by
the finite count-law theorem. The actual count law remains a hypothesis;
neither an IID label nor a freeze timestamp can supply it. -/
theorem rational_count_exclusion_le {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] (μ : MeasureTheory.Measure Ω) (n : I → ℕ)
    (count : (i : I) → Ω → Fin (n i + 1)) (p : I → ℚ) (alpha : ℚ)
    (atomLaw : ∀ i (k : Fin (n i + 1)), μ {ω | count i ω = k} =
      ENNReal.ofReal ((countMass (n i) k (p i) : ℚ) : ℝ)) :
    μ {ω | ∃ i, countMass (n i) (count i ω) (p i) *
      (Fintype.card I * (n i + 1)) ≤ alpha} ≤ ENNReal.ofReal (alpha : ℝ) := by
  classical
  let threshold (i : I) : ℝ≥0∞ :=
    ENNReal.ofReal (alpha : ℝ) / Fintype.card I / ((n i + 1 : ℕ) : ℝ≥0∞)
  have cover : {ω | ∃ i, countMass (n i) (count i ω) (p i) *
      (Fintype.card I * (n i + 1)) ≤ alpha} ⊆
      {ω | ∃ i, ENNReal.ofReal ((countMass (n i) (count i ω) (p i) : ℚ) : ℝ) ≤ threshold i} := by
    rintro ω ⟨i, rejected⟩
    refine ⟨i, ?_⟩
    have hc : 0 < (Fintype.card I : ℚ) := by exact_mod_cast Fintype.card_pos
    have hn : 0 < ((n i + 1 : ℕ) : ℚ) := by positivity
    have hq : countMass (n i) (count i ω) (p i) ≤
        alpha / (Fintype.card I : ℚ) / ((n i + 1 : ℕ) : ℚ) := by
      rw [div_div]
      apply (le_div_iff₀ (mul_pos hc hn)).mpr
      simpa only [Nat.cast_add, Nat.cast_one] using rejected
    have hr : ((countMass (n i) (count i ω) (p i) : ℚ) : ℝ) ≤
        (alpha : ℝ) / (Fintype.card I : ℝ) / ((n i + 1 : ℕ) : ℝ) := by
      exact_mod_cast hq
    have h := ENNReal.ofReal_le_ofReal hr
    have hcr : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hnr : (0 : ℝ) < (n i + 1 : ℕ) := by positivity
    simpa only [threshold, ENNReal.ofReal_div_of_pos hnr,
      ENNReal.ofReal_div_of_pos hcr, ENNReal.ofReal_natCast] using h
  apply (MeasureTheory.measure_mono cover).trans
  apply (PermanssonResearch.Identification.count_exclusion_bound μ n count
    (fun i k => ENNReal.ofReal ((countMass (n i) k (p i) : ℚ) : ℝ)) atomLaw threshold).trans
  have hc : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have step (i : I) : ((n i + 1 : ℕ) : ℝ≥0∞) * threshold i =
      ENNReal.ofReal (alpha : ℝ) / Fintype.card I :=
    ENNReal.mul_div_cancel (by exact_mod_cast Nat.succ_ne_zero (n i)) (by simp)
  simp_rw [step]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (ENNReal.mul_div_cancel hc (by simp)).le

end PermanssonResearch.ApplicationBridge.IdentifiedSetReceiptV2
