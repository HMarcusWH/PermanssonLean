import PermanssonResearch.Nontriviality.ForwardRichness
import PermanssonLean.Regime.ExitTime
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Richness of an actual point-started pathwise limit and the frozen
nondegeneracy predicate. The realized limit can be random. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace PermanssonResearch.Nontriviality

open PermanssonLean PermanssonLean.RegimeSpecification

variable {S X A H : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace H]

theorem descriptorLaw_dirac_zero (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (y : JointState S X) :
    descriptorLaw M spec (diracProba y) 0 = diracProba (spec.descriptor y) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun w : ℕ → JointState S X => spec.descriptor (w 0))
    (M.pathLaw (Measure.dirac y)) = Measure.dirac (spec.descriptor y)
  rw [← Function.comp_def (f := spec.descriptor) (g := fun w : ℕ → JointState S X => w 0),
    ← Measure.map_map spec.descriptor_measurable (measurable_pi_apply 0),
    StrategicWorldModel.pathLaw_eval_zero, Measure.map_dirac' spec.descriptor_measurable]

/-- A positive common lower mass on two positively separated descriptor sets. -/
def PersistentDescriptorRichness [PseudoMetricSpace H] (ν : ProbabilityMeasure H)
    (c d : Set H) (gap : ℝ) (mass : ℝ≥0∞) : Prop :=
  MeasurableSet c ∧ MeasurableSet d ∧ 0 < gap ∧ 0 < mass ∧
  (∀ a ∈ c, ∀ b ∈ d, gap ≤ dist a b) ∧ mass ≤ ν.toMeasure c ∧ mass ≤ ν.toMeasure d

theorem persistent_not_dirac [PseudoMetricSpace H] {ν : ProbabilityMeasure H}
    {c d : Set H} {gap mass} (h : PersistentDescriptorRichness ν c d gap mass)
    (a : H) : ν ≠ diracProba a := by
  rintro rfl
  obtain ⟨hc, hd, hg, hk, hsep, hleft, hright⟩ := h
  have mem_of_pos (e : Set H) (he : MeasurableSet e) (hpos : mass ≤ Measure.dirac a e) :
      a ∈ e := by
    by_contra hn
    have hz : Measure.dirac a e = 0 := by simp [Measure.dirac_apply' _ he, hn]
    exact (not_lt_of_ge (hpos.trans_eq hz)) hk
  have bad := hsep a (mem_of_pos c hc hleft) a (mem_of_pos d hd hright)
  simpa using (lt_of_lt_of_le hg bad)

theorem persistent_mass_feasible [PseudoMetricSpace H] {ν : ProbabilityMeasure H}
    {c d : Set H} {gap mass} (h : PersistentDescriptorRichness ν c d gap mass) :
    mass + mass ≤ 1 := by
  obtain ⟨_, hd, hg, _, hsep, hc, hd'⟩ := h
  have hdis : Disjoint c d := Set.disjoint_left.mpr fun x hx hy => by
    have := lt_of_lt_of_le hg (hsep x hx x hy)
    simp at this
  calc
    mass + mass ≤ ν.toMeasure c + ν.toMeasure d := add_le_add hc hd'
    _ = ν.toMeasure (c ∪ d) := (measure_union hdis hd).symm
    _ ≤ 1 := prob_le_one

variable [PseudoMetricSpace H] [BorelSpace H] [MeasurableSingletonClass H]
    [T2Space (ProbabilityMeasure H)]

/-- Genuine a.s. weak convergence at a basin Dirac start with pathwise rich
limits forces two distinct descriptor laws at finite times (possibly zero). -/
theorem persistent_nondegenerate (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (y : JointState S X) (hy : y ∈ spec.basin)
    (limit : (ℕ → JointState S X) → ProbabilityMeasure H) {c d : Set H} {gap mass}
    (hlim : ∀ᵐ w ∂M.pathLaw (Measure.dirac y),
      Tendsto (fun n : ℕ => empiricalOccupation spec w (n+1) (Nat.succ_pos n))
        atTop (𝓝 (limit w)))
    (hrich : ∀ᵐ w ∂M.pathLaw (Measure.dirac y),
      PersistentDescriptorRichness (limit w) c d gap mass) : IsDescriptorNondegenerate M spec := by
  classical
  by_contra hnone
  have all_laws (t : ℕ) : descriptorLaw M spec (diracProba y) t =
      diracProba (spec.descriptor y) := by
    rw [← descriptorLaw_dirac_zero M spec y]
    by_contra hne
    exact hnone ⟨y,hy,t,y,hy,0,hne⟩
  have coord (t : ℕ) : ∀ᵐ w ∂M.pathLaw (Measure.dirac y),
      spec.descriptor (w t) = spec.descriptor y := by
    apply ae_of_ae_map (μ := M.pathLaw (Measure.dirac y)) (p := fun a => a = spec.descriptor y)
      (measurable_descriptorAt spec t).aemeasurable
    change ∀ᵐ a ∂(descriptorLaw M spec (diracProba y) t).toMeasure, a = spec.descriptor y
    rw [all_laws]
    change ∀ᵐ a ∂Measure.dirac (spec.descriptor y), a = spec.descriptor y
    simp
  have hfalse : ∀ᵐ _w ∂M.pathLaw (Measure.dirac y), False := by
    filter_upwards [ae_all_iff.mpr coord, hlim, hrich] with w hw hc hr
    have hemp (n : ℕ) : empiricalOccupation spec w (n+1) (Nat.succ_pos n) =
        diracProba (spec.descriptor y) := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (fun i : Fin (n+1) => spec.descriptor (w i))
        (uniformFinProbability (n+1) (Nat.succ_pos n)).toMeasure = Measure.dirac (spec.descriptor y)
      rw [show (fun i : Fin (n+1) => spec.descriptor (w i)) =
        (fun _ => spec.descriptor y) from funext (fun i => hw i), Measure.map_const]
      simp
    simp_rw [hemp] at hc
    exact persistent_not_dirac hr _ (tendsto_nhds_unique hc tendsto_const_nhds)
  exact hfalse.exists.elim fun _ h => h

end PermanssonResearch.Nontriviality
