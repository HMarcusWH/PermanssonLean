import PermanssonResearch.ContinuousTime.ErgodicOccupation
import Mathlib.Probability.Distributions.Bernoulli

namespace PermanssonResearch.ContinuousTime.TimeOccupationCountermodels
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open MultipleLimit.FiniteCanonicalPath MultipleLimit.ClassStationarySelectionLaw
open MultipleLimit.FiniteKernelInvariantUniqueness MultipleLimit.KernelCommunication MultipleLimit.CanonicalClassSelector

noncomputable def twoThirds : unitInterval := ⟨2/3, by constructor <;> norm_num⟩
noncomputable def refresh := bernoulliMeasure true false twoThirds
instance : IsProbabilityMeasure refresh := by unfold refresh; infer_instance
noncomputable def K : Kernel Bool Bool := Kernel.const Bool refresh
instance : IsMarkovKernel K := by unfold K; infer_instance

/-- The probability of a true jump at a virtual tick depends on the state, although
there is a single common virtual tick rate. -/
theorem unequal_switch_probability : (K false).real {true} = 2/3 ∧ (K true).real {false} = 1/3 := by
  constructor
  · change refresh.real {true} = _
    rw [refresh, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    rfl
  · change refresh.real {false} = _
    rw [refresh, bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [twoThirds]

/-- Every true jump in this two-state model alternates, but physical-time occupancy
of `true` converges almost surely to 2/3 rather than its jump-count frequency 1/2. -/
theorem refresh_calendar (r : PositiveRate) (μ : ProbabilityMeasure Bool) :
    ∀ᵐ p ∂uniformSequence.prod (canonicalPathLaw K μ.toMeasure),
      Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 (fun b => if b=true then 1 else 0) t / t) atTop (𝓝 (2/3:ℝ)) := by
  filter_upwards [canonical_calendar_occupation r K μ] with p hp
  have h := hp true
  let π := stationaryForSet K (CommunicatingClass K (selectedRepresentative K p.2))
  have he := (selectedStationary_spec K p.2).1.def
  change π.toMeasure.bind (fun _ => refresh) = π.toMeasure at he
  rw [Measure.bind_const, measure_univ, one_smul] at he
  have hm : realPointMass π true = 2/3 := by
    change π.toMeasure.real {true} = _
    rw [← he]
    exact unequal_switch_probability.1
  rw [← hm]
  exact h

noncomputable def alternating : Kernel Bool Bool := Kernel.deterministic Bool.not (measurable_of_finite _)
instance : IsMarkovKernel alternating := by unfold alternating; infer_instance

/-- The skeleton has period two. Calendar time still gives half the occupation to each state. -/
theorem periodic_calendar (r : PositiveRate) (μ : ProbabilityMeasure Bool) :
    ∀ᵐ p ∂uniformSequence.prod (canonicalPathLaw alternating μ.toMeasure),
      Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 (fun b => if b=true then 1 else 0) t / t) atTop (𝓝 (1/2:ℝ)) := by
  filter_upwards [canonical_calendar_occupation r alternating μ] with p hp
  let π := stationaryForSet alternating (CommunicatingClass alternating (selectedRepresentative alternating p.2))
  have hi := (selectedStationary_spec alternating p.2).1.def
  change π.toMeasure.bind (fun x => Measure.dirac (!x)) = π.toMeasure at hi
  rw [Measure.bind_dirac_eq_map _ (measurable_of_finite _)] at hi
  have hmass := congrArg (fun m : Measure Bool => m.real {true}) hi
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)] at hmass
  have hpre : Bool.not ⁻¹' ({true} : Set Bool) = ({true}ᶜ : Set Bool) := by ext b; cases b <;> simp
  rw [hpre, measureReal_compl (measurableSet_singleton _), probReal_univ] at hmass
  have hhalf : realPointMass π true = 1/2 := by change π.toMeasure.real {true} = _; linarith
  rw [← hhalf]
  exact hp true

/-- Static two-class paths realize different limits under the very same clock. -/
theorem realized_absorbing_class (c : ArrivalClock) (b : Bool) :
    Tendsto (fun t => c.elapsedScore (fun _ => b) (fun v => if v=true then 1 else 0) t / t)
      atTop (𝓝 (if b=true then 1 else 0)) :=
  c.elapsed_converges_after_entry _ _ _ ⟨0,fun _ _ => rfl⟩

noncomputable def staticPaths := refresh.map (fun b (_ : ℕ) => b)
instance : IsProbabilityMeasure staticPaths :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval (fun _ => measurable_id)).aemeasurable).mpr inferInstance

private theorem static_selection : ∀ᵐ z ∂staticPaths, ∃ N : ℕ, ∀ k ≥ N,
    (if z k=true then (1:ℝ) else 0) = (if z 0=true then 1 else 0) := by
  apply ae_map_iff (Measurable.of_eval (fun (_ : ℕ) => measurable_id)).aemeasurable _ |>.mpr
  · exact ae_of_all _ fun b => ⟨0,fun _ _ => rfl⟩
  · simp only [Set.ofPred_exists, Set.ofPred_forall]
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    let f := fun b : Bool => if b=true then (1:ℝ) else 0
    exact measurableSet_eq_fun ((measurable_of_finite f).comp (measurable_pi_apply k)) ((measurable_of_finite f).comp (measurable_pi_apply 0))

/-- The selected class is a random zero-or-one outcome, whereas its expected
physical-time share is 2/3 for this nonirreducible initial mixture. -/
theorem absorbing_mixture (r : PositiveRate) :
    Tendsto (fun t => ∫ p, (clockOf r p.1).elapsedScore p.2 (fun b => if b=true then 1 else 0) t / t
      ∂uniformSequence.prod staticPaths) atTop (𝓝 (2/3:ℝ)) := by
  let f := fun b : Bool => if b=true then (1:ℝ) else 0
  have hf : Measurable f := measurable_of_finite _
  have he := expected_class_occupation r staticPaths f hf (by intro b; cases b <;> norm_num [f])
    (by intro b; cases b <;> norm_num [f]) (fun z => f (z 0)) static_selection
  have hl : (∫ z, f (z 0) ∂staticPaths) = 2/3 := by
    have mc : Measurable (fun (b : Bool) (_:ℕ) => b) := Measurable.of_eval fun _ => measurable_id
    have mf : Measurable (fun z : ℕ → Bool => f (z 0)) := hf.comp (measurable_pi_apply 0)
    rw [staticPaths, integral_map mc.aemeasurable mf.aestronglyMeasurable]
    change (∫ b, f b ∂refresh) = _
    have trueMass : refresh.real {true} = 2/3 := unequal_switch_probability.1
    rw [integral_fintype (Integrable.of_finite)]
    simp [f, trueMass]
  simpa only [hl] using he

end PermanssonResearch.ContinuousTime.TimeOccupationCountermodels
