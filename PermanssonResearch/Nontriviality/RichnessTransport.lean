import PermanssonResearch.Nontriviality.PersistentRichness

namespace PermanssonResearch.Nontriviality
open MeasureTheory PermanssonLean PermanssonLean.RegimeSpecification

variable {S X A S' X' A' H : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace S'] [MeasurableSpace X'] [MeasurableSpace A'] [MeasurableSpace H]

/-- At every represented restart, preserve the complete path measure and
factor the descriptor. This suffices at every positive witnessing time. -/
theorem forward_transport (M : StrategicWorldModel S X A) (N : StrategicWorldModel S' X' A')
    (spec : RegimeSpecification (JointState S X) H)
    (coarse : RegimeSpecification (JointState S' X') H)
    (q : JointState S X → JointState S' X') (hq : Measurable q)
    (hdesc : ∀ s, coarse.descriptor (q s) = spec.descriptor s)
    (hbasin : ∀ y ∈ spec.basin, q y ∈ coarse.basin)
    (hpath : ∀ y ∈ spec.basin, Measure.map (fun w : ℕ → JointState S X => q ∘ w)
      (M.pathLaw (Measure.dirac y)) = N.pathLaw (Measure.dirac (q y)))
    (hrich : ForwardDescriptorRichness M spec) : ForwardDescriptorRichness N coarse := by
  obtain ⟨y,hy,t,u,hne⟩ := hrich
  have observed (n : ℕ) : descriptorLaw N coarse (diracProba (q y)) n =
      descriptorLaw M spec (diracProba y) n := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun w : ℕ → JointState S' X' => coarse.descriptor (w n))
        (N.pathLaw (Measure.dirac (q y))) = _
    rw [← hpath y hy, Measure.map_map (measurable_descriptorAt coarse n)
      (show Measurable (fun w : ℕ → JointState S X => q ∘ w) from
        Measurable.of_eval (fun i => hq.comp (measurable_pi_apply i)))]
    change Measure.map (fun w : ℕ → JointState S X => coarse.descriptor (q (w n)))
      (M.pathLaw (Measure.dirac y)) = _
    simp only [hdesc]
    rfl
  refine ⟨q y, hbasin y hy, t, u, ?_⟩
  simpa only [observed] using hne

/-- Descriptor pushforward preserves the mass witness when the two declared
sets descend and their images retain a positive measured separation. -/
theorem persistent_transport {H' : Type*} [MeasurableSpace H'] [PseudoMetricSpace H']
    [PseudoMetricSpace H] (ν : ProbabilityMeasure H) (f : H → H') (hf : Measurable f)
    {c d : Set H} {c' d' : Set H'} {g g' : ℝ} {k : ENNReal}
    (h : PersistentDescriptorRichness ν c d g k) (hc : MeasurableSet c') (hd : MeasurableSet d')
    (hl : c ⊆ f ⁻¹' c') (hr : d ⊆ f ⁻¹' d')
    (hpos : 0 < g') (hsep : ∀ a ∈ c', ∀ b ∈ d', g' ≤ dist a b) :
    PersistentDescriptorRichness (ν.map f) c' d' g' k := by
  obtain ⟨_, _, _, hk, _, hleft, hright⟩ := h
  refine ⟨hc, hd, hpos, hk, hsep, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hc]
    exact hleft.trans (measure_mono hl)
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hd]
    exact hright.trans (measure_mono hr)

end PermanssonResearch.Nontriviality
