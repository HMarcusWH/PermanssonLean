import PermanssonResearch.Composition.CompleteBeliefValue

/-! The blind comparator optimizes over complete, admitted fixed sequences.
Only a present comparator can produce a gain. -/
namespace PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

variable {ns nx na no : ℕ} (m : RationalObservationInput ns nx na no)
  (options : Fin (ns * nx) → Finset (Fin na)) (R : Joint ns nx → ℚ)

def completeSequences (h : ℕ) (g : Joint ns nx → ℚ) : Finset (List (Fin na)) :=
  ((Finset.univ : Finset (Fin h → Fin na)).image List.ofFn).filter
    (fun seq => seqLegal m options seq g = true)

theorem completeSequences_mem (h : ℕ) (g : Joint ns nx → ℚ) (seq : List (Fin na)) :
    seq ∈ completeSequences m options h g ↔ seq.length = h ∧ seqLegal m options seq g = true := by
  simp only [completeSequences, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hl⟩
    exact ⟨List.length_ofFn, hl⟩
  · rintro ⟨hlen, hl⟩
    subst h
    exact ⟨⟨seq.get, List.ofFn_get seq⟩, hl⟩

def completeBlindValue (h : ℕ) (g : Joint ns nx → ℚ) : Option ℚ :=
  if hne : (completeSequences m options h g).Nonempty then
    some ((completeSequences m options h g).sup' hne (fun seq => seqValue m R seq g))
  else none

theorem completeBlindValue_none_iff (h : ℕ) (g : Joint ns nx → ℚ) :
    completeBlindValue m options R h g = none ↔
      ¬ ∃ seq : List (Fin na), seq.length = h ∧ seqLegal m options seq g = true := by
  have he : (completeSequences m options h g).Nonempty ↔
      ∃ seq : List (Fin na), seq.length = h ∧ seqLegal m options seq g = true :=
    exists_congr (completeSequences_mem m options h g)
  by_cases hn : (completeSequences m options h g).Nonempty <;> simp [completeBlindValue, hn, ← he]

theorem completeBlindValue_attained (h : ℕ) (g : Joint ns nx → ℚ) (B : ℚ)
    (hb : completeBlindValue m options R h g = some B) :
    (∃ seq : List (Fin na), seq.length = h ∧ seqLegal m options seq g = true ∧
      seqValue m R seq g = B) ∧
    ∀ seq : List (Fin na), seq.length = h → seqLegal m options seq g = true →
      seqValue m R seq g ≤ B := by
  by_cases hn : (completeSequences m options h g).Nonempty
  · have hv : (completeSequences m options h g).sup' hn (fun seq => seqValue m R seq g) = B := by
      simpa [completeBlindValue, hn] using hb
    obtain ⟨seq, hm, hmax⟩ := Finset.exists_mem_eq_sup' hn (fun seq => seqValue m R seq g)
    obtain ⟨hlen, hlegal⟩ := (completeSequences_mem m options h g seq).mp hm
    refine ⟨⟨seq, hlen, hlegal, hmax.symm.trans hv⟩, fun s hs hl => ?_⟩
    rw [← hv]
    exact Finset.le_sup' (fun seq => seqValue m R seq g)
      ((completeSequences_mem m options h g s).mpr ⟨hs, hl⟩)
  · simp [completeBlindValue, hn] at hb

/-- An existing receipt with a legal attaining blind sequence recovers its
comparator in the complete-sequence formulation. -/
theorem completeBlindValue_of_checked (h : ℕ) (g : Joint ns nx → ℚ) (seq : List (Fin na))
    (B : ℚ) (old : BlindChecks m options R g h seq B) :
    completeBlindValue m options R h g = some B := by
  obtain ⟨hlen, hlegal, hv, hbest⟩ := old
  have hmem := (completeSequences_mem m options h g seq).mpr ⟨hlen, hlegal⟩
  have hn : (completeSequences m options h g).Nonempty := ⟨seq, hmem⟩
  simp only [completeBlindValue, hn, ↓reduceDIte, Option.some.injEq]
  apply le_antisymm
  · apply (Finset.sup'_le_iff hn _).mpr
    intro s hs
    obtain ⟨hlen', hl⟩ := (completeSequences_mem m options h g s).mp hs
    simpa only [hlen', hbest] using seqValue_le_blind m options R s g hl
  · rw [← hv]
    exact Finset.le_sup' (fun s => seqValue m R s g) hmem

variable (prior : RationalBelief ns nx)

/-- Numerical difference has meaning only when both feasible classes exist. -/
def completeObservationGain (h : ℕ) : Option ℚ := do
  let observed ← completeRootValue m options R prior h
  let blind ← completeBlindValue m options R h prior.weight
  return observed - blind

/-- A present blind comparator is attained on the actual law by an admitted
fixed sequence, and bounds the actual return of every admitted sequence. -/
theorem completeBlindValue_actual [NeZero na] (h : ℕ) (B : ℚ)
    (hb : completeBlindValue m options R h prior.weight = some B) :
    (∃ seq : List (Fin na), seq.length = h ∧ seqLegal m options seq prior.weight = true ∧
      RootLegal m prior options h (blindPolicy h seq) ∧
      actualValue m prior R h (blindPolicy h seq) = (B : ℝ)) ∧
    ∀ seq : List (Fin na), seq.length = h → seqLegal m options seq prior.weight = true →
      actualValue m prior R h (blindPolicy h seq) ≤ (B : ℝ) := by
  obtain ⟨⟨seq, hlen, hlegal, hv⟩, hupper⟩ :=
    completeBlindValue_attained m options R h prior.weight B hb
  have hvalue : ∀ seq' : List (Fin na), seq'.length = h →
      actualValue m prior R h (blindPolicy h seq') = (seqValue m R seq' prior.weight : ℝ) := by
    intro seq' hl
    subst h
    rw [blindPolicy, actualValue_tree, constTree_value]
  refine ⟨⟨seq, hlen, hlegal, ?_, by rw [hvalue seq hlen, hv]⟩, fun s hs hl => ?_⟩
  · subst h
    exact selected_root_legal m prior options _ _ (constTree_legal m options seq
      prior.weight prior.weight prior.nonneg prior.nonneg (fun _ hy => hy) hlegal)
  · rw [hvalue s hs]
    exact_mod_cast hupper s hs hl

theorem completeObservationGain_of_blind [NeZero na] (h : ℕ) (B : ℚ)
    (hb : completeBlindValue m options R h prior.weight = some B) :
    completeObservationGain m options R prior h = some (rootViableValue m options R prior h - B) ∧
      0 ≤ rootViableValue m options R prior h - B := by
  obtain ⟨⟨seq, _, _, hlegal, hv⟩, _⟩ := completeBlindValue_actual m options R prior h B hb
  have hf := (rootFeasible_iff m options prior h).mpr ⟨blindPolicy h seq, hlegal⟩
  have hu := actualValue_le_rootViableValue m options R prior h _ hlegal
  rw [hv] at hu
  refine ⟨by simp [completeObservationGain, completeRootValue, hf, hb], sub_nonneg.mpr ?_⟩
  exact_mod_cast hu

/-- Full-menu R5b receipts recover all three values and the same tree law. -/
theorem complete_of_bound_receipt [NeZero na] (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s)
    (hfull : ∀ i : Fin (ns * nx), ∀ a : Fin na, a ∈ s.options i)
    (hc : checkBoundBelief s r = true) :
    CompleteTreeChecks s.obs s.options s.reward s.prior s.horizon r.roots r.optimum r.law ∧
    completeBlindValue s.obs s.options s.reward s.horizon s.prior.weight = some r.blind ∧
    completeObservationGain s.obs s.options s.reward s.prior s.horizon = some r.gain := by
  obtain ⟨ht, hb, hg⟩ := checkBoundBelief_sound s r hc
  have ht' := fullMenu_completeTreeChecks s.obs s.options s.reward s.prior hfull s.horizon
    r.roots r.optimum r.law (checkBeliefTree_sound s.obs s.options s.reward s.prior.weight
      s.horizon r.roots r.optimum r.law ht)
  have hb' := completeBlindValue_of_checked s.obs s.options s.reward s.horizon s.prior.weight
    r.blindSeq r.blind (checkBlind_sound s.obs s.options s.reward s.prior.weight
      s.horizon r.blindSeq r.blind hb)
  exact ⟨ht', hb', by simp [completeObservationGain, ht'.1, hb', hg]⟩

end PermanssonResearch.Composition
