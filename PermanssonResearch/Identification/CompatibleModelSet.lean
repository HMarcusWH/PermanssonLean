import PermanssonResearch.MultiAgent.FiniteMediation
import Mathlib.Data.Finset.Max

/-! Identification relative to an explicitly enumerated model class and a full finite set
of comparison starts. The atom law and comparison target are distinct functions. -/
namespace PermanssonResearch.Identification
noncomputable section
variable {M S D : Type*}

def compatible (models : Finset M) (accept : M → Prop) [DecidablePred accept] : Finset M :=
  models.filter accept

theorem mem_compatible (models : Finset M) (accept : M → Prop) [DecidablePred accept] (m : M) :
    m ∈ compatible models accept ↔ m ∈ models ∧ accept m := Finset.mem_filter

def Identified (observe : M → D) (target : M → ℝ) (models : Set M) : Prop :=
  ∀ m ∈ models, ∀ n ∈ models, observe m = observe n → target m = target n

/-- The receiving identification criterion fails on the two existing full SCM records. -/
theorem mediation_not_identified :
    ¬ Identified (fun b => (MultiAgent.FiniteMediation.nonidentificationSCM b).observationalOutcomeMass)
      (fun b => (MultiAgent.FiniteMediation.nonidentificationSCM b).response () true false) Set.univ := by
  intro h
  have heq := h false (Set.mem_univ _) true (Set.mem_univ _) (by
    funext c t m y
    exact MultiAgent.FiniteMediation.two_SCMs_same_observational_law c t m y)
  obtain ⟨hl, hr⟩ := MultiAgent.FiniteMediation.two_SCMs_different_joint_do
  exact zero_ne_one (hl.symm.trans (heq.trans hr))

/-- Models and starts are enumerated by a full Cartesian product, including starts on which
the property is unchanged by intervention. -/
def effects (models : Finset M) (starts : Finset S) (effect : M → S → ℝ) : Finset ℝ :=
  (models ×ˢ starts).image (fun p => effect p.1 p.2)

theorem mem_effects (models : Finset M) (starts : Finset S) (effect : M → S → ℝ) (x : ℝ) :
    x ∈ effects models starts effect ↔ ∃ m ∈ models, ∃ s ∈ starts, effect m s = x := by
  classical
  constructor
  · intro hx
    obtain ⟨⟨m,s⟩, hpair, hex⟩ := Finset.mem_image.mp hx
    obtain ⟨hm,hs⟩ := Finset.mem_product.mp hpair
    exact ⟨m, hm, s, hs, hex⟩
  · rintro ⟨m, hm, s, hs, rfl⟩
    exact Finset.mem_image.mpr ⟨(m,s), Finset.mem_product.mpr ⟨hm, hs⟩, rfl⟩

theorem signed_bounds (models : Finset M) (starts : Finset S) (effect : M → S → ℝ)
    (h : (effects models starts effect).Nonempty) {m : M} (hm : m ∈ models)
    {s : S} (hs : s ∈ starts) :
    (effects models starts effect).min' h ≤ effect m s ∧
      effect m s ≤ (effects models starts effect).max' h := by
  have hx := (mem_effects models starts effect _).2 ⟨m, hm, s, hs, rfl⟩
  exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩

/-- In a nonempty finite bank, a zero minimum absolute effect has an actual model/start witness. -/
theorem zero_gap_iff (models : Finset M) (starts : Finset S) (effect : M → S → ℝ)
    (h : (effects models starts (fun m s => |effect m s|)).Nonempty) :
    (effects models starts (fun m s => |effect m s|)).min' h = 0 ↔
      ∃ m ∈ models, ∃ s ∈ starts, effect m s = 0 := by
  let E := effects models starts (fun m s => |effect m s|)
  have hmin := (mem_effects models starts (fun m s => |effect m s|) (E.min' h)).1
    (Finset.min'_mem E h)
  obtain ⟨m, hm, s, hs, hms⟩ := hmin
  constructor
  · intro hz
    exact ⟨m, hm, s, hs, abs_eq_zero.mp (hms.trans hz)⟩
  · rintro ⟨n, hn, t, ht, hzero⟩
    apply le_antisymm
    · exact Finset.min'_le E 0 ((mem_effects _ _ _ _).2 ⟨n, hn, t, ht, by simp [hzero]⟩)
    · exact (abs_nonneg _).trans_eq hms

end
end PermanssonResearch.Identification
