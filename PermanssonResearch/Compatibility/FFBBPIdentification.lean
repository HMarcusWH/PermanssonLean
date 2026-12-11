import PermanssonResearch.ApplicationBridge.IdentifiedSetReceiptV2
import PermanssonResearch.Identification.CompatibleModelSet
import PermanssonResearch.Compatibility.FiniteLawCorrespondenceV2

/-! Receiving structural identification on literal finite observation laws.
These independent proofs do not import a foreign quotient axiom or promote
finite observed samples into an exhaustive structural model class.
-/
namespace PermanssonResearch.Compatibility.IdentificationV2

open PermanssonResearch.Identification
open PermanssonResearch.ActionTrace
open PermanssonResearch.ApplicationBridge.IdentifiedSetReceiptV2

set_option autoImplicit false

variable {M D E S : Type*}

def lawFiber (observation : M → D) (target : D) (family : Set M) : Set M :=
  {m | m ∈ family ∧ observation m = target}

/-- A fixed common coarsening can enlarge a fiber. No reverse inclusion is
available without a separate injectivity or sufficient-information premise. -/
theorem coarsening_inclusion (observation : M → D) (target : D)
    (family : Set M) (coarsen : D → E) :
    lawFiber observation target family ⊆ lawFiber (coarsen ∘ observation) (coarsen target) family := by
  rintro m ⟨member, same⟩
  exact ⟨member, by simp only [Function.comp_apply, same]⟩

/-- Identification requires effect constancy on actual observation fibers. -/
theorem identified_iff_fiber_constant (observation : M → D) (effect : M → ℝ)
    (family : Set M) :
    Identified observation effect family ↔
      ∀ target m, m ∈ lawFiber observation target family →
        ∀ n, n ∈ lawFiber observation target family → effect m = effect n := by
  constructor
  · intro identified target m hm n hn
    exact identified m hm.1 n hn.1 (hm.2.trans hn.2.symm)
  · intro constant m hm n hn same
    exact constant (observation m) m ⟨hm, rfl⟩ n ⟨hn, same.symm⟩

theorem distinct_effect_witness (observation : M → D) (effect : M → ℝ)
    (family : Set M) (m n : M) (hm : m ∈ family) (hn : n ∈ family)
    (same : observation m = observation n) (different : effect m ≠ effect n) :
    ¬ Identified observation effect family := by
  intro identified
  exact different (identified m hm n hn same)

/-- The literal checker equates the represented observation rows themselves,
including every start/action/category in the declared complete design. -/
theorem literal_exact_compatibility {ns na ny nc nr : ℕ}
    (m : Model ns na ny nc) (valid : Valid m)
    (starts : Fin nr → Fin ns) (actions : Fin nr → Fin na)
    (data : Fin nr → Fin nc → ℚ) :
    ExactCompatible m starts actions data ↔
      ∀ r c, (observationRow m valid (starts r) (actions r)).mass c = (data r c : ℝ) := by
  constructor
  · intro compatible r c
    rw [observation_actual, compatible r c]
  · intro same r c
    have actual := same r c
    rw [observation_actual] at actual
    exact_mod_cast actual

/-- A reported full-domain gap needs a nonempty compatible domain and every
transported start. It supplies no signed direction by itself. -/
theorem gap_requires_domain (family : Set M) (starts : Set S) (effect : M → S → ℝ)
    (m : M) (s : S) (member : m ∈ family) (start : s ∈ starts)
    (gap : ℝ) (positive : 0 < gap)
    (bound : ∀ x ∈ family, ∀ t ∈ starts, gap ≤ |effect x t|) :
    family.Nonempty ∧ starts.Nonempty ∧ effect m s ≠ 0 := by
  refine ⟨⟨m, member⟩, ⟨s, start⟩, ?_⟩
  intro zero
  have h := bound m member s start
  rw [zero, abs_zero] at h
  linarith

end PermanssonResearch.Compatibility.IdentificationV2
