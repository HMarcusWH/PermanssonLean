import PermanssonResearch.Perturbation.ProductActionError

/-! Receiving-side semantics for independently supplied finite labeled counts.
No theorem or compiled artifact from the contributing repository is imported.
The domain is an entire finite type; atom labels in the input list can repeat. -/

namespace PermanssonResearch.Compatibility.FiniteLaw

open PermanssonResearch.ActionTrace
open scoped BigOperators

variable {α β : Type} [Fintype α] [DecidableEq α]

def total : List (α × ℕ) → ℕ
  | [] => 0
  | x :: xs => x.2 + total xs

def atomCount : List (α × ℕ) → α → ℕ
  | [], _ => 0
  | x :: xs, a => (if x.1 = a then x.2 else 0) + atomCount xs a

theorem sum_atomCount (xs : List (α × ℕ)) :
    (∑ a, atomCount xs a) = total xs := by
  induction xs with
  | nil => simp [atomCount, total]
  | cons x xs ih => simp [atomCount, total, Finset.sum_add_distrib, ih]

noncomputable def row (xs : List (α × ℕ)) (h : 0 < total xs) : Row α where
  mass a := (atomCount xs a : ℝ) / (total xs : ℝ)
  nonneg a := by positivity
  total := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_atomCount]
    exact div_self (by exact_mod_cast h.ne')

theorem ratio_agreement (xs ys : List (α × ℕ)) (hx : 0 < total xs) (hy : 0 < total ys)
    (agree : ∀ a, atomCount xs a * total ys = atomCount ys a * total xs) (a : α) :
    (row xs hx).mass a = (row ys hy).mass a := by
  apply (div_eq_div_iff (by exact_mod_cast hx.ne' : (total xs : ℝ) ≠ 0)
    (by exact_mod_cast hy.ne' : (total ys : ℝ) ≠ 0)).2
  exact_mod_cast agree a

omit [Fintype α] in
/-- Splitting an atom at a repeated label preserves its aggregated weight. -/
theorem split_atom (xs : List (α × ℕ)) (label a : α) (m n : ℕ) :
    atomCount ((label, m + n) :: xs) a = atomCount ((label, m) :: (label, n) :: xs) a := by
  by_cases eq : label = a <;> simp [atomCount, eq, Nat.add_assoc]

def scale (k : ℕ) (xs : List (α × ℕ)) := xs.map fun x => (x.1, k * x.2)

omit [Fintype α] [DecidableEq α] in
theorem total_scale (k : ℕ) (xs : List (α × ℕ)) : total (scale k xs) = k * total xs := by
  induction xs with
  | nil => simp [scale, total]
  | cons x xs ih =>
    change k * x.2 + total (scale k xs) = k * (x.2 + total xs)
    rw [ih, Nat.mul_add]

omit [Fintype α] in
theorem atom_scale (k : ℕ) (xs : List (α × ℕ)) (a : α) :
    atomCount (scale k xs) a = k * atomCount xs a := by
  induction xs with
  | nil => simp [scale, atomCount]
  | cons x xs ih =>
    change (if x.1 = a then k * x.2 else 0) + atomCount (scale k xs) a =
      k * ((if x.1 = a then x.2 else 0) + atomCount xs a)
    by_cases eq : x.1 = a <;> simp [eq, ih, Nat.mul_add]

theorem scaled_row (k : ℕ) (xs : List (α × ℕ)) (hk : 0 < k) (hx : 0 < total xs) (a : α) :
    (row (scale k xs) (by rw [total_scale]; exact Nat.mul_pos hk hx)).mass a = (row xs hx).mass a := by
  apply ratio_agreement
  intro i
  rw [atom_scale, total_scale]
  ring

theorem split_row (xs : List (α × ℕ)) (label a : α) (m n : ℕ)
    (h₁ : 0 < total ((label, m + n) :: xs)) (h₂ : 0 < total ((label, m) :: (label, n) :: xs)) :
    (row ((label, m + n) :: xs) h₁).mass a =
      (row ((label, m) :: (label, n) :: xs) h₂).mass a := by
  change (atomCount ((label, m + n) :: xs) a : ℝ) / _ = _
  rw [split_atom]
  simp [row, total, Nat.add_assoc]

/-- Event mass is the sum of all admitted label counts divided by the actual total. -/
theorem event_probability (xs : List (α × ℕ)) (h : 0 < total xs) (s : Finset α) :
    (∑ a ∈ s, (row xs h).mass a) = (∑ a ∈ s, atomCount xs a : ℕ) / (total xs : ℝ) := by
  simp [row, Finset.sum_div]

omit [Fintype α] in
theorem restrict_atom (xs : List (α × ℕ)) (event : α → Bool) (a : α) :
    atomCount (xs.filter (fun x => event x.1)) a = if event a then atomCount xs a else 0 := by
  induction xs with
  | nil => simp [atomCount]
  | cons x xs ih =>
    by_cases eq : x.1 = a
    · cases ha : event a <;> simp [atomCount, ih, eq, ha]
    · cases ha : event a <;> cases hx : event x.1 <;>
        simp [atomCount, ih, eq, ha, hx]

theorem conditioned_atom (xs : List (α × ℕ)) (event : α → Bool) (a : α)
    (h : 0 < total (xs.filter fun x => event x.1)) :
    (row (xs.filter (fun x => event x.1)) h).mass a =
      (if event a then (atomCount xs a : ℝ) else 0) / (total (xs.filter fun x => event x.1) : ℝ) := by
  cases ha : event a <;> simp [row, restrict_atom, ha]

/-- Transport under a deterministic relabeling uses the existing receiving row map. -/
theorem pushforward [Fintype β] (xs : List (α × ℕ)) (h : 0 < total xs)
    (f : α → β) (score : β → ℝ) :
    ((row xs h).map f).expect score = (row xs h).expect (fun a => score (f a)) :=
  Row.expect_map _ _ _

/-- Each channel row has its own positive normalizer. -/
theorem channel [Fintype β] [DecidableEq β] (xs : List (α × ℕ)) (h : 0 < total xs)
    (ys : α → List (β × ℕ)) (hy : ∀ a, 0 < total (ys a)) (score : β → ℝ) :
    ((row xs h).bind (fun a => row (ys a) (hy a))).expect score =
      (row xs h).expect (fun a => (row (ys a) (hy a)).expect score) :=
  Row.expect_bind _ _ _

/-- On a common complete finite domain, this half-L1 calculation equals the
receiving event total variation of the two actual probability measures. -/
theorem eventTV_halfL1 [MeasurableSpace α] [MeasurableSingletonClass α]
    (xs ys : List (α × ℕ)) (hx : 0 < total xs) (hy : 0 < total ys) :
    PermanssonLean.ProbabilitySupport.eventTotalVariation (row xs hx).measure (row ys hy).measure =
      (∑ a, |(atomCount xs a : ℝ) / total xs - (atomCount ys a : ℝ) / total ys|) / 2 := by
  exact (PermanssonResearch.ApproxEquilibrium.eventTV_eq_rowTV (row xs hx) (row ys hy)).trans
    (PermanssonResearch.ApproxEquilibrium.rowTV_half_l1 (row xs hx) (row ys hy))

end PermanssonResearch.Compatibility.FiniteLaw
