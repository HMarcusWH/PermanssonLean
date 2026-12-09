import PermanssonResearch.HistorySemantics.RegimeTransport

/-! Receiving proofs for complete finite rational marked-history receipts.

The kernel checks every labelled marked row and every partition refinement.
The final finite code is identified with the existing coarsest stable
partition, not merely with a one-tick observation relation. Restart support
and complete fixed-label word laws are reflected in the same original model.
Property descent covers all marks and the declared terminal readout, for any
finite label schedule. Richness and empirical identification are not inferred.
-/
namespace PermanssonResearch.ApplicationBridge.HistoryQuotientReceiptV2

open PermanssonResearch.ActionTrace PermanssonResearch.HistorySemantics

set_option autoImplicit false

variable {S J M : Type*} [Fintype S] [Fintype M]
  [DecidableEq S] [DecidableEq M]

def RowChecks (mass : J → S → M × S → ℚ) : Prop :=
  ∀ j s, (∀ e, 0 ≤ mass j s e) ∧ ∑ e, mass j s e = 1

noncomputable def realRow {A : Type*} [Fintype A]
    (mass : A → ℚ) (nonneg : ∀ a, 0 ≤ mass a) (total : ∑ a, mass a = 1) : Row A where
  mass a := (mass a : ℝ)
  nonneg a := by exact_mod_cast nonneg a
  total := by exact_mod_cast total

noncomputable def protocol (mass : J → S → M × S → ℚ)
    (valid : RowChecks mass) (readout : S → ℕ) (baseline : J) : Protocol S J M ℕ where
  readout := readout
  baseline := baseline
  row j s := realRow (mass j s) (valid j s).1 (valid j s).2

/-- Full joint mark/class mass, including all destination states. -/
def aggregate (mass : J → S → M × S → ℚ) (code : S → S)
    (j : J) (s : S) (target : M × S) : ℚ :=
  ∑ e, if (e.1, code e.2) = target then mass j s e else 0

def RefinementChecks (mass : J → S → M × S → ℚ) (old next : S → S) : Prop :=
  ∀ x y, next x = next y ↔ old x = old y ∧
    ∀ j target, aggregate mass old j x target = aggregate mass old j y target

instance [Fintype J] (mass : J → S → M × S → ℚ) : Decidable (RowChecks mass) := by
  unfold RowChecks
  infer_instance

instance [Fintype J] (mass : J → S → M × S → ℚ) (old next : S → S) :
    Decidable (RefinementChecks mass old next) := by
  unfold RefinementChecks
  infer_instance

theorem aggregate_actual (mass : J → S → M × S → ℚ)
    (valid : RowChecks mass) (readout : S → ℕ) (baseline : J)
    (code : S → S) (j : J) (s : S) (target : M × S) :
    (((protocol mass valid readout baseline).row j s).map
      (fun e => (e.1, code e.2))).mass target = (aggregate mass code j s target : ℝ) := by
  simp only [protocol, realRow, Row.map, aggregate, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (e.1, code e.2) = target <;> simp [h]

/-- Indicator tests give the reverse implication; an idempotent class
representative gives every descending test in the forward implication. -/
theorem step_iff_map_mass (p : Protocol S J M ℕ) (code : S → S)
    (idempotent : ∀ s, code (code s) = code s) (x y : S) :
    (refinesStep p (Setoid.ker code)).r x y ↔ code x = code y ∧
      ∀ j target,
        ((p.row j x).map (fun e => (e.1, code e.2))).mass target =
        ((p.row j y).map (fun e => (e.1, code e.2))).mass target := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro j target
    have tests := h.2 j (fun e => if (e.1, code e.2) = target then 1 else 0) (by
      intro m a b hab
      change code a = code b at hab
      simp only [hab])
    have indicator (r : Row (M × S)) :
        r.expect (fun e => if (e.1, code e.2) = target then 1 else 0) =
          (r.map (fun e => (e.1, code e.2))).mass target := by
      simp only [Row.expect, Row.map]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : (e.1, code e.2) = target <;> simp [h]
    exact (indicator _).symm.trans (tests.trans (indicator _))
  · rintro ⟨hcode, hmass⟩
    refine ⟨hcode, ?_⟩
    intro j f hf
    have descent : (fun e : M × S => f (e.1, code e.2)) = f := by
      funext e
      exact hf e.1 (code e.2) e.2 (idempotent e.2)
    calc
      (p.row j x).expect f =
          ((p.row j x).map (fun e => (e.1, code e.2))).expect f := by
        rw [Row.expect_map, descent]
      _ = ((p.row j y).map (fun e => (e.1, code e.2))).expect f := by
        unfold Row.expect
        apply Finset.sum_congr rfl
        intro target _
        rw [hmass j target]
      _ = (p.row j y).expect f := by rw [Row.expect_map, descent]

theorem checked_refinement (mass : J → S → M × S → ℚ)
    (valid : RowChecks mass) (readout : S → ℕ) (baseline : J)
    (old next : S → S) (idempotent : ∀ s, old (old s) = old s)
    (checked : RefinementChecks mass old next) :
    Setoid.ker next = refinesStep (protocol mass valid readout baseline) (Setoid.ker old) := by
  apply Setoid.ext
  intro x y
  rw [step_iff_map_mass _ old idempotent x y]
  constructor
  · intro h
    obtain ⟨hcode, hmass⟩ := (checked x y).mp h
    refine ⟨hcode, ?_⟩
    intro j target
    rw [aggregate_actual, aggregate_actual, hmass j target]
  · rintro ⟨hcode, hmass⟩
    apply (checked x y).mpr
    refine ⟨hcode, ?_⟩
    intro j target
    have h := hmass j target
    rw [aggregate_actual, aggregate_actual] at h
    exact_mod_cast h

/-- A checked finite refinement chain ending at a fixed point is exactly the
existing stable partition. No maximality premise is taken from the producer. -/
theorem stable_eq_of_round (p : Protocol S J M ℕ) (code : S → S) (round : ℕ)
    (atRound : Setoid.ker code = partition p round)
    (readout : Setoid.ker code ≤ Setoid.ker p.readout)
    (fixed : Setoid.ker code = refinesStep p (Setoid.ker code)) :
    Setoid.ker code = stablePartition p := by
  apply le_antisymm
  · exact stablePartition_coarsest p _ readout (le_of_eq fixed)
  · rw [atRound]
    apply stable_le_partition p _ (stablePartition_readout p)
    exact le_of_eq (stablePartition_fixed p).symm

/-- Any finite path score of the full marks and terminal declared readout
descends along the actual checked code, for arbitrary fixed label schedules. -/
theorem same_class_value (p : Protocol S J M ℕ) (code : S → S)
    (checked : Setoid.ker code = stablePartition p)
    (n : ℕ) (labels : Fin n → J) (score : (Fin n → M) → ℕ → ℝ)
    (x y : S) (same : code x = code y) :
    markedValue p n labels score x = markedValue p n labels score y := by
  classical
  have equivalent : (stablePartition p).r x y := by
    rw [← checked]
    exact same
  have classes : Quotient.mk (stablePartition p) x = Quotient.mk (stablePartition p) y :=
    Quotient.sound equivalent
  calc
    markedValue p n labels score x =
      markedValue (coarseProtocol p) n labels score (Quotient.mk _ x) :=
        (markedValue_transport p n labels score x).symm
    _ = markedValue (coarseProtocol p) n labels score (Quotient.mk _ y) := by rw [classes]
    _ = markedValue p n labels score y := markedValue_transport p n labels score y

/-- Exact baseline pushforward, with the original initial law and stage. -/
def pastMass (mass : J → S → M × S → ℚ) (baseline : J) (initial : S → ℚ) : ℕ → S → ℚ
  | 0, target => initial target
  | n + 1, target => ∑ s, pastMass mass baseline initial n s *
      ∑ e, if e.2 = target then mass baseline s e else 0

theorem pastMass_actual (mass : J → S → M × S → ℚ)
    (valid : RowChecks mass) (readout : S → ℕ) (baseline : J)
    (initial : S → ℚ) (nonneg : ∀ s, 0 ≤ initial s) (total : ∑ s, initial s = 1)
    (stage : ℕ) (target : S) :
    (pastLaw (protocol mass valid readout baseline) (realRow initial nonneg total) stage).mass target =
      (pastMass mass baseline initial stage target : ℝ) := by
  induction stage generalizing target with
  | zero => rfl
  | succ stage ih =>
    simp only [pastLaw, Row.bind, pastMass, Rat.cast_sum, Rat.cast_mul]
    simp_rw [ih]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    simp only [protocol, realRow, Row.map, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e.2 = target <;> simp [h]

/-- Complete fixed-label marked-word atom, without dropping correlations. -/
def wordMass (mass : J → S → M × S → ℚ) (label : J) :
    (n : ℕ) → (Fin n → M) → S → ℚ
  | 0, _, _ => 1
  | n + 1, word, state => ∑ e, if e.1 = word 0 then
      mass label state e * wordMass mass label n (Fin.tail word) e.2 else 0

theorem cons_map_mass {n : ℕ} (p : Row (Fin n → M)) (mark : M) (word : Fin (n+1) → M) :
    (p.map (fun tail => Fin.cons (α := fun _ => M) mark tail)).mass word =
      if mark = word 0 then p.mass (Fin.tail word) else 0 := by
  classical
  have cons_eq (tail : Fin n → M) :
      Fin.cons (α := fun _ => M) mark tail = word ↔ mark = word 0 ∧ tail = Fin.tail word := by
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrArg Fin.tail h⟩
    · rintro ⟨rfl, rfl⟩
      exact Fin.cons_self_tail word
  simp only [Row.map, cons_eq]
  by_cases h : mark = word 0 <;> simp [h]

theorem wordMass_actual (mass : J → S → M × S → ℚ)
    (valid : RowChecks mass) (readout : S → ℕ) (baseline : J)
    (label : J) (n : ℕ) (word : Fin n → M) (state : S) :
    (future (protocol mass valid readout baseline) n (fun _ => label) state).mass word =
      (wordMass mass label n word state : ℝ) := by
  classical
  induction n generalizing state with
  | zero =>
    have hword : (Fin.elim0 : Fin 0 → M) = word := Subsingleton.elim _ _
    simp [future, wordMass, Row.pure, hword]
  | succ n ih =>
    change (∑ e, (mass label state e : ℝ) *
      ((future (protocol mass valid readout baseline) n (fun _ => label) e.2).map
        (fun tail => Fin.cons (α := fun _ => M) e.1 tail)).mass word) = _
    simp_rw [cons_map_mass, ih]
    simp only [wordMass, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e.1 = word 0 <;> simp [h]

theorem signature_iff_wordMass (mass : J → S → M × S → ℚ)
    (valid : RowChecks mass) (readout : S → ℕ) (baseline : J)
    (n : ℕ) (left right : S) :
    signature (protocol mass valid readout baseline) n left =
      signature (protocol mass valid readout baseline) n right ↔
    readout left = readout right ∧ ∀ j word,
      wordMass mass j n word left = wordMass mass j n word right := by
  simp only [signature, Prod.mk.injEq]
  constructor
  · rintro ⟨hread, hlaws⟩
    refine ⟨hread, ?_⟩
    intro j word
    have h := congrFun (congrFun hlaws j) word
    rw [wordMass_actual, wordMass_actual] at h
    exact_mod_cast h
  · rintro ⟨hread, hlaws⟩
    refine ⟨hread, ?_⟩
    funext j word
    rw [wordMass_actual, wordMass_actual, hlaws j word]

end PermanssonResearch.ApplicationBridge.HistoryQuotientReceiptV2
