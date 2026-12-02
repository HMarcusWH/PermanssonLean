import PermanssonResearch.Quotient.DiscountedInitialMarginTransport
import PermanssonResearch.Quotient.DiscountedCanonicalWitnessExamples
import PermanssonResearch.Quotient.Q05ActualAtomClosure

/-! M-06 finite neutral regression. Two actual typed models have the same
physical kernel: identity and Boolean flip strategic updates. On each side
of the comparison the initial law is fixed across the admitted intervention.
The projected fine and coarse rows coincide in the identity-compression
fixture, while the initial distributions genuinely differ. The frozen Q05
provider supplies a separate nonidentity-compression control. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.Quotient.DiscountedInitialMismatchFixture
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.Probability
open PermanssonResearch.Probability.DependentHistory
open PermanssonResearch.Quotient.DiscountedCanonicalBridge
open PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch
open PermanssonResearch.Quotient.DiscountedLawFamilyMargin
open PermanssonResearch.Quotient.DiscountedInitialMarginTransport
set_option autoImplicit false
noncomputable section

abbrev Y := JointState Bool Unit

def keyState (b : Bool) : Y := (b, ())

def nextBit (treated b : Bool) : Bool := if treated then !b else b

def step (treated : Bool) (y : Y) : Y := keyState (nextBit treated y.1)

def action : Kernel Y Unit := Kernel.deterministic (fun _ => ()) Measurable.of_discrete

def world : Kernel (WorldInput Bool Unit Unit) Unit :=
  Kernel.deterministic (fun _ => ()) Measurable.of_discrete

def update (t : Bool) : Kernel (UpdateInput Bool Unit Unit) Bool :=
  Kernel.deterministic (fun z => nextBit t z.1.1.1) Measurable.of_discrete

def model (t : Bool) : StrategicWorldModel Bool Unit Unit where
  generator := {
    action := action
    update := update t
    action_isMarkov := by unfold action; infer_instance
    update_isMarkov := by unfold update; infer_instance
  }
  world := world
  world_isMarkov := by unfold world; infer_instance

theorem actual_induced_row (t : Bool) (y : Y) :
    (model t).inducedKernel y = Measure.dirac (step t y) := by
  classical
  apply Measure.ext
  intro E hE
  rw [StrategicWorldModel.inducedKernel_apply (model t) y hE]
  change (∫⁻ a : Unit, ∫⁻ x : Unit,
    (Measure.dirac (nextBit t y.1)) {s : Bool | (s,x) ∈ E}
    ∂(Measure.dirac ()) ∂(Measure.dirac ())) = _
  simp only [lintegral_dirac]
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Measure.dirac_apply' _ hE] <;> rfl

theorem baseline_identity_row (y : Y) :
    (model false).inducedKernel y = Measure.dirac y := by
  rw [actual_induced_row]
  rcases y with ⟨b,u⟩
  cases u
  rfl

inductive Component | joint

def family : InterventionFamily (model false) Component where
  targetOf | .joint => .jointStrategic
  admissible | .joint, r => r = (model true).generator

def intervention : AdmissibleStrategicIntervention family where
  intervention := ⟨.joint, (model true).generator⟩
  accepted := rfl
  strategic := InterventionTarget.isStrategic_jointStrategic

theorem actual_treatment_model : intervention.intervention.apply = model true := rfl

theorem actual_world_preserved :
    intervention.intervention.apply.world = (model false).world := intervention.world_eq

def compression : TypeRespectingStateCompression Bool Unit Bool Unit :=
  PermanssonResearch.Quotient.DiscountedCanonicalWitnessExamples.SourceBoundExactWitness.identityStateCompression Bool Unit

theorem compression_state_id : compression.stateMap = (id : Y → Y) := by
  funext y
  rcases y with ⟨b,u⟩
  rfl

theorem compression_path_id : compression.pathMap = (id : (ℕ → Y) → (ℕ → Y)) := by
  funext w n
  change compression.stateMap (w n) = w n
  rw [compression_state_id] <;> rfl

theorem actual_same_rows (t : Bool) :
    KernelIntertwines compression (model t).inducedKernel (model t).inducedKernel := by
  unfold KernelIntertwines
  apply Kernel.ext
  intro y
  rw [Kernel.map_apply _ compression.stateMap_measurable, Kernel.comap_apply,
    compression_state_id, Measure.map_id] <;> rfl

def rowWitness (t : Bool) :
    PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure.PointWitness
      compression (model t) (model t) :=
  PermanssonResearch.Quotient.DiscountedCanonicalWitnessExamples.SourceBoundExactWitness.exactKernelPointWitness
    compression (model t) (model t) (actual_same_rows t)

/-- All weights are literal exact rationals, not desired output values. -/
def twoMass (p0 p1 : ℚ) : Measure Y :=
  ENNReal.ofReal (p0 : ℝ) • Measure.dirac (keyState false) +
    ENNReal.ofReal (p1 : ℝ) • Measure.dirac (keyState true)

theorem twoMass_atom (p0 p1 : ℚ) (b : Bool) :
    twoMass p0 p1 {keyState b} = ENNReal.ofReal ((if b then p1 else p0 : ℚ) : ℝ) := by
  cases b <;> simp [twoMass, keyState, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']

theorem twoMass_total (p0 p1 : ℚ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) :
    twoMass p0 p1 Set.univ = ENNReal.ofReal ((p0+p1 : ℚ) : ℝ) := by
  have hr0 : 0 ≤ (p0 : ℝ) := by exact_mod_cast h0
  have hr1 : 0 ≤ (p1 : ℝ) := by exact_mod_cast h1
  simp only [twoMass, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hr0 hr1]
  push_cast <;> rfl

def probLaw (p : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) : ProbabilityMeasure Y :=
  ⟨twoMass (1-p) p, ⟨by
    rw [twoMass_total _ _ (sub_nonneg.mpr hp.2) hp.1]
    simp⟩⟩

def fineRate (i : Bool) : ℚ := if i then 1/2 else 0
def coarseRate (i : Bool) : ℚ := if i then 2/5 else 1/10

def fineLaw (i : Bool) : ProbabilityMeasure Y :=
  probLaw (fineRate i) (by cases i <;> norm_num [fineRate])
def coarseLaw (i : Bool) : ProbabilityMeasure Y :=
  probLaw (coarseRate i) (by cases i <;> norm_num [coarseRate])

def commonFalse (i : Bool) : ℚ := if i then 1/2 else 9/10
def commonTrue (i : Bool) : ℚ := if i then 2/5 else 0
def common (i : Bool) : Measure Y := twoMass (commonFalse i) (commonTrue i)

theorem common_mass (i : Bool) : common i Set.univ = ENNReal.ofReal (9/10 : ℝ) := by
  rw [common, twoMass_total _ _ (by cases i <;> norm_num [commonFalse])
    (by cases i <;> norm_num [commonTrue])]
  cases i <;> norm_num [commonFalse, commonTrue]

theorem common_fine (i : Bool) : common i ≤ (fineLaw i).toMeasure := by
  apply PermanssonResearch.Quotient.Q05ActualOriginalMarginAdapter.finiteMeasureLeOfAtoms
  intro z
  rcases z with ⟨b,u⟩
  cases u
  change twoMass (commonFalse i) (commonTrue i) {keyState b} ≤
    twoMass (1-fineRate i) (fineRate i) {keyState b}
  rw [twoMass_atom, twoMass_atom]
  apply ENNReal.ofReal_le_ofReal
  cases i <;> cases b <;> norm_num [commonFalse, commonTrue, fineRate]

theorem common_coarse (i : Bool) : common i ≤ (coarseLaw i).toMeasure := by
  apply PermanssonResearch.Quotient.Q05ActualOriginalMarginAdapter.finiteMeasureLeOfAtoms
  intro z
  rcases z with ⟨b,u⟩
  cases u
  change twoMass (commonFalse i) (commonTrue i) {keyState b} ≤
    twoMass (1-coarseRate i) (coarseRate i) {keyState b}
  rw [twoMass_atom, twoMass_atom]
  apply ENNReal.ofReal_le_ofReal
  cases i <;> cases b <;> norm_num [commonFalse, commonTrue, coarseRate]

theorem common_projected (i : Bool) :
    (common i).map compression.stateMap ≤ (coarseLaw i).toMeasure := by
  rw [compression_state_id, Measure.map_id]
  exact common_coarse i

theorem fine_atom (i b : Bool) :
    (fineLaw i).toMeasure {keyState b} =
      ENNReal.ofReal ((if b then fineRate i else 1-fineRate i : ℚ) : ℝ) :=
  twoMass_atom _ _ b

theorem coarse_atom (i b : Bool) :
    (coarseLaw i).toMeasure {keyState b} =
      ENNReal.ofReal ((if b then coarseRate i else 1-coarseRate i : ℚ) : ℝ) :=
  twoMass_atom _ _ b

theorem genuine_initial_mismatch :
    (fineLaw false).toMeasure ≠ (coarseLaw false).toMeasure := by
  intro h
  have he := congrArg (fun μ : Measure Y => μ {keyState true}) h
  rw [fine_atom, coarse_atom] at he
  have hh := congrArg ENNReal.toReal he
  norm_num [fineRate, coarseRate, ENNReal.toReal_ofReal] at hh

theorem common_not_probability : ¬ IsProbabilityMeasure (common false) := by
  intro h
  letI := h
  have he := measure_univ (μ := common false)
  rw [common_mass] at he
  have hh := congrArg ENNReal.toReal he
  norm_num [ENNReal.toReal_ofReal] at hh

def witness (t i : Bool) :
    InitialWitness compression (model t) (model t) (fineLaw i).toMeasure (coarseLaw i).toMeasure where
  rows := rowWitness t
  common := common i
  fine_domination := common_fine i
  coarse_domination := common_projected i
  epsilon := 1/10
  epsilon_nonneg := by norm_num
  epsilon_le_one := by norm_num
  initial_mass := by rw [common_mass] <;> norm_num

def zeroWitness (t i : Bool) :
    InitialWitness compression (model t) (model t) (fineLaw i).toMeasure (coarseLaw i).toMeasure where
  rows := rowWitness t
  common := 0
  fine_domination := bot_le
  coarse_domination := by
    rw [Measure.map_zero]
    exact bot_le
  epsilon := 1
  epsilon_nonneg := zero_le_one
  epsilon_le_one := le_rfl
  initial_mass := by simp

theorem witness_budget (t i : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    initialBudget β (witness t i).epsilon (witness t i).rows.eta = 1/10 := by
  change initialBudget β (1/10) (fun _ => 0) = _
  exact initialBudget_zero_rows hβ0 hβ1

theorem zero_witness_budget (t i : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    initialBudget β (zeroWitness t i).epsilon (zeroWitness t i).rows.eta = 1 := by
  change initialBudget β 1 (fun _ => 0) = _
  exact initialBudget_zero_common _ hβ0 hβ1

theorem actual_initial_marginals (t i : Bool) :
    (((model t).pathLaw (fineLaw i).toMeasure).map compression.pathMap).map (fun w => w 0) =
      (fineLaw i).toMeasure ∧
    ((model t).pathLaw (coarseLaw i).toMeasure).map (fun w => w 0) =
      (coarseLaw i).toMeasure := by
  constructor
  · rw [canonical_projected_marginal, compression_state_id, Measure.map_id] <;> rfl
  · rw [canonical_nth_marginal_eq_evolution] <;> rfl

theorem actual_time_zero_tv (i : Bool) :
    PermanssonLean.ProbabilitySupport.eventTotalVariation
      ((((model false).pathLaw (fineLaw i).toMeasure).map compression.pathMap).map (fun w => w 0))
      (((model false).pathLaw (coarseLaw i).toMeasure).map (fun w => w 0)) = 1/10 := by
  let W := witness false i
  letI : IsFiniteKernel W.rows.R := W.rows.R_finite
  have hu := canonical_initial_mismatch_marginal_tv compression (model false) (model false)
    (fineLaw i).toMeasure W.common (coarseLaw i).toMeasure W.rows.R
    W.fine_domination W.coarse_domination W.rows.R_sub W.rows.R_projected
    W.rows.eta W.rows.eta_le_one W.rows.retention W.epsilon_le_one W.initial_mass 0
  rw [(actual_initial_marginals false i).1, (actual_initial_marginals false i).2] at hu ⊢
  apply le_antisymm
  · change PermanssonLean.ProbabilitySupport.eventTotalVariation
      (fineLaw i).toMeasure (coarseLaw i).toMeasure ≤
      1-(1-(1/10:ℝ))*retained (fun _ => 0) 0 at hu
    norm_num [retained] at hu
    exact hu
  · have hl := PermanssonLean.ProbabilitySupport.abs_measureReal_sub_le_eventTotalVariation
      (fineLaw i).toMeasure (coarseLaw i).toMeasure (measurableSet_singleton (keyState true))
    simp only [Measure.real, fine_atom, coarse_atom] at hl
    cases i <;> norm_num [fineRate, coarseRate, ENNReal.toReal_ofReal] at hl ⊢ <;> exact hl

/-- State score at one chosen coordinate. The single-term proof deliberately
retains n=0 when k=0, and includes the normalized discount weight. -/
def scoreAt (k n : ℕ) (y : Y) : ℝ :=
  if n = k then if y.1 then 1 else 0 else 0

theorem scoreAt_measurable (k n : ℕ) : Measurable (scoreAt k n) := Measurable.of_discrete

theorem scoreAt_bounds (k n : ℕ) (y : Y) :
    0 ≤ scoreAt k n y ∧ scoreAt k n y ≤ 1 := by
  unfold scoreAt
  split_ifs <;> norm_num

theorem single_score_value (P : Measure (ℕ → Y)) (k : ℕ) (β : ℝ) :
    (∫ w, summablePathScore (fun n => (1-β)*β^n)
      (fun n w => scoreAt k n (w n)) w ∂P) =
      ((1-β)*β^k)*((P.map (fun w => w k)).real {keyState true}) := by
  classical
  have hfun : (fun w : ℕ → Y =>
      summablePathScore (fun n => (1-β)*β^n) (fun n w => scoreAt k n (w n)) w) =
      (fun w => ((1-β)*β^k) *
        (((fun v : ℕ → Y => v k) ⁻¹' {keyState true}).indicator (fun _ => (1:ℝ)) w)) := by
    funext w
    unfold summablePathScore
    rw [tsum_eq_single k]
    · rcases hw : w k with ⟨b,u⟩
      cases u
      cases b <;> simp [scoreAt, keyState, hw, Set.indicator]
    · intro n hn
      simp [scoreAt, hn]
  have heval : Measurable (fun w : ℕ → Y => w k) :=
    measurable_pi_apply k
  have hmap :
      (P.map (fun w : ℕ → Y => w k)) {keyState true} =
        P ((fun w : ℕ → Y => w k) ⁻¹' {keyState true}) :=
    Measure.map_apply heval (measurableSet_singleton (keyState true))
  rw [hfun, integral_const_mul, integral_indicator_const (1:ℝ)
    ((measurableSet_singleton (keyState true)).preimage heval)]
  simp only [Measure.real, smul_eq_mul, mul_one, hmap]

theorem actual_time_zero_score :
    |fineValue compression (model false) (fineLaw false) 0 (scoreAt 0) -
      coarseValue (model false) (coarseLaw false) 0 (scoreAt 0)| = 1/10 := by
  unfold fineValue coarseValue
  rw [single_score_value, single_score_value, (actual_initial_marginals false false).1,
    (actual_initial_marginals false false).2]
  simp only [Measure.real, fine_atom, coarse_atom]
  norm_num [fineRate, coarseRate, ENNReal.toReal_ofReal]

theorem actual_discounted_bound (t i k : Bool) :
    |fineValue compression (model t) (fineLaw i) (1/2) (scoreAt (if k then 1 else 0)) -
      coarseValue (model t) (coarseLaw i) (1/2) (scoreAt (if k then 1 else 0))| ≤ 1/10 := by
  have h := initial_witness_output compression (model t) (model t)
    (fineLaw i).toMeasure (coarseLaw i).toMeasure (witness t i)
    (scoreAt (if k then 1 else 0)) (scoreAt_measurable _)
    (fun n y => (scoreAt_bounds _ n y).1) (fun n y => (scoreAt_bounds _ n y).2)
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  rw [witness_budget t i (by norm_num) (by norm_num)] at h
  exact h

theorem actual_zero_common_bound (t i : Bool) :
    |fineValue compression (model t) (fineLaw i) (1/2) (scoreAt 1) -
      coarseValue (model t) (coarseLaw i) (1/2) (scoreAt 1)| ≤ 1 := by
  have h := initial_witness_output compression (model t) (model t)
    (fineLaw i).toMeasure (coarseLaw i).toMeasure (zeroWitness t i)
    (scoreAt 1) (scoreAt_measurable 1)
    (fun n y => (scoreAt_bounds 1 n y).1) (fun n y => (scoreAt_bounds 1 n y).2)
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  rw [zero_witness_budget t i (by norm_num) (by norm_num)] at h
  exact h

theorem actual_zero_discount_bound :
    |fineValue compression (model false) (fineLaw false) 0 (scoreAt 0) -
      coarseValue (model false) (coarseLaw false) 0 (scoreAt 0)| ≤ 1/10 := by
  have h := initial_witness_output compression (model false) (model false)
    (fineLaw false).toMeasure (coarseLaw false).toMeasure (witness false false)
    (scoreAt 0) (scoreAt_measurable 0)
    (fun n y => (scoreAt_bounds 0 n y).1) (fun n y => (scoreAt_bounds 0 n y).2)
    (by norm_num : 0 ≤ (0:ℝ)) (by norm_num : (0:ℝ) < 1)
  rw [initialBudget_zero_discount] at h
  exact h

def comparison : LawComparisonFamily Bool Y Y where
  members := Set.univ
  nonempty := ⟨false, Set.mem_univ _⟩
  fine := fineLaw
  coarse := coarseLaw

theorem full_comparison_members :
    false ∈ comparison.members ∧ true ∈ comparison.members := by
  simp [comparison]

/-- Independently bound both actual baseline and admitted intervention over
the entire two-member law family; same initial law within each arm pair. -/
theorem actual_full_law_family_bound :
    |lawMargin comparison.members
      (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1))
      (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) -
     lawMargin comparison.members
      (fun i => coarseValue (model false) (comparison.coarse i) (1/2) (scoreAt 1))
      (fun i => coarseValue intervention.intervention.apply (comparison.coarse i) (1/2) (scoreAt 1))| ≤
      (1/10:ℝ)+(1/10:ℝ) := by
  let W0 : ∀ i ∈ comparison.members,
      InitialWitness compression (model false) (model false)
        (comparison.fine i).toMeasure (comparison.coarse i).toMeasure :=
    fun i _ => witness false i
  let WJ : ∀ i ∈ comparison.members,
      InitialWitness compression intervention.intervention.apply intervention.intervention.apply
        (comparison.fine i).toMeasure (comparison.coarse i).toMeasure :=
    fun i _ => witness true i
  have h0 : ∀ i (hi : i ∈ comparison.members),
      initialBudget (1/2) (W0 i hi).epsilon (W0 i hi).rows.eta ≤ 1/10 := by
    intro i hi
    exact le_of_eq (witness_budget false i (by norm_num) (by norm_num))
  have hJ : ∀ i (hi : i ∈ comparison.members),
      initialBudget (1/2) (WJ i hi).epsilon (WJ i hi).rows.eta ≤ 1/10 := by
    intro i hi
    change initialBudget (1/2) (1/10) (fun _ => 0) ≤ _
    exact le_of_eq (initialBudget_zero_rows (by norm_num) (by norm_num))
  exact actual_canonical_law_family_margin compression intervention intervention comparison
    W0 WJ (1/2) (scoreAt 1) (scoreAt_measurable 1)
    (fun n y => (scoreAt_bounds 1 n y).1) (fun n y => (scoreAt_bounds 1 n y).2)
    (by norm_num) (by norm_num) (1/10) (1/10) h0 hJ

theorem reference_budget :
    initialBudget (9/10) (1/10) (fun _ => 1/50) = 14/59 := by
  rw [initialBudget_constant (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def varyingEta (n : ℕ) : ℝ := if n = 0 then 1/10 else 1/5

theorem variable_retained_two : (1-(1/10:ℝ))*retained varyingEta 2 = 81/125 := by
  norm_num [retained, Finset.prod_range_succ, varyingEta]

/-- A genuinely time-varying lower envelope on the unchanged exact rows.
No claim is made that the stationary kernel itself varies with time. -/
def varyingRows (t : Bool) :
    PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure.PointWitness
      compression (model t) (model t) :=
  { rowWitness t with
    eta := varyingEta
    eta_nonneg := by intro n; by_cases h : n = 0 <;> norm_num [varyingEta, h]
    eta_le_one := by intro n; by_cases h : n = 0 <;> norm_num [varyingEta, h]
    retention := by
      intro n y
      have hh := (rowWitness t).retention 0 y
      have hη : 0 ≤ varyingEta n := by by_cases h : n = 0 <;> norm_num [varyingEta, h]
      change ENNReal.ofReal (1-(0:ℝ)) ≤ (rowWitness t).R y Set.univ at hh
      exact (ENNReal.ofReal_le_ofReal (by linarith : 1-varyingEta n ≤ 1-(0:ℝ))).trans hh }

def varyingWitness (t i : Bool) :
    InitialWitness compression (model t) (model t) (fineLaw i).toMeasure (coarseLaw i).toMeasure :=
  { witness t i with rows := varyingRows t }

theorem actual_variable_envelope (t i : Bool) :
    PermanssonLean.ProbabilitySupport.eventTotalVariation
      ((((model t).pathLaw (fineLaw i).toMeasure).map compression.pathMap).map (fun w => w 2))
      (((model t).pathLaw (coarseLaw i).toMeasure).map (fun w => w 2)) ≤ 44/125 := by
  let W := varyingWitness t i
  letI : IsFiniteKernel W.rows.R := W.rows.R_finite
  have h := canonical_initial_mismatch_marginal_tv compression (model t) (model t)
    (fineLaw i).toMeasure W.common (coarseLaw i).toMeasure W.rows.R
    W.fine_domination W.coarse_domination W.rows.R_sub W.rows.R_projected
    W.rows.eta W.rows.eta_le_one W.rows.retention W.epsilon_le_one W.initial_mass 2
  change PermanssonLean.ProbabilitySupport.eventTotalVariation
    ((((model t).pathLaw (fineLaw i).toMeasure).map compression.pathMap).map (fun w => w 2))
    (((model t).pathLaw (coarseLaw i).toMeasure).map (fun w => w 2)) ≤
    1-(1-(1/10:ℝ))*retained varyingEta 2 at h
  rw [variable_retained_two] at h
  norm_num at h ⊢
  exact h

theorem beta_zero_budget : initialBudget 0 (1/10) varyingEta = 1/10 :=
  initialBudget_zero_discount _ _

theorem no_zero_initial_budget :
    initialBudget 0 (1/10) varyingEta ≠ 0 := by
  rw [beta_zero_budget]
  norm_num

theorem no_wrong_reference_budget :
    initialBudget (9/10) (1/10) (fun _ => 1/50) ≠ 13/59 := by
  rw [reference_budget]
  norm_num

theorem no_wrong_chronology_product :
    (1-(1/10:ℝ))*retained varyingEta 2 ≠ (1-(1/10:ℝ))*(1-(1/5:ℝ))^2 := by
  rw [variable_retained_two]
  norm_num

theorem no_invalid_discount : ¬ (1:ℝ) < 1 := lt_irrefl _

theorem mixed_not_original_dirac :
    (coarseLaw false).toMeasure ≠ Measure.dirac (keyState false) := by
  intro h
  have he := congrArg (fun μ : Measure Y => μ {keyState true}) h
  rw [coarse_atom, Measure.dirac_apply' _ (measurableSet_singleton _)] at he
  have hh := congrArg ENNReal.toReal he
  norm_num [coarseRate, keyState, Set.indicator, ENNReal.toReal_ofReal] at hh

theorem malformed_fine_domination :
    ¬ (Measure.dirac (keyState true) : Measure Y) ≤ (fineLaw false).toMeasure := by
  intro h
  have he := Measure.le_iff.mp h {keyState true} (measurableSet_singleton _)
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), fine_atom] at he
  norm_num [fineRate, Set.indicator] at he

theorem malformed_projected_domination :
    ¬ (Measure.dirac (keyState true) : Measure Y).map compression.stateMap ≤ (coarseLaw false).toMeasure := by
  rw [compression_state_id, Measure.map_id]
  intro h
  have he := Measure.le_iff.mp h {keyState true} (measurableSet_singleton _)
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), coarse_atom] at he
  have ht : ENNReal.ofReal (coarseRate false : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have he' : (1:ℝ≥0∞) ≤ ENNReal.ofReal (coarseRate false : ℝ) := by
    simpa [Set.indicator] using he
  have hh := ENNReal.toReal_mono ht he'
  norm_num [coarseRate, ENNReal.toReal_ofReal] at hh

/-- Exact finite reference, with a separate actual canonical identification
below. At beta=1/2 the weight of the score at n=1 is exactly 1/4. -/
def literalBaseline (p : ℚ) : ℝ := (p : ℝ)/4
def literalTreatment (p : ℚ) : ℝ := (1-(p : ℝ))/4

theorem lawMargin_bool (f g : Bool → ℝ) :
    lawMargin (Set.univ : Set Bool) f g = min (lawEffect f g false) (lawEffect f g true) := by
  apply le_antisymm
  · exact le_min (law_margin_le_member _ f g (Set.mem_univ false))
      (law_margin_le_member _ f g (Set.mem_univ true))
  · unfold lawMargin
    apply le_csInf
    · exact ⟨lawEffect f g false, ⟨false, Set.mem_univ _, rfl⟩⟩
    · rintro r ⟨i, _, rfl⟩
      cases i
      · exact min_le_left _ _
      · exact min_le_right _ _

theorem literal_full_fine_margin :
    lawMargin comparison.members (literalBaseline ∘ fineRate) (literalTreatment ∘ fineRate) = 0 := by
  change lawMargin Set.univ _ _ = _
  rw [lawMargin_bool]
  norm_num [lawEffect, Real.dist_eq, literalBaseline, literalTreatment, fineRate, Function.comp_def]

theorem literal_full_coarse_margin :
    lawMargin comparison.members (literalBaseline ∘ coarseRate) (literalTreatment ∘ coarseRate) = 1/20 := by
  change lawMargin Set.univ _ _ = _
  rw [lawMargin_bool]
  norm_num [lawEffect, Real.dist_eq, literalBaseline, literalTreatment, coarseRate, Function.comp_def]

theorem literal_adverse_start_matters :
    lawMargin comparison.members (literalBaseline ∘ fineRate) (literalTreatment ∘ fineRate) ≠
      lawEffect (literalBaseline ∘ fineRate) (literalTreatment ∘ fineRate) false := by
  rw [literal_full_fine_margin]
  norm_num [lawEffect, Real.dist_eq, literalBaseline, literalTreatment, fineRate, Function.comp_def]

theorem literal_omitted_baseline_budget_fails :
    ¬ |lawMargin comparison.members (literalBaseline ∘ fineRate) (literalTreatment ∘ fineRate) -
        lawMargin comparison.members (literalBaseline ∘ coarseRate) (literalTreatment ∘ coarseRate)| ≤ (1/40:ℝ) := by
  rw [literal_full_fine_margin, literal_full_coarse_margin]
  norm_num

/-- Actual one-step canonical probability, computed from the induced
kernel rows, not supplied by the reference values. -/
theorem actual_one_atom (t : Bool) (P : ProbabilityMeasure Y) :
    ((model t).pathLaw P.toMeasure).map (fun w => w 1) {keyState true} =
      P.toMeasure {keyState (!t)} := by
  letI : IsMarkovKernel (model t).inducedKernel :=
    StrategicWorldModel.inducedKernel_isMarkov (model t)
  rw [canonical_nth_marginal_eq_evolution]
  change ((P.toMeasure ⊗ₘ (model t).inducedKernel).map Prod.snd) {keyState true} = _
  rw [Measure.map_apply measurable_snd (measurableSet_singleton (keyState true)),
    Measure.compProd_apply ((measurableSet_singleton (keyState true)).preimage measurable_snd)]
  change (∫⁻ y, (model t).inducedKernel y {keyState true} ∂P.toMeasure) = _
  classical
  have he : (fun y : Y => (model t).inducedKernel y {keyState true}) =
      ({keyState (!t)} : Set Y).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext y
    rcases y with ⟨b,u⟩
    cases u
    cases t <;> cases b <;>
      simp [actual_induced_row, step, nextBit, keyState, Measure.dirac_apply', Set.indicator]
  rw [he, lintegral_indicator_const (measurableSet_singleton (keyState (!t)))] <;> simp

theorem actual_fine_one_value (t i : Bool) :
    fineValue compression (model t) (fineLaw i) (1/2) (scoreAt 1) =
      if t then literalTreatment (fineRate i) else literalBaseline (fineRate i) := by
  unfold fineValue
  rw [compression_path_id, Measure.map_id, single_score_value]
  simp only [Measure.real, actual_one_atom, fine_atom]
  cases t <;> cases i <;>
    norm_num [fineRate, literalTreatment, literalBaseline, ENNReal.toReal_ofReal]

theorem actual_coarse_one_value (t i : Bool) :
    coarseValue (model t) (coarseLaw i) (1/2) (scoreAt 1) =
      if t then literalTreatment (coarseRate i) else literalBaseline (coarseRate i) := by
  unfold coarseValue
  rw [single_score_value]
  simp only [Measure.real, actual_one_atom, coarse_atom]
  cases t <;> cases i <;>
    norm_num [coarseRate, literalTreatment, literalBaseline, ENNReal.toReal_ofReal]

theorem actual_full_fine_margin :
    lawMargin comparison.members
      (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1))
      (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) = 0 := by
  change lawMargin comparison.members
    (fun i => fineValue compression (model false) (fineLaw i) (1/2) (scoreAt 1))
    (fun i => fineValue compression (model true) (fineLaw i) (1/2) (scoreAt 1)) = _
  have h0 : (fun i => fineValue compression (model false) (fineLaw i) (1/2) (scoreAt 1)) =
      literalBaseline ∘ fineRate := by
    funext i
    exact actual_fine_one_value false i
  have hJ : (fun i => fineValue compression (model true) (fineLaw i) (1/2) (scoreAt 1)) =
      literalTreatment ∘ fineRate := by
    funext i
    exact actual_fine_one_value true i
  rw [h0, hJ]
  exact literal_full_fine_margin

theorem actual_full_coarse_margin :
    lawMargin comparison.members
      (fun i => coarseValue (model false) (comparison.coarse i) (1/2) (scoreAt 1))
      (fun i => coarseValue intervention.intervention.apply (comparison.coarse i) (1/2) (scoreAt 1)) = 1/20 := by
  change lawMargin comparison.members
    (fun i => coarseValue (model false) (coarseLaw i) (1/2) (scoreAt 1))
    (fun i => coarseValue (model true) (coarseLaw i) (1/2) (scoreAt 1)) = _
  have h0 : (fun i => coarseValue (model false) (coarseLaw i) (1/2) (scoreAt 1)) =
      literalBaseline ∘ coarseRate := by
    funext i
    exact actual_coarse_one_value false i
  have hJ : (fun i => coarseValue (model true) (coarseLaw i) (1/2) (scoreAt 1)) =
      literalTreatment ∘ coarseRate := by
    funext i
    exact actual_coarse_one_value true i
  rw [h0, hJ]
  exact literal_full_coarse_margin

theorem actual_separate_arm_errors (t i : Bool) :
    |fineValue compression (model t) (fineLaw i) (1/2) (scoreAt 1) -
      coarseValue (model t) (coarseLaw i) (1/2) (scoreAt 1)| = 1/40 := by
  rw [actual_fine_one_value, actual_coarse_one_value]
  cases t <;> cases i <;>
    norm_num [fineRate, coarseRate, literalBaseline, literalTreatment]

theorem actual_adverse_start_matters :
    lawMargin comparison.members
      (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1))
      (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) ≠
    lawEffect
      (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1))
      (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) false := by
  rw [actual_full_fine_margin]
  change (0:ℝ) ≠ dist (fineValue compression (model false) (fineLaw false) (1/2) (scoreAt 1))
    (fineValue compression (model true) (fineLaw false) (1/2) (scoreAt 1))
  rw [actual_fine_one_value, actual_fine_one_value]
  norm_num [Real.dist_eq, literalBaseline, literalTreatment, fineRate]

theorem actual_margin_requires_both_budgets :
    ¬ |lawMargin comparison.members
      (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1))
      (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) -
     lawMargin comparison.members
      (fun i => coarseValue (model false) (comparison.coarse i) (1/2) (scoreAt 1))
      (fun i => coarseValue intervention.intervention.apply (comparison.coarse i) (1/2) (scoreAt 1))| ≤
      (1/40:ℝ) := by
  rw [actual_full_fine_margin, actual_full_coarse_margin]
  norm_num

/- Distinct, original nonidentity projection and literal full B1 bridge.
Reuse the Q05 verified atom domination, not a new unproved kernel premise. -/
namespace OriginalProjection
open PermanssonResearch.Quotient.Q05ActualOriginalMarginWitnessFixture
open PermanssonResearch.Quotient.Q05ActualOriginalMarginAdapter
open PermanssonResearch.Quotient.Q05ActualAtomClosure
open PermanssonResearch.Quotient.DiscountedOriginalMargin
open PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure

local notation "Q" => PermanssonResearch.Quotient.Q05ActualOriginalMarginWitnessFixture.compression

/-- Noninjective actual projection and genuine initial-law mismatch.
The older Q05 common subkernel is kept literally unchanged. -/
def liftFine (y : Y) : FineState := (false,y.1)
def liftCoarse (y : Y) : CoarseState := ((),y.1)

def mixedFine : ProbabilityMeasure FineState := (fineLaw false).map liftFine
def mixedCoarse : ProbabilityMeasure CoarseState := (coarseLaw false).map liftCoarse
def mixedCommon : Measure FineState := (common false).map liftFine

theorem mixed_common_mass : mixedCommon Set.univ = ENNReal.ofReal (9/10:ℝ) := by
  rw [mixedCommon, Measure.map_apply (measurable_of_finite liftFine) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  exact common_mass false

theorem mixed_fine_domination : mixedCommon ≤ mixedFine.toMeasure := by
  change (common false).map liftFine ≤ ((fineLaw false).toMeasure).map liftFine
  exact Measure.map_mono (common_fine false) (measurable_of_finite liftFine)

theorem mixed_coarse_domination : mixedCommon.map (_root_.PermanssonResearch.Quotient.Q05ActualOriginalMarginWitnessFixture.compression).stateMap ≤ mixedCoarse.toMeasure := by
  change ((common false).map liftFine).map (_root_.PermanssonResearch.Quotient.Q05ActualOriginalMarginWitnessFixture.compression).stateMap ≤ ((coarseLaw false).toMeasure).map liftCoarse
  rw [Measure.map_map (_root_.PermanssonResearch.Quotient.Q05ActualOriginalMarginWitnessFixture.compression).stateMap_measurable (measurable_of_finite liftFine)]
  have he : (_root_.PermanssonResearch.Quotient.Q05ActualOriginalMarginWitnessFixture.compression).stateMap ∘ liftFine = liftCoarse := by funext y; rfl
  rw [he]
  exact Measure.map_mono (common_coarse false) (measurable_of_finite liftCoarse)

def mixedWitness (t : Bool) :
    InitialWitness Q (fineModel t) (coarseModel t) mixedFine.toMeasure mixedCoarse.toMeasure where
  rows := original_point_witness t
  common := mixedCommon
  fine_domination := mixed_fine_domination
  coarse_domination := mixed_coarse_domination
  epsilon := 1/10
  epsilon_nonneg := by norm_num
  epsilon_le_one := by norm_num
  initial_mass := by rw [mixed_common_mass] <;> norm_num

theorem actual_nonidentity_mixed_bound (t : Bool) :
    |fineValue Q (fineModel t) mixedFine (1/3) observedWorldScore -
      coarseValue (coarseModel t) mixedCoarse (1/3) observedWorldScore| ≤ 5/41 := by
  have h := initial_witness_constant_output Q (fineModel t) (coarseModel t)
    mixedFine.toMeasure mixedCoarse.toMeasure (mixedWitness t) (1/20) (by rfl)
    observedWorldScore observedWorldScore_measurable
    (fun n z => (observedWorldScore_bounded n z).1)
    (fun n z => (observedWorldScore_bounded n z).2)
    (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num : (1/3:ℝ) < 1)
  change |fineValue Q (fineModel t) mixedFine (1/3) observedWorldScore -
    coarseValue (coarseModel t) mixedCoarse (1/3) observedWorldScore| ≤
    1-(1-(1/10:ℝ))*(1-1/3)/(1-(1/3)*(1-1/20)) at h
  norm_num at h ⊢
  exact h

theorem original_projection_dirac_margin :
    |constitutiveMargin (fineModel false) fineSpec fineFamily
      (projectedDiscountedProperty Q (1/3:ℝ) observedWorldScore) fineComparisonSet fineJ -
      constitutiveMargin (coarseModel false) coarseSpec coarseFamily
        (discountedWholePathProperty (1/3:ℝ) observedWorldScore) coarseComparisonSet coarseJ| ≤
      (1/41:ℝ)+(1/41:ℝ) := by
  let W0 : ∀ y ∈ fineComparisonSet.states,
      PointWitness Q (fineModel false) (coarseModel false) := fun _ _ => original_point_witness false
  let WJ : ∀ y ∈ fineComparisonSet.states,
      PointWitness Q fineJ.intervention.apply coarseJ.intervention.apply := fun _ _ => by
    rw [fineJ_is_treated_source, coarseJ_is_treated_source]
    exact original_point_witness true
  apply actual_canonical_initial_margin_dirac_specialization Q fineSpec coarseSpec
    fineFamily coarseFamily fineComparisonSet coarseComparisonSet entire_original_comparison_domain
    fineJ coarseJ W0 WJ (1/3:ℝ) observedWorldScore observedWorldScore_measurable
    (fun n z => (observedWorldScore_bounded n z).1)
    (fun n z => (observedWorldScore_bounded n z).2)
    (by norm_num) (by norm_num) (1/41) (1/41)
  · intro y hy
    change (∑' n : ℕ, (1-(1/3:ℝ))*(1/3:ℝ)^n*(1-retained commonEta n)) ≤ 1/41
    exact le_of_eq commonEta_discounted_budget
  · intro y hy
    change (∑' n : ℕ, (1-(1/3:ℝ))*(1/3:ℝ)^n*(1-retained commonEta n)) ≤ 1/41
    exact le_of_eq commonEta_discounted_budget

end OriginalProjection
end
end PermanssonResearch.Quotient.DiscountedInitialMismatchFixture
