module
public import Agafonov.Algthermo.ParityReverseIntegral
public import Agafonov.FiniteMarkovPath
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Parity cylinder measures

A parity emission records a change between successive hidden states.
Finite Markov trajectories realize the two pure-phase output laws.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal Matrix

noncomputable section

abbrev ParityLikelihoodTape := ℕ → Fin 2
abbrev ParityLikelihoodWord := List (Fin 2)

/-- Stationary hidden-state probabilities. -/
def parityLikelihoodStationary (p q : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then q / (p + q) else p / (p + q)

def parityLikelihoodInitial (i : Fin 2) (j : Fin 2) : ℝ :=
  if j = i then 1 else 0

def parityLikelihoodWordMass (p q : ℝ) (w : ParityLikelihoodWord) : ℝ :=
  emissionMass (parityEmissions p q) (parityLikelihoodStationary p q) w

def ParityLikelihoodCylinderLaw
    (p q : ℝ) (μ : Measure ParityLikelihoodTape) : Prop :=
  ∀ w, cylinderProbability μ w = parityLikelihoodWordMass p q w

def ParityLikelihoodPhaseLaw
    (p q : ℝ) (i : Fin 2) (ν : Measure ParityLikelihoodTape) : Prop :=
  ∀ w, cylinderProbability ν w = parityWeight p q i w

/-- Zero for a stay and one for a flip. -/
def parityLikelihoodEmission (z : ParityLikelihoodTape) : ParityLikelihoodTape :=
  fun n => if z n = z (n+1) then 0 else 1

/-- The hidden history determined by an emitted word and initial state.
The last coordinate is the phase after the final emission. -/
def parityLikelihoodHistory (i : Fin 2) (w : ParityLikelihoodWord) :
    Fin (w.length+1) → Fin 2 :=
  fun k => parityState i (w.take k.val)

/-- Map the finite Markov trajectory law to its emissions. -/
def parityLikelihoodOutputMeasure
    (p q : ℝ) (hP : phaseTransition p q ∈ Matrix.rowStochastic ℝ (Fin 2))
    (α : Fin 2 → ℝ) (hα : α ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin 2)) :
    Measure ParityLikelihoodTape :=
  Measure.map parityLikelihoodEmission
    (markovPathMeasure (phaseTransition p q) hP α hα)

def parityLikelihoodMixture (p q : ℝ)
    (νA νB : Measure ParityLikelihoodTape) : Measure ParityLikelihoodTape :=
  ENNReal.ofReal (q/(p+q)) • νA + ENNReal.ofReal (p/(p+q)) • νB

theorem parityLikelihood_stationary_weights
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 < q/(p+q) ∧ 0 < p/(p+q) ∧
    q/(p+q) + p/(p+q) = 1 ∧
    q/(p+q)*p = p/(p+q)*q := by
  have hs : 0 < p+q := add_pos hp.1 hq.1
  refine ⟨div_pos hq.1 hs, div_pos hp.1 hs, ?_, ?_⟩
  · rw [← add_div, add_comm q p, div_self hs.ne']
  · field_simp [hs.ne']

theorem parityLikelihood_transition_stochastic
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    phaseTransition p q ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [phaseTransition] <;>
      linarith only [hp.1, hp.2, hq.1, hq.2]
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [phaseTransition]

theorem parityLikelihood_initial_simplex (i : Fin 2) :
    parityLikelihoodInitial i ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin 2) := by
  constructor
  · intro j
    unfold parityLikelihoodInitial
    split <;> norm_num
  · rw [Fin.sum_univ_two]
    fin_cases i <;> simp [parityLikelihoodInitial]

-- parity_weight_pos in ParityPhase is private.
theorem parityLikelihood_weight_pos
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (i : Fin 2) (w : ParityLikelihoodWord) :
    0 < parityWeight p q i w := by
  induction w generalizing i with
  | nil => exact zero_lt_one
  | cons a w ih =>
    change 0 < if a = 0 then _ else _
    split
    · apply mul_pos _ (ih _)
      split
      · exact sub_pos.mpr hp.2
      · exact sub_pos.mpr hq.2
    · apply mul_pos _ (ih _)
      split
      · exact hp.1
      · exact hq.1

theorem parityLikelihood_weight_le_one
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (i : Fin 2) (w : ParityLikelihoodWord) :
    parityWeight p q i w ≤ 1 := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons a w ih =>
    let t : ℝ := if i = 0 then p else q
    have ht : 0 < t ∧ t < 1 := by
      dsimp only [t]
      split
      · exact hp
      · exact hq
    change (if a = 0 then (1-t)*parityWeight p q i w
      else t*parityWeight p q (if i = 0 then 1 else 0) w) ≤ 1
    split
    · calc
        _ ≤ (1-t)*1 := mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.mpr ht.2.le)
        _ ≤ 1 := by linarith only [ht.1]
    · calc
        _ ≤ t*1 := mul_le_mul_of_nonneg_left (ih _) ht.1.le
        _ ≤ 1 := by simpa only [mul_one] using ht.2.le

-- The row-mass identity in ParityPhase is private; induct over w.
theorem parityLikelihood_row_mass
    (p q : ℝ) (i : Fin 2) (w : ParityLikelihoodWord) :
    (∑ j : Fin 2, emissionProduct (parityEmissions p q) w i j) =
      parityWeight p q i w := by
  induction w generalizing i with
  | nil =>
    fin_cases i <;> simp [emissionProduct, parityWeight, Matrix.one_apply]
  | cons a w ih =>
    have e : emissionProduct (parityEmissions p q) (a::w) =
        parityEmissions p q a * emissionProduct (parityEmissions p q) w := rfl
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at *
    fin_cases a <;> fin_cases i <;>
      simp [parityWeight, parityEmissions] <;> rw [← mul_add, ih]

theorem parityLikelihood_emissionProduct_nonneg
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (w : ParityLikelihoodWord) (i j : Fin 2) :
    0 ≤ emissionProduct (parityEmissions p q) w i j := by
  have hentry (a r s : Fin 2) : 0 ≤ parityEmissions p q a r s := by
    fin_cases a <;> fin_cases r <;> fin_cases s <;>
      simp [parityEmissions] <;> linarith only [hp.1, hp.2, hq.1, hq.2]
  induction w generalizing i j with
  | nil =>
    by_cases h : i = j <;> simp [emissionProduct, h]
  | cons a w ih =>
    have e : emissionProduct (parityEmissions p q) (a::w) =
        parityEmissions p q a * emissionProduct (parityEmissions p q) w := rfl
    rw [e, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun r _ => mul_nonneg (hentry a i r) (ih r j))

-- parity_mass_mixture is private; use the public row-mass leaf.
theorem parityLikelihood_wordMass_mixture
    (p q : ℝ) (w : ParityLikelihoodWord) :
    parityLikelihoodWordMass p q w =
      (q/(p+q))*parityWeight p q 0 w +
      (p/(p+q))*parityWeight p q 1 w := by
  unfold parityLikelihoodWordMass emissionMass
  simp only [← Finset.mul_sum, parityLikelihood_row_mass]
  rw [Fin.sum_univ_two]
  simp [parityLikelihoodStationary]

theorem parityLikelihood_emission_measurable :
    Measurable parityLikelihoodEmission := by
  apply measurable_pi_iff.mpr
  intro n
  change Measurable (fun z : ParityLikelihoodTape =>
    if z n = z (n+1) then (0 : Fin 2) else 1)
  let f : Fin 2 × Fin 2 → Fin 2 := fun s => if s.1 = s.2 then 0 else 1
  have hf : Measurable (fun s : Fin 2 × Fin 2 =>
      if s.1 = s.2 then (0 : Fin 2) else 1) := measurable_of_countable _
  have hp : Measurable (fun z : ParityLikelihoodTape => (z n, z (n+1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))
  change Measurable (fun z : ParityLikelihoodTape =>
    (fun s : Fin 2 × Fin 2 => if s.1 = s.2 then (0 : Fin 2) else 1)
      (z n, z (n+1)))
  exact hf.comp hp

private theorem parityMeasure_step_iff (x y a : Fin 2) :
    (if x = y then (0 : Fin 2) else 1) = a ↔
      y = (if a = 0 then x else if x = 0 then 1 else 0) := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> decide

private theorem parityMeasure_history_iff
    (z : ParityLikelihoodTape) (i : Fin 2) (w : ParityLikelihoodWord) :
    (prefixList (parityLikelihoodEmission z) w.length = w ∧ z 0 = i) ↔
      ∀ k ≤ w.length, z k = parityState i (w.take k) := by
  induction w generalizing z i with
  | nil =>
    constructor
    · intro h k hk
      have he : k = 0 := by simpa using hk
      subst k
      exact h.2
    · intro h
      exact ⟨by simp, h 0 (by simp)⟩
  | cons a w ih =>
    let j : Fin 2 := if a = 0 then i else if i = 0 then 1 else 0
    let z' : ParityLikelihoodTape := fun k => z (k+1)
    have hcons :
        prefixList (parityLikelihoodEmission z) (a::w).length =
          parityLikelihoodEmission z 0 ::
            prefixList (parityLikelihoodEmission z') w.length := by
      simp only [prefixList, List.length_cons, List.ofFn_succ]; rfl
    have hzero : parityState i ((a::w).take 0) = i := rfl
    have hsucc (k : ℕ) :
        parityState i ((a::w).take (k+1)) = parityState j (w.take k) := rfl
    rw [hcons, List.cons.injEq]
    constructor
    · rintro ⟨⟨ha, hw⟩, h0⟩ k hk
      have h1 : z 1 = j := by
        change (if z 0 = z 1 then (0 : Fin 2) else 1) = a at ha
        rw [h0] at ha
        exact (parityMeasure_step_iff i (z 1) a).mp ha
      have htail := (ih z' j).mp ⟨hw,h1⟩
      cases k with
      | zero => exact h0.trans hzero.symm
      | succ k =>
        rw [hsucc]
        exact htail k (Nat.le_of_succ_le_succ hk)
    · intro h
      have h0 : z 0 = i := (h 0 (Nat.zero_le _)).trans hzero
      have h1 : z 1 = j := by
        have h' := h 1 (by simp)
        rw [hsucc 0] at h'
        exact h'
      have ha : parityLikelihoodEmission z 0 = a := by
        change (if z 0 = z 1 then (0 : Fin 2) else 1) = a
        rw [h0]
        exact (parityMeasure_step_iff i (z 1) a).mpr h1
      have htail : ∀ k ≤ w.length, z' k = parityState j (w.take k) := by
        intro k hk
        have H := h (k+1) (Nat.succ_le_succ hk)
        rw [hsucc] at H
        exact H
      exact ⟨⟨ha, ((ih z' j).mpr htail).1⟩,h0⟩

private theorem parityMeasure_step_transition (p q : ℝ) (i a : Fin 2) :
    phaseTransition p q i (if a = 0 then i else if i = 0 then 1 else 0) =
      (if a = 0 then 1 - (if i = 0 then p else q) else if i = 0 then p else q) := by
  fin_cases i <;> fin_cases a <;> simp [phaseTransition]

private theorem parityMeasure_fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

-- Induct over w: in Fin 2, a stay or a flip uniquely determines
-- the next state given the current state.
theorem parityLikelihood_history_event
    (i : Fin 2) (w : ParityLikelihoodWord) :
    (parityLikelihoodEmission ⁻¹' parityCylinder w) ∩
        {z : ParityLikelihoodTape | z 0 = i} =
      markovCylinder w.length (parityLikelihoodHistory i w) := by
  ext z
  change (prefixList (parityLikelihoodEmission z) w.length = w ∧ z 0 = i) ↔
    ∀ k : Fin (w.length+1), z k.val = parityLikelihoodHistory i w k
  rw [parityMeasure_history_iff]
  constructor
  · intro h k
    exact h k.val (Nat.le_of_lt_succ k.isLt)
  · intro h k hk
    exact h ⟨k,Nat.lt_succ_of_le hk⟩

theorem parityLikelihood_history_product
    (p q : ℝ) (i : Fin 2) (w : ParityLikelihoodWord) :
    (∏ k : Fin w.length,
      phaseTransition p q
        (parityLikelihoodHistory i w k.castSucc)
        (parityLikelihoodHistory i w k.succ)) =
      parityWeight p q i w := by
  induction w generalizing i with
  | nil => simp [parityWeight]
  | cons a w ih =>
    let j : Fin 2 := if a = 0 then i else if i = 0 then 1 else 0
    simp only [List.length_cons]
    have hsplit :
        (∏ k : Fin (w.length + 1),
          phaseTransition p q
            (parityLikelihoodHistory i (a::w) k.castSucc)
            (parityLikelihoodHistory i (a::w) k.succ)) =
          phaseTransition p q i j *
            (∏ k : Fin w.length,
              phaseTransition p q
                (parityLikelihoodHistory j w k.castSucc)
                (parityLikelihoodHistory j w k.succ)) := by
      rw [Fin.prod_univ_succ]
      simp [parityLikelihoodHistory, parityState, j]
    rw [hsplit, ih j]
    have hstep := parityMeasure_step_transition p q i a
    change phaseTransition p q i j =
      (if a = 0 then 1-(if i = 0 then p else q) else if i = 0 then p else q) at hstep
    rw [hstep]
    by_cases ha : a = 0 <;> simp [parityWeight, ha, j]

-- Apply markovPathMeasure_isProbabilityMeasure and measurable mapping.
theorem parityLikelihood_output_probability
    (p q : ℝ) (hP : phaseTransition p q ∈ Matrix.rowStochastic ℝ (Fin 2))
    (α : Fin 2 → ℝ) (hα : α ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin 2)) :
    IsProbabilityMeasure (parityLikelihoodOutputMeasure p q hP α hα) := by
  unfold parityLikelihoodOutputMeasure
  let : IsProbabilityMeasure (markovPathMeasure (phaseTransition p q) hP α hα) :=
    markovPathMeasure_isProbabilityMeasure (phaseTransition p q) hP α hα
  exact inferInstance

-- Split the preimage by the two initial states, and apply the
-- existing markovPathMeasure_cylinder to the disjoint histories.
theorem parityLikelihood_output_cylinder
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hP : phaseTransition p q ∈ Matrix.rowStochastic ℝ (Fin 2))
    (α : Fin 2 → ℝ) (hα : α ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin 2))
    (w : ParityLikelihoodWord) :
    cylinderProbability (parityLikelihoodOutputMeasure p q hP α hα) w =
      ∑ i : Fin 2, α i * parityWeight p q i w := by
  let ν := markovPathMeasure (phaseTransition p q) hP α hα
  let E : Set ParityLikelihoodTape := parityLikelihoodEmission ⁻¹' parityCylinder w
  let A : Set ParityLikelihoodTape := E ∩ {z | z 0 = 0}
  let B : Set ParityLikelihoodTape := E ∩ {z | z 0 = 1}
  have hE : E = A ∪ B := by
    ext z
    change z ∈ E ↔ (z ∈ E ∧ z 0 = 0) ∨ (z ∈ E ∧ z 0 = 1)
    constructor
    · intro hz
      rcases parityMeasure_fin_two (z 0) with h | h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z ha hb
    have h0 : z 0 = 0 := ha.2
    have h1 : z 0 = 1 := hb.2
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
  have hmE : MeasurableSet E :=
    (measurableSet_parityCylinder w).preimage parityLikelihood_emission_measurable
  have hsetOne :
      {z : ParityLikelihoodTape | z 0 = (1 : Fin 2)} =
        (fun z : ParityLikelihoodTape => z 0) ⁻¹' ({1} : Set (Fin 2)) := by
    ext z
    simp
  have hmOne : MeasurableSet
      {z : ParityLikelihoodTape | z 0 = (1 : Fin 2)} := by
    rw [hsetOne]
    exact measurable_pi_apply 0 (measurableSet_singleton (1 : Fin 2))
  have hmB : MeasurableSet B := hmE.inter hmOne
  have hmass (i : Fin 2) :
      ν (E ∩ {z | z 0 = i}) =
        ENNReal.ofReal (α i * parityWeight p q i w) := by
    change markovPathMeasure (phaseTransition p q) hP α hα
      ((parityLikelihoodEmission ⁻¹' parityCylinder w) ∩ {z | z 0 = i}) = _
    rw [parityLikelihood_history_event, markovPathMeasure_cylinder,
      parityLikelihood_history_product]; rfl
  have hnonneg (i : Fin 2) : 0 ≤ α i * parityWeight p q i w :=
    mul_nonneg (hα.1 i) (parityLikelihood_weight_pos p q hp hq i w).le
  have hA : ν A = ENNReal.ofReal (α 0 * parityWeight p q 0 w) := hmass 0
  have hB : ν B = ENNReal.ofReal (α 1 * parityWeight p q 1 w) := hmass 1
  change ((ν.map parityLikelihoodEmission) (parityCylinder w)).toReal = _
  rw [Measure.map_apply parityLikelihood_emission_measurable (measurableSet_parityCylinder w)]
  change (ν E).toReal = _
  rw [hE, measure_union hdis hmB, hA, hB,
    ← ENNReal.ofReal_add (hnonneg 0) (hnonneg 1),
    ENNReal.toReal_ofReal (add_nonneg (hnonneg 0) (hnonneg 1)), Fin.sum_univ_two]

theorem parityLikelihood_phase_law_exists
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (i : Fin 2) :
    ∃ ν : Measure ParityLikelihoodTape,
      IsProbabilityMeasure ν ∧ ParityLikelihoodPhaseLaw p q i ν := by
  let hP := parityLikelihood_transition_stochastic p q hp hq
  let hα := parityLikelihood_initial_simplex i
  let ν := parityLikelihoodOutputMeasure p q hP (parityLikelihoodInitial i) hα
  refine ⟨ν,parityLikelihood_output_probability p q hP (parityLikelihoodInitial i) hα,?_⟩
  intro w
  change cylinderProbability
    (parityLikelihoodOutputMeasure p q hP (parityLikelihoodInitial i) hα) w = _
  rw [parityLikelihood_output_cylinder p q hp hq hP (parityLikelihoodInitial i) hα]
  have hsum (j : Fin 2) :
      (∑ a : Fin 2, parityLikelihoodInitial j a * parityWeight p q a w) =
        parityWeight p q j w := by
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [parityLikelihoodInitial]
  exact hsum i

theorem parityLikelihood_mixture_probability
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (νA νB : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] :
    IsProbabilityMeasure (parityLikelihoodMixture p q νA νB) := by
  have H := parityLikelihood_stationary_weights p q hp hq
  constructor
  simp only [parityLikelihoodMixture, add_apply, smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add H.1.le H.2.1.le, H.2.2.1, ENNReal.ofReal_one]

theorem parityLikelihood_mixture_cylinders
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (νA νB : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB]
    (hA : ParityLikelihoodPhaseLaw p q 0 νA)
    (hB : ParityLikelihoodPhaseLaw p q 1 νB) :
    ParityLikelihoodCylinderLaw p q (parityLikelihoodMixture p q νA νB) := by
  intro w
  have H := parityLikelihood_stationary_weights p q hp hq
  have hAfin : ENNReal.ofReal (q/(p+q)) * νA (parityCylinder w) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top νA _)
  have hBfin : ENNReal.ofReal (p/(p+q)) * νB (parityCylinder w) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top νB _)
  change ((parityLikelihoodMixture p q νA νB) (parityCylinder w)).toReal = _
  rw [parityLikelihood_wordMass_mixture]
  simp only [parityLikelihoodMixture, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add hAfin hBfin,
    ENNReal.toReal_ofReal_mul _ _ H.1.le,
    ENNReal.toReal_ofReal_mul _ _ H.2.1.le]
  change q/(p+q)*cylinderProbability νA w + p/(p+q)*cylinderProbability νB w = _
  rw [hA w, hB w]

end

end Agafonov.Algthermo
