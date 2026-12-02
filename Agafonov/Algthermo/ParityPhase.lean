import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Agafonov.Algthermo.GibbsCylinderProducts
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sharpness of Gibbs-generic likelihood convergence

The two-state parity source from §7 of *Gibbs-generic likelihood ratios*. The
hidden phase changes exactly when the source emits one.
-/

namespace Agafonov.Algthermo
open Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section

/-- Emission matrix entries for phase zero (A) and phase one (B). -/
def parityEmissions (pA pB : ℝ) (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    let p := if i = 0 then pA else pB
    if a = 0 then (if i = j then 1 - p else 0) else (if i = j then 0 else p)

/-- Strict mixing on all measurable pairs of events. -/
def ShiftMixing {b : ℕ} (μ : Measure (ℕ → Fin b)) : Prop :=
  ∀ E F : Set (ℕ → Fin b), MeasurableSet E → MeasurableSet F →
    Tendsto (fun n => (μ (E ∩ tapeShift n ⁻¹' F)).toReal) atTop
      (𝓝 ((μ E).toReal * (μ F).toReal))

/-- A continuous version of the reverse probability of seeing one. -/
def ContinuousReverseOne (μ : Measure (ℕ → Fin 2)) : Prop :=
  ∃ G : (ℕ → Fin 2) → ℝ, Continuous G ∧
    ∀ F : Set (ℕ → Fin 2), MeasurableSet F →
      (μ ({x | x 0 = 1} ∩ tapeShift 1 ⁻¹' F)).toReal = ∫ y in F, G y ∂μ

/-- The stationary parity source is mixing and fully supported, has no continuous
reverse conditional, and realizes both extreme likelihood limits on one generic tape. -/
def ParityLikelihoodSharpnessStatement : Prop :=
  ∀ (pA pB : ℝ), pA ∈ Set.Ioo 0 1 → pB ∈ Set.Ioo 0 1 → pA ≠ pB →
    let M := parityEmissions pA pB
    let πA := pB / (pA + pB)
    let π := fun i : Fin 2 => if i = 0 then πA else pA / (pA + pB)
    let eA := fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0
    ∃ μ : Measure (ℕ → Fin 2), IsProbabilityMeasure μ ∧
      (∀ w, cylinderProbability μ w = emissionMass M π w) ∧
      MeasurePreserving (tapeShift 1) μ μ ∧ ShiftMixing μ ∧
      (∀ w, 0 < cylinderProbability μ w) ∧ ¬ ContinuousReverseOne μ ∧ ¬ HolderGibbsLaw μ ∧
      ∃ x, CylinderGeneric μ x ∧
        let R := fun n : ℕ => emissionMass M eA (prefixList x n) /
          cylinderProbability μ (prefixList x n)
        (∀ n, R n < 1 / πA) ∧ liminf R atTop = 0 ∧ limsup R atTop = 1 / πA

/-- Probability of a word conditional on its initial parity phase. -/
noncomputable def parityWeight (pA pB : ℝ) (i : Fin 2) : List (Fin 2) → ℝ
  | [] => 1
  | a :: w =>
    let p := if i = 0 then pA else pB
    if a = 0 then (1-p) * parityWeight pA pB i w
    else p * parityWeight pA pB (if i = 0 then 1 else 0) w

private theorem parity_row_mass (pA pB : ℝ) (w : List (Fin 2)) (i : Fin 2) :
    (∑ j, emissionProduct (parityEmissions pA pB) w i j) = parityWeight pA pB i w := by
  induction w generalizing i with
  | nil =>
    fin_cases i <;> simp [emissionProduct, parityWeight, Matrix.one_apply]
  | cons a w ih =>
    have e : emissionProduct (parityEmissions pA pB) (a::w) =
      parityEmissions pA pB a * emissionProduct (parityEmissions pA pB) w := rfl
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at *
    fin_cases a <;> fin_cases i <;>
      simp [parityWeight, parityEmissions] <;> rw [← mul_add, ih]


private theorem parity_mass_mixture (pA pB : ℝ) (w : List (Fin 2)) (α : Fin 2 → ℝ) :
    emissionMass (parityEmissions pA pB) α w =
      α 0 * parityWeight pA pB 0 w + α 1 * parityWeight pA pB 1 w := by
  unfold emissionMass
  simp only [← Finset.mul_sum, parity_row_mass]
  rw [Fin.sum_univ_two]

private theorem parity_weight_pos (pA pB : ℝ) (ha : pA ∈ Set.Ioo 0 1)
    (hb : pB ∈ Set.Ioo 0 1) (w : List (Fin 2)) (i : Fin 2) :
    0 < parityWeight pA pB i w := by
  induction w generalizing i with
  | nil => exact zero_lt_one
  | cons a w ih =>
    change 0 < if a = 0 then _ else _
    split
    · apply mul_pos _ (ih _)
      split
      · exact sub_pos.mpr ha.2
      · exact sub_pos.mpr hb.2
    · apply mul_pos _ (ih _)
      split
      · exact ha.1
      · exact hb.1

private theorem parity_weight_zeros (pA pB : ℝ) (n : ℕ)
    (i : Fin 2) (w : List (Fin 2)) :
    parityWeight pA pB i (List.replicate n 0 ++ w) =
      (1 - (if i = 0 then pA else pB))^n * parityWeight pA pB i w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, parityWeight, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

private theorem parity_weight_flip (pA pB : ℝ) (i : Fin 2) (w : List (Fin 2)) :
    parityWeight pA pB i (1 :: w) =
      (if i = 0 then pA else pB) *
        parityWeight pA pB (if i = 0 then 1 else 0) w := by
  simp [parityWeight]

private theorem parity_weight_single_flip (pA pB : ℝ) (n m : ℕ) :
    parityWeight pA pB 0 (List.replicate n 0 ++ 1 :: List.replicate m 0) =
      (1-pA)^n * (pA * (1-pB)^m) ∧
    parityWeight pA pB 1 (List.replicate n 0 ++ 1 :: List.replicate m 0) =
      (1-pB)^n * (pB * (1-pA)^m) := by
  have h (i : Fin 2) : parityWeight pA pB i (List.replicate m 0) =
      (1 - (if i = 0 then pA else pB))^m := by
    simpa [parityWeight] using parity_weight_zeros pA pB m i []
  constructor <;> simp [parity_weight_zeros, parity_weight_flip, h]


/-- Stationary balance expresses the mass of a prepended one as a phase mixture. -/
theorem parity_reverse_weight (pA pB πA πB : ℝ) (w : List (Fin 2))
    (h : πA*pA = πB*pB) :
    emissionMass (parityEmissions pA pB)
      (fun i => if i = 0 then πA else πB) (1::w) =
      πA * pA * parityWeight pA pB 0 w + πB * pB * parityWeight pA pB 1 w := by
  rw [parity_mass_mixture, parity_weight_flip, parity_weight_flip]
  have e : (1 : Fin 2) ≠ 0 := by decide
  simp [e, ← mul_assoc]
  rw [h]
  exact add_comm _ _

private theorem parity_ratio_strict (pA pB πA πB : ℝ)
    (ha : pA ∈ Set.Ioo 0 1) (hb : pB ∈ Set.Ioo 0 1)
    (hA : 0 < πA) (hB : 0 < πB) (w : List (Fin 2)) :
    emissionMass (parityEmissions pA pB) (fun i => if i = 0 then 1 else 0) w /
      emissionMass (parityEmissions pA pB) (fun i => if i = 0 then πA else πB) w <
      1 / πA := by
  rw [parity_mass_mixture, parity_mass_mixture]
  have hνA := parity_weight_pos pA pB ha hb w (0 : Fin 2)
  have hνB := parity_weight_pos pA pB ha hb w (1 : Fin 2)
  have hp := add_pos (mul_pos hA hνA) (mul_pos hB hνB)
  simp [show (1 : Fin 2) ≠ 0 from by decide]
  rw [← one_div]
  apply (div_lt_div_iff₀ hp hA).2
  rw [one_mul, mul_comm _ πA]
  exact lt_add_of_pos_right _ (mul_pos hB hνB)

/-- Appending either letter exhausts the next emission. -/
private theorem parity_weight_append_total (pA pB : ℝ) (w : List (Fin 2)) (i : Fin 2) :
    parityWeight pA pB i (w ++ [0]) + parityWeight pA pB i (w ++ [1]) =
      parityWeight pA pB i w := by
  induction w generalizing i with
  | nil =>
    fin_cases i <;> simp [parityWeight]
  | cons a w ih =>
    by_cases ha : a = 0
    · simp only [List.cons_append, parityWeight, if_pos ha, ← mul_add, ih]
    · simp only [List.cons_append, parityWeight, if_neg ha, ← mul_add, ih]

private theorem parity_append_consistency (pA pB : ℝ) (π : Fin 2 → ℝ) (w : List (Fin 2)) :
    (∑ a : Fin 2, emissionMass (parityEmissions pA pB) π (w ++ [a])) =
      emissionMass (parityEmissions pA pB) π w := by
  rw [Fin.sum_univ_two]
  simp only [parity_mass_mixture]
  calc
    _ = π 0 * (parityWeight pA pB 0 (w ++ [0]) + parityWeight pA pB 0 (w ++ [1])) +
        π 1 * (parityWeight pA pB 1 (w ++ [0]) + parityWeight pA pB 1 (w ++ [1])) := by ring
    _ = _ := by simp only [parity_weight_append_total]

/-- The stationary initial distribution gives the left cylinder marginal. -/
private theorem parity_prepend_consistency (pA pB πA πB : ℝ)
    (balance : πA*pA = πB*pB) (w : List (Fin 2)) :
    let π := fun i : Fin 2 => if i = 0 then πA else πB
    (∑ a : Fin 2, emissionMass (parityEmissions pA pB) π (a::w)) =
      emissionMass (parityEmissions pA pB) π w := by
  dsimp only
  rw [Fin.sum_univ_two]
  simp [parity_mass_mixture, parityWeight, show (1 : Fin 2) ≠ 0 by decide]
  have H := congrArg (fun z : ℝ =>
    z * (parityWeight pA pB 1 w - parityWeight pA pB 0 w)) balance
  calc
    _ = πA * parityWeight pA pB 0 w + πB * parityWeight pA pB 1 w +
      (πA*pA * (parityWeight pA pB 1 w - parityWeight pA pB 0 w) -
       πB*pB * (parityWeight pA pB 1 w - parityWeight pA pB 0 w)) := by ring
    _ = _ := by rw [H,sub_self,add_zero]

private theorem parity_stationary_masses (pA pB : ℝ) (a : 0 < pA) (b : 0 < pB) :
    let πA := pB/(pA+pB)
    let πB := pA/(pA+pB)
    0 < πA ∧ 0 < πB ∧ πA + πB = 1 ∧ πA*pA = πB*pB := by
  dsimp only
  have p : 0 < pA+pB := add_pos a b
  refine ⟨div_pos b p, div_pos a p, ?_, ?_⟩
  · rw [← add_div, add_comm pB pA, div_self p.ne']
  · field_simp [p.ne']

/-- Cylinder masses are positive and satisfy both extension identities. -/
theorem parity_cylinder_weights (pA pB : ℝ) (ha : pA ∈ Set.Ioo 0 1)
    (hb : pB ∈ Set.Ioo 0 1) :
    let M := parityEmissions pA pB
    let π := fun i : Fin 2 => if i = 0 then pB/(pA+pB) else pA/(pA+pB)
    emissionMass M π [] = 1 ∧
    ∀ w, 0 < emissionMass M π w ∧
      (∑ a : Fin 2, emissionMass M π (w ++ [a])) = emissionMass M π w ∧
      (∑ a : Fin 2, emissionMass M π (a::w)) = emissionMass M π w := by
  dsimp only
  obtain ⟨a,b,sum,balance⟩ := parity_stationary_masses pA pB ha.1 hb.1
  have H : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rw [parity_mass_mixture]
    simpa [H, parityWeight] using sum
  · intro w
    refine ⟨?_, parity_append_consistency pA pB _ w,
      parity_prepend_consistency pA pB _ _ balance w⟩
    simp only [parity_mass_mixture, if_neg H]
    exact add_pos (mul_pos a (parity_weight_pos pA pB ha hb w 0))
      (mul_pos b (parity_weight_pos pA pB ha hb w 1))
open Filter Topology

/-- Posterior probability of a preceding one for two continuation weights. -/
noncomputable def reverse_weighted (a b p q u v : ℝ) : ℝ :=
  (a*p*u+b*q*v)/(a*u+b*v)

private theorem reverse_weighted_swap (a b p q u v : ℝ) :
    reverse_weighted a b p q u v = reverse_weighted b a q p v u := by
  unfold reverse_weighted
  rw [add_comm (a*p*u), add_comm (a*u)]

private theorem reverse_weighted_tendsto
    (a b p q : ℝ) (ha : 0 < a) (u v : ℕ → ℝ) (hu : ∀ n, 0 < u n)
    (hv : Tendsto (fun n => v n / u n) atTop (𝓝 0)) :
    Tendsto (fun n => reverse_weighted a b p q (u n) (v n)) atTop (𝓝 p) := by
  have H (n : ℕ) : reverse_weighted a b p q (u n) (v n) =
      (a*p + b*q*(v n/u n))/(a + b*(v n/u n)) := by
    unfold reverse_weighted
    have eqn : a*p*u n + b*q*v n = (a*p + b*q*(v n/u n))*u n := by
      field_simp [(hu n).ne']
    have eqd : a*u n + b*v n = (a + b*(v n/u n))*u n := by
      field_simp [(hu n).ne']
    rw [eqn,eqd,mul_div_mul_right _ _ (hu n).ne']
  have htop := (hv.const_mul (b*q)).const_add (a*p)
  have hbot := (hv.const_mul b).const_add a
  have hlim := htop.div hbot (show a + b * 0 ≠ 0 by simpa using ha.ne')
  simpa [H, ha.ne', Pi.div_def] using hlim

private theorem reverse_zero_word_tendsto
    (a b p q : ℝ) (ha : 0 < a)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (h : q > p) :
    Tendsto (fun n : ℕ => reverse_weighted a b p q ((1-p)^n) ((1-q)^n))
      atTop (𝓝 p) := by
  apply reverse_weighted_tendsto _ _ _ _ ha _ _ (fun n => pow_pos (sub_pos.mpr hp.2) n)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr hp.2.le))
    ((div_lt_one (sub_pos.mpr hp.2)).mpr (sub_lt_sub_left h _))
  simpa only [div_pow] using ht


private theorem reverse_flip_word_tendsto
    (a b p q : ℝ) (hb : 0 < b)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (h : q > p) :
    Tendsto (fun n : ℕ => reverse_weighted a b p q
      ((1-p)^n * (p * (1-q)^(2*n))) ((1-q)^n * (q * (1-p)^(2*n))))
      atTop (𝓝 q) := by
  simp only [reverse_weighted_swap a b p q]
  apply reverse_weighted_tendsto _ _ _ _ hb _ _
    (fun n => mul_pos (pow_pos (sub_pos.mpr hq.2) n)
      (mul_pos hq.1 (pow_pos (sub_pos.mpr hp.2) _)))
  have E (n : ℕ) : ((1-p)^n * (p * (1-q)^(2*n))) /
      ((1-q)^n * (q * (1-p)^(2*n))) =
      (p / q) * (((1-q)/(1-p))^n) := by
    rw [two_mul, pow_add, pow_add, div_pow]
    field_simp [(pow_pos (sub_pos.mpr hp.2) n).ne',
      (pow_pos (sub_pos.mpr hq.2) n).ne', hq.1.ne']
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr hp.2.le))
    ((div_lt_one (sub_pos.mpr hp.2)).mpr (sub_lt_sub_left h _))
  simpa [E] using ht.const_mul (p/q)

private theorem reverse_words_opposite_limits
    (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hne : p ≠ q) :
    ∃ s t : ℝ, s ≠ t ∧
      Tendsto (fun n : ℕ => reverse_weighted a b p q ((1-p)^n) ((1-q)^n))
        atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => reverse_weighted a b p q
        ((1-p)^n * (p * (1-q)^(2*n))) ((1-q)^n * (q * (1-p)^(2*n))))
        atTop (𝓝 t) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p,q,hne,reverse_zero_word_tendsto a b p q ha hp hq h,
      reverse_flip_word_tendsto a b p q hb hp hq h⟩
  · refine ⟨q,p,Ne.symm hne,?_,?_⟩
    · simpa only [reverse_weighted_swap a b p q] using reverse_zero_word_tendsto b a q p hb hq hp h
    · simpa only [reverse_weighted_swap a b p q] using reverse_flip_word_tendsto b a q p ha hq hp h


/-- Ratio of the mass with a prepended one to the mass of the observed word. -/
noncomputable def reverse_word_probability (p q a b : ℝ) (w : List (Fin 2)) : ℝ :=
  emissionMass (parityEmissions p q) (fun i => if i = 0 then a else b) (1::w) /
    emissionMass (parityEmissions p q) (fun i => if i = 0 then a else b) w

/-- The reverse cylinder probability is the posterior phase mixture. -/
theorem reverse_word_probability_eq (p q a b : ℝ) (bal : a*p=b*q)
    (w : List (Fin 2)) :
    reverse_word_probability p q a b w =
      reverse_weighted a b p q (parityWeight p q 0 w) (parityWeight p q 1 w) := by
  unfold reverse_word_probability reverse_weighted
  rw [parity_reverse_weight p q a b w bal, parity_mass_mixture]
  simp [show (1 : Fin 2) ≠ 0 from by decide]

private theorem reverse_cylinders_opposite_limits
    (p q a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hne : p ≠ q)
    (bal : a*p=b*q) :
    ∃ s t : ℝ, s ≠ t ∧
      Tendsto (fun n : ℕ => reverse_word_probability p q a b (List.replicate n 0))
        atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => reverse_word_probability p q a b
        (List.replicate n 0 ++ 1 :: List.replicate (2*n) 0)) atTop (𝓝 t) := by
  obtain ⟨s,t,ht,hzero,hflip⟩ := reverse_words_opposite_limits a b p q ha hb hp hq hne
  refine ⟨s,t,ht,?_,?_⟩
  · refine hzero.congr (fun n => ?_)
    rw [reverse_word_probability_eq p q a b bal]
    have h (i : Fin 2) : parityWeight p q i (List.replicate n 0) =
        (1 - (if i = 0 then p else q))^n := by
      simpa [parityWeight] using parity_weight_zeros p q n i []
    simp [h, show (1 : Fin 2) ≠ 0 from by decide]
  · refine hflip.congr (fun n => ?_)
    rw [reverse_word_probability_eq p q a b bal,
      (parity_weight_single_flip p q n (2*n)).1, (parity_weight_single_flip p q n (2*n)).2]

private theorem continuous_common_start
    {A : Type*} [TopologicalSpace A] (a : A)
    (G : (ℕ → A) → ℝ) (hG : Continuous G) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℕ → A, (∀ j < N, x j = a) →
      dist (G x) (G (fun _ => a)) < ε := by
  classical
  by_cases H : ∃ N : ℕ, ∀ x : ℕ → A, (∀ j < N, x j = a) →
      dist (G x) (G (fun _ => a)) < ε
  · exact H
  · have hbad (N : ℕ) : ∃ x : ℕ → A, (∀ j < N, x j = a) ∧
        ε ≤ dist (G x) (G (fun _ => a)) := by
      by_cases hex : ∃ x : ℕ → A, (∀ j < N, x j = a) ∧
          ε ≤ dist (G x) (G (fun _ => a))
      · exact hex
      · apply False.elim
        apply H
        refine ⟨N, fun x hx => ?_⟩
        exact lt_of_not_ge (fun h => hex ⟨x,hx,h⟩)
    let X := fun N => Classical.choose (hbad N)
    have hx : Tendsto X atTop (𝓝 (fun _ => a)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (j+1)] with n hn
      exact ((Classical.choose_spec (hbad n)).1 j (Nat.lt_of_succ_le hn)).symm
    have hh := hG.continuousAt.tendsto.comp hx
    obtain ⟨n,hn⟩ := (Metric.tendsto_atTop.mp hh) ε he
    exact ((Classical.choose_spec (hbad n)).2.not_gt (hn n le_rfl)).elim


private theorem continuous_cylinder_averages
    {A : Type*} [TopologicalSpace A] (a : A)
    (G : (ℕ → A) → ℝ) (hG : Continuous G)
    (C : ℕ → Set (ℕ → A)) (m : ℕ → ℝ)
    (shared : ∀ n x, x ∈ C n → ∀ j < n, x j = a)
    (bounds : ∀ n lo hi : _, (∀ x ∈ C n, lo ≤ G x ∧ G x ≤ hi) →
      lo ≤ m n ∧ m n ≤ hi) :
    Tendsto m atTop (𝓝 (G (fun _ => a))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,H⟩ := continuous_common_start a G hG (ε/2) (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  let v := G (fun _ => a)
  have I := bounds n (v-ε/2) (v+ε/2) (by
    intro x hx
    have h := H x (fun j hj => shared n x hx j (hj.trans_le hn))
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨(sub_le_comm.mp (by simpa using (neg_le_neg h.1.le))), (sub_le_iff_le_add.mp h.2.le).trans_eq (add_comm _ _)⟩)
  rw [Real.dist_eq, abs_lt]
  have L : -(ε/2) ≤ m n - v := by
    exact (le_sub_iff_add_le).mpr (by simpa only [sub_eq_add_neg, add_comm] using I.1)
  have U : m n - v ≤ ε/2 := by
    exact (sub_le_iff_le_add).mpr (I.2.trans_eq (add_comm _ _))
  exact ⟨(neg_lt_neg (half_lt_self he)).trans_le L, U.trans_lt (half_lt_self he)⟩


private theorem two_cylinder_averages_same_limit
    {A : Type*} [TopologicalSpace A] (a : A)
    (G : (ℕ → A) → ℝ) (hG : Continuous G)
    (C D : ℕ → Set (ℕ → A)) (m r : ℕ → ℝ) (s t : ℝ)
    (sharedC : ∀ n x, x ∈ C n → ∀ j < n, x j = a)
    (sharedD : ∀ n x, x ∈ D n → ∀ j < n, x j = a)
    (boundsC : ∀ n lo hi : _, (∀ x ∈ C n, lo ≤ G x ∧ G x ≤ hi) → lo ≤ m n ∧ m n ≤ hi)
    (boundsD : ∀ n lo hi : _, (∀ x ∈ D n, lo ≤ G x ∧ G x ≤ hi) → lo ≤ r n ∧ r n ≤ hi)
    (hm : Tendsto m atTop (𝓝 s)) (hr : Tendsto r atTop (𝓝 t)) :
    s = t := by
  have hcm := continuous_cylinder_averages a G hG C m sharedC boundsC
  have hdr := continuous_cylinder_averages a G hG D r sharedD boundsD
  exact (tendsto_nhds_unique hm hcm).trans (tendsto_nhds_unique hdr hr)

private theorem initial_word_zeros {A : Type*} (a : A)
    (x : ℕ → A) {n m : ℕ} (w : List A)
    (h : List.ofFn (fun i : Fin m => x i.val) = List.replicate n a ++ w) :
    ∀ j < n, x j = a := by
  intro j hj
  have hm : m = n + w.length := by simpa using congrArg List.length h
  have hllt : j < (List.ofFn (fun i : Fin m => x i.val)).length := by
    simp
    omega
  have eq := congrArg (fun l : List A => l[j]?) h
  simpa [List.getElem?_append_left, hj, show j < m by omega] using eq


/-- Continuity at the zero tape precludes these cylinder averages for unequal flip probabilities. -/
theorem reverse_cylinder_average_impossible
    [TopologicalSpace (Fin 2)]
    (p q a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hne : p ≠ q)
    (bal : a*p=b*q) (G : (ℕ → Fin 2) → ℝ) (hG : Continuous G)
    (avg : ∀ (w : List (Fin 2)) (lo hi : ℝ),
      (∀ x : ℕ → Fin 2, List.ofFn (fun i : Fin w.length => x i.val) = w →
        lo ≤ G x ∧ G x ≤ hi) →
      lo ≤ reverse_word_probability p q a b w ∧
        reverse_word_probability p q a b w ≤ hi) : False := by
  let w : ℕ → List (Fin 2) := fun n => List.replicate n 0
  let v : ℕ → List (Fin 2) := fun n => List.replicate n 0 ++ 1 :: List.replicate (2*n) 0
  let C := fun n => {x : ℕ → Fin 2 | List.ofFn (fun i : Fin (w n).length => x i.val) = w n}
  let D := fun n => {x : ℕ → Fin 2 | List.ofFn (fun i : Fin (v n).length => x i.val) = v n}
  obtain ⟨s,t,N,hs,ht⟩ := reverse_cylinders_opposite_limits p q a b ha hb hp hq hne bal
  have hC : ∀ n x, x ∈ C n → ∀ j < n, x j = 0 := by
    intro n x hx
    apply initial_word_zeros 0 x []
    simpa [w, C] using hx
  have hD : ∀ n x, x ∈ D n → ∀ j < n, x j = 0 := by
    intro n x hx
    exact initial_word_zeros 0 x (1 :: List.replicate (2*n) 0) hx
  exact N (two_cylinder_averages_same_limit 0 G hG C D _ _ s t hC hD
    (fun n lo hi h => avg (w n) lo hi h)
    (fun n lo hi h => avg (v n) lo hi h) hs ht)

open Filter Topology

/-- Hidden transition matrix after summing over the observed symbol. -/
def phaseTransition (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i=0 then (if j=0 then 1-p else p) else (if j=0 then q else 1-q)

/-- Matrix with the same stationary phase distribution in each row. -/
def phaseProjection (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun _ j =>
  if j=0 then a else 1-a

/-- The transient part of the hidden transition matrix decays geometrically. -/
theorem phaseTransition_pow (p q a : ℝ) (h : (p+q)*a=q) (n : ℕ) :
    phaseTransition p q ^ n =
      phaseProjection a + (1-p-q)^n • (1-phaseProjection a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    have H : p*a+q*a=q := (add_mul p q a).symm.trans h
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,phaseTransition,phaseProjection,Matrix.one_apply,
        pow_succ]
    · linear_combination (norm := ring) -H
    · linear_combination (norm := ring) H
    · linear_combination (norm := ring) -H
    · linear_combination (norm := ring) H

/-- Each entry converges to the corresponding stationary mass. -/
theorem phaseTransition_tendsto (p q : ℝ) (hp : p∈Set.Ioo (0:ℝ) 1)
    (hq : q∈Set.Ioo (0:ℝ) 1) (i j : Fin 2) :
    Tendsto (fun n : ℕ => (phaseTransition p q ^ n) i j) atTop
      (𝓝 (phaseProjection (q/(p+q)) i j)) := by
  let a := q/(p+q)
  have h : (p+q)*a=q := mul_div_cancel₀ _ (add_pos hp.1 hq.1).ne'
  have low : -1<1-p-q := by
    apply (lt_sub_iff_add_lt).mpr
    apply (lt_sub_iff_add_lt).mpr
    calc
      -1+q+p < -1+1+1 := add_lt_add (add_lt_add_right hq.2 _) hp.2
      _ = 1 := by ring
  have hi : 1-p-q<1 :=
    (sub_lt_self _ hq.1).trans (sub_lt_self _ hp.1)
  have H : Tendsto (fun n : ℕ=>(1-p-q)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr (abs_lt.mpr ⟨low,hi⟩)
  have T := (H.mul_const ((1-phaseProjection a) i j)).const_add (phaseProjection a i j)
  simpa [phaseTransition_pow p q a h] using T

/-- Subsequence limits at both ends of a bounded interval identify the
full lower and upper limits. -/
private theorem extrema_of_two_tendsto (f : ℕ → ℝ) {a b : ℝ}
    (bounds : ∀ n, a ≤ f n ∧ f n ≤ b) (u v : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (lo : Tendsto (fun n => f (u n)) atTop (𝓝 a))
    (hi : Tendsto (fun n => f (v n)) atTop (𝓝 b)) :
    liminf f atTop = a ∧ limsup f atTop = b := by
  have lower : ∀ᶠ n in atTop, a ≤ f n := Eventually.of_forall fun n => (bounds n).1
  have upper : ∀ᶠ n in atTop, f n ≤ b := Eventually.of_forall fun n => (bounds n).2
  constructor
  · refine le_antisymm ?_ (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ upper) lower)
    apply le_of_not_gt
    intro h
    obtain ⟨y,hay,hy⟩ := exists_between h
    have freq : ∃ᶠ n in atTop, f n ≤ y := by
      apply frequently_atTop.mpr
      intro N
      obtain ⟨k,hk,hf⟩ := ((hu.eventually (eventually_ge_atTop N)).and
        (lo.eventually (Iio_mem_nhds hay))).exists
      exact ⟨u k,hk,hf.le⟩
    exact (not_le_of_gt hy) (liminf_le_of_frequently_le freq (isBoundedUnder_of_eventually_ge lower))
  · refine le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lower) upper) ?_
    apply le_of_not_gt
    intro h
    obtain ⟨y,hy,hyb⟩ := exists_between h
    have freq : ∃ᶠ n in atTop, y ≤ f n := by
      apply frequently_atTop.mpr
      intro N
      obtain ⟨k,hk,hf⟩ := ((hv.eventually (eventually_ge_atTop N)).and
        (hi.eventually (Ioi_mem_nhds hyb))).exists
      exact ⟨v k,hk,hf.le⟩
    exact (not_le_of_gt hy) (le_limsup_of_frequently_le freq (isBoundedUnder_of_eventually_le upper))

/-- Reciprocal likelihood odds realize the sharp lower and upper ratio limits
as soon as the two odds subsequences tend to infinity and zero. -/
private theorem parity_ratio_extrema_from_odds (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (odds : ℕ → ℝ) (positive : ∀ n, 0 < odds n) (u v : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (lo : Tendsto (fun n => odds (u n)) atTop atTop)
    (hi : Tendsto (fun n => odds (v n)) atTop (𝓝 0)) :
    let R := fun n => 1/(A+B*odds n)
    (∀ n, R n < 1/A) ∧ liminf R atTop = 0 ∧ limsup R atTop = 1/A := by
  dsimp only
  have hstrong (n : ℕ) : A < A+B*odds n := lt_add_of_pos_right _ (mul_pos hB (positive n))
  have hbound (n : ℕ) : 1/(A+B*odds n) < 1/A :=
    one_div_lt_one_div_of_lt hA (hstrong n)
  refine ⟨hbound, extrema_of_two_tendsto _ (fun n =>
    ⟨one_div_nonneg.mpr (hA.trans (hstrong n)).le, (hbound n).le⟩) u v hu hv ?_ ?_⟩
  · have H : Tendsto (fun n => A+B*odds (u n)) atTop atTop := by
      apply tendsto_atTop.2
      intro d
      filter_upwards [(lo.const_mul_atTop hB).eventually (eventually_ge_atTop (d-A))] with n hn
      exact (sub_le_iff_le_add.mp hn).trans_eq (add_comm _ _)
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp H)
  · have H : Tendsto (fun n => A+B*odds (v n)) atTop (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).add (hi.const_mul B)
    exact (tendsto_const_nhds (x := (1:ℝ))).div H hA.ne'

/-- Dividing out the initial phase-zero weight gives a ratio in odds form. -/
private theorem parity_ratio_from_odds (pA pB A B : ℝ) (ha : pA ∈ Set.Ioo 0 1)
    (hb : pB ∈ Set.Ioo 0 1) (hA : 0 < A) (hB : 0 < B) (w : List (Fin 2)) :
    emissionMass (parityEmissions pA pB) (fun i => if i=0 then 1 else 0) w /
      emissionMass (parityEmissions pA pB) (fun i => if i=0 then A else B) w =
      1/(A+B*(parityWeight pA pB 1 w / parityWeight pA pB 0 w)) := by
  have pa := parity_weight_pos pA pB ha hb w (0 : Fin 2)
  have pb := parity_weight_pos pA pB ha hb w (1 : Fin 2)
  have hpos : 0 < A*parityWeight pA pB 0 w+B*parityWeight pA pB 1 w :=
    add_pos (mul_pos hA pa) (mul_pos hB pb)
  have hpos' : 0 < A+B*(parityWeight pA pB 1 w / parityWeight pA pB 0 w) :=
    add_pos hA (mul_pos hB (div_pos pb pa))
  rw [parity_mass_mixture, parity_mass_mixture]
  simp [show (1 : Fin 2) ≠ 0 by decide]
  rw [← one_div]
  apply (div_eq_div_iff hpos.ne' hpos'.ne').2
  field_simp [pa.ne']

/-- The finite-prefix likelihood has both claimed extrema if the two
phase-weight odds have subsequences converging to infinity and zero. -/
theorem parity_word_ratio_limits (pA pB A B : ℝ)
    (ha : pA ∈ Set.Ioo 0 1) (hb : pB ∈ Set.Ioo 0 1) (hA : 0 < A) (hB : 0 < B)
    (words : ℕ → List (Fin 2)) (u v : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    let odds := fun n => parityWeight pA pB 1 (words n) / parityWeight pA pB 0 (words n)
    Tendsto (fun n => odds (u n)) atTop atTop →
    Tendsto (fun n => odds (v n)) atTop (𝓝 0) →
    let R := fun n =>
      emissionMass (parityEmissions pA pB) (fun i => if i=0 then 1 else 0) (words n) /
      emissionMass (parityEmissions pA pB) (fun i => if i=0 then A else B) (words n)
    (∀ n, R n < 1/A) ∧ liminf R atTop = 0 ∧ limsup R atTop = 1/A := by
  dsimp only
  intro lo hi
  simp only [parity_ratio_from_odds pA pB A B ha hb hA hB]
  exact parity_ratio_extrema_from_odds A B hA hB _
    (fun n => div_pos (parity_weight_pos pA pB ha hb (words n) 1)
      (parity_weight_pos pA pB ha hb (words n) 0)) u v hu hv lo hi
/-- Hidden state reached after a finite emitted word. -/
def parityState : Fin 2 → List (Fin 2) → Fin 2
  | i, [] => i
  | i, a::w => parityState (if a = 0 then i else if i = 0 then 1 else 0) w

private theorem parity_weight_append (pA pB : ℝ) (i : Fin 2) (u v : List (Fin 2)) :
    parityWeight pA pB i (u ++ v) =
      parityWeight pA pB i u * parityWeight pA pB (parityState i u) v := by
  induction u generalizing i with
  | nil => simp [parityState, parityWeight]
  | cons a u ih =>
    by_cases ha : a = 0
    · simp only [List.cons_append, parityState, parityWeight, if_pos ha, ih, mul_assoc]
    · simp only [List.cons_append, parityState, parityWeight, if_neg ha, ih, mul_assoc]

private theorem parityState_injective (w : List (Fin 2)) :
    Function.Injective (fun i => parityState i w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih =>
    intro i j h
    simp only [parityState] at h
    have e := ih h
    by_cases ha : a = 0
    · simpa only [if_pos ha] using e
    · simp only [if_neg ha] at e
      fin_cases i <;> fin_cases j <;> simp_all

/-- Concatenation multiplies the phase odds, exchanging the two continuation
weights precisely when the first word ends in the exchanged phase. -/
theorem parity_odds_append (pA pB : ℝ) (u v : List (Fin 2)) :
    parityWeight pA pB 1 (u ++ v) / parityWeight pA pB 0 (u ++ v) =
      (parityWeight pA pB 1 u / parityWeight pA pB 0 u) *
       (if parityState 0 u = 0 then parityWeight pA pB 1 v / parityWeight pA pB 0 v
        else parityWeight pA pB 0 v / parityWeight pA pB 1 v) := by
  rw [parity_weight_append, parity_weight_append, mul_div_mul_comm]
  have h : parityState 0 u ≠ parityState 1 u :=
    fun e => (show (0 : Fin 2) ≠ 1 by decide) (parityState_injective u e)
  generalize hA : parityState 0 u = a at *
  generalize hB : parityState 1 u = b at *
  fin_cases a <;> fin_cases b <;> simp_all


/-- Positive exponentials of unequal bases cannot satisfy the putative
concatenation estimate for the two long constant-letter stretches. -/
private theorem parity_power_incompatible {a b A B C D K : ℝ}
    (a0 : 0<a) (b0 : 0<b) (ba : b<a) (A0 : 0<A) (B0 : 0≤B)
    (C0 : 0≤C) (D0 : 0<D) (K0 : 0<K)
    (h : ∀ n : ℕ, 0<n →
      ((A*a^n+B*b^n)*(C*b^n+D*a^n))/K^3 ≤
        C*a^n*b^n+D*b^n*a^n) : False := by
  have T : Filter.Tendsto (fun n : ℕ=>(C+D)*(b/a)^n) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg b0.le a0.le) ((div_lt_one a0).mpr ba)).const_mul (C+D)
  have hpos : 0<A*D/K^3 := div_pos (mul_pos A0 D0) (pow_pos K0 _)
  obtain ⟨n,hn,hlt⟩ :=
    ((Filter.eventually_gt_atTop (0:ℕ)).and (T.eventually (eventually_lt_nhds hpos))).exists
  have cap : A*D/K^3 ≤ (C+D)*(b/a)^n := by
    have q := div_le_div_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (mul_nonneg B0 (pow_nonneg b0.le n)))
        (le_add_of_nonneg_left (mul_nonneg C0 (pow_nonneg b0.le n)))
        (mul_nonneg D0.le (pow_nonneg a0.le n))
        (add_nonneg (mul_nonneg A0.le (pow_nonneg a0.le n))
          (mul_nonneg B0 (pow_nonneg b0.le n)))) (pow_nonneg K0.le 3)
    apply (mul_le_mul_iff_left₀ (pow_pos a0 n)).mp
    apply (mul_le_mul_iff_left₀ (pow_pos a0 n)).mp
    calc
      _ = (A*a^n*(D*a^n))/K^3 := by ring
      _ ≤ C*a^n*b^n+D*b^n*a^n := q.trans (h n hn)
      _ = _ := by rw [div_pow]; field_simp [a0.ne']
  exact (not_lt_of_ge cap) hlt

private theorem parity_no_quasi_bernoulli (pA pB A B K : ℝ)
    (ha : pA∈Set.Ioo (0:ℝ) 1) (hb : pB∈Set.Ioo (0:ℝ) 1) (hne : pA≠pB)
    (A0 : 0<A) (B0 : 0<B) (K0 : 0<K)
    (W : List (Fin 2)→ℝ)
    (mass : ∀ w, W w=emissionMass (parityEmissions pA pB)
      (fun i=>if i=0 then A else B) w)
    (qb : ∀ u v, 0<u.length → 0<v.length → W u*W v/K^3≤W (u++v)) : False := by
  have zeros (n : ℕ) :
      W (List.replicate n 0)=A*(1-pA)^n+B*(1-pB)^n := by
    rw [mass,parity_mass_mixture]
    have hh (i : Fin 2) := parity_weight_zeros pA pB n i []
    simp [parityWeight] at hh
    simp [hh]
  have flip (n m : ℕ) :
      W (List.replicate n 0 ++ 1 :: List.replicate m 0) =
      A*pA*(1-pA)^n*(1-pB)^m + B*pB*(1-pB)^n*(1-pA)^m := by
    rw [mass,parity_mass_mixture,(parity_weight_single_flip pA pB n m).1,
      (parity_weight_single_flip pA pB n m).2]
    simp
    ring
  rcases lt_or_gt_of_ne hne with hh|hh
  · refine parity_power_incompatible (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)
      (sub_lt_sub_left hh 1) A0 B0.le (mul_nonneg A0.le ha.1.le) (mul_pos B0 hb.1) K0 ?_
    intro n hn
    have H := qb (List.replicate n 0) (1::List.replicate n 0)
      (by simpa using hn) (by simp)
    have F := flip 0 n
    simp at F
    rw [zeros,F,flip] at H
    exact H
  · refine parity_power_incompatible (sub_pos.mpr hb.2) (sub_pos.mpr ha.2)
      (sub_lt_sub_left hh 1) B0 A0.le (mul_nonneg B0.le hb.1.le) (mul_pos A0 ha.1) K0 ?_
    intro n hn
    have H := qb (List.replicate n 0) (1::List.replicate n 0)
      (by simpa using hn) (by simp)
    have F := flip 0 n
    simp at F
    rw [zeros,F,flip] at H
    simpa only [add_comm] using H


/-- A parity cylinder law with positive weights in both phases cannot
satisfy the uniform Hölder–Gibbs bounds. -/
theorem parity_not_holderGibbs (pA pB : ℝ)
    (ha : pA∈Set.Ioo (0:ℝ) 1) (hb : pB∈Set.Ioo (0:ℝ) 1) (hne : pA≠pB)
    (μ : Measure (ℕ→Fin 2))
    (mass : ∀ w, cylinderProbability μ w=emissionMass (parityEmissions pA pB)
      (fun i=>if i=0 then pB/(pA+pB) else pA/(pA+pB)) w) :
    ¬ HolderGibbsLaw μ := by
  rintro ⟨prob,_,φ,p,C,θ,K,_,_,_,hK,_,gibbs⟩
  have K0 : 0<K := zero_lt_one.trans_le hK
  have pos := add_pos ha.1 hb.1
  apply parity_no_quasi_bernoulli pA pB _ _ K ha hb hne
    (div_pos hb.1 pos) (div_pos ha.1 pos) K0 (cylinderProbability μ) mass
  intro u v _ _
  exact ((gibbsCylinderProduct 2 (by decide) μ prob φ p K hK gibbs).2 u v).1

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.parity_reverse_weight
#print axioms Agafonov.Algthermo.parity_cylinder_weights
#print axioms Agafonov.Algthermo.reverse_word_probability_eq
#print axioms Agafonov.Algthermo.reverse_cylinder_average_impossible
#print axioms Agafonov.Algthermo.phaseTransition_pow
#print axioms Agafonov.Algthermo.phaseTransition_tendsto
#print axioms Agafonov.Algthermo.parity_word_ratio_limits
#print axioms Agafonov.Algthermo.parity_odds_append
#print axioms Agafonov.Algthermo.parity_not_holderGibbs
