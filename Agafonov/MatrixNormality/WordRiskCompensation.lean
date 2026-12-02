import Agafonov.MatrixNormality.ExtendedWordConcentration
import Agafonov.MatrixNormality.StableCapitalGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Logarithmic capital and compensated risk for matrix-word products

Lemmas 17 and 20 and Definitions 18 and 19 of Bienvenu–Cifuentes–Gimbert,
*Characterizing normality via automata and random matrix products*.
The finite risk is extended by zero after capital has vanished.
-/

namespace Agafonov

open scoped BigOperators

/-- The matrix of a list word, multiplied in increasing position order. -/
noncomputable def wordMatrixList {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) : Matrix (Fin m) (Fin m) ℝ :=
  (w.map M).prod

theorem wordMatrix_eq_wordMatrixList {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z : Fin N → Fin q) :
    wordMatrix M z = wordMatrixList M (List.ofFn z) := by
  simp only [wordMatrix, wordMatrixList, List.map_ofFn, Function.comp_def]

/-- Lower-extended logarithm of row mass, with bottom at zero mass. -/
noncomputable def logMass {m : ℕ} (u : Fin m → ℝ) : WithBot ℝ := by
  classical
  exact if RowMass u = 0 then ⊥
    else ((Real.log (RowMass u) : ℝ) : WithBot ℝ)

/-- The logarithmic capital of a matrix-word product, Lemma 17. -/
noncomputable def logCapital {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (w : List (Fin q)) : WithBot ℝ :=
  logMass (Matrix.vecMul v (wordMatrixList M w))

/-- Clipped Jensen risk, Definition 18, with the totalization at zero. -/
noncomputable def wordRisk {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) : ℝ := by
  classical
  exact if RowMass u = 0 then 0
    else if ∃ a, RowMass (Matrix.vecMul u (M a)) = 0 then 1
    else min 1 (Real.log (RowMass u) -
      (q : ℝ)⁻¹ * ∑ a, Real.log (RowMass (Matrix.vecMul u (M a))))

/-- Accumulated clipped risk at strict prefixes, Definition 19. -/
noncomputable def riskCompensator {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (w : List (Fin q)) : ℝ :=
  ∑ k ∈ Finset.range w.length,
    wordRisk M (Matrix.vecMul v (wordMatrixList M (w.take k)))

/-- Products of entrywise nonnegative letter matrices along a word are
entrywise nonnegative. -/
theorem wordMatrixList_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) :
    ∀ w : List (Fin q), ∀ i j : Fin m,
      0 ≤ wordMatrixList M w i j := by
  intro w
  induction w with
  | nil =>
      intro i j
      change 0 ≤ (1 : Matrix (Fin m) (Fin m) ℝ) i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons a w ih =>
      intro i j
      change 0 ≤ (M a * wordMatrixList M w) i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg
        (fun k _ => mul_nonneg (hM a i k) (ih k j))

/-- The matrix product of a concatenated word is the product of the two
word products. -/
theorem wordMatrixList_append {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w t : List (Fin q)) :
    wordMatrixList M (w ++ t) =
      wordMatrixList M w * wordMatrixList M t := by
  simp only [wordMatrixList, List.map_append, List.prod_append]

private theorem wordMatrixList_snoc {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) (a : Fin q) :
    wordMatrixList M (w ++ [a]) = wordMatrixList M w * M a := by
  rw [wordMatrixList_append]
  simp [wordMatrixList]

private theorem logCapital_snoc {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) :
    logCapital M v (w ++ [a]) =
      logMass (Matrix.vecMul (Matrix.vecMul v (wordMatrixList M w)) (M a)) := by
  simp only [logCapital, wordMatrixList_snoc, ← Matrix.vecMul_vecMul]

private theorem listMatrix_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) :
    ∀ w : List (Fin q), ∀ i j : Fin m,
      0 ≤ wordMatrixList M w i j := by
  intro w
  induction w with
  | nil =>
      intro i j
      change 0 ≤ (1 : Matrix (Fin m) (Fin m) ℝ) i j
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
  | cons a w ih =>
      intro i j
      change 0 ≤ (M a * wordMatrixList M w) i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg
        (fun k _ => mul_nonneg (hM a i k) (ih k j))

private theorem vecMul_nonneg {m : ℕ}
    (u : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hu : NonnegRow u) (hW : ∀ i j, 0 ≤ W i j) :
    NonnegRow (Matrix.vecMul u W) := by
  intro j
  change 0 ≤ ∑ i : Fin m, u i * W i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu i) (hW i j))

private theorem rowMass_nonneg {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    0 ≤ RowMass u := by
  change 0 ≤ ∑ i : Fin m, u i
  exact Finset.sum_nonneg (fun i _ => hu i)

private theorem rowMass_zero_iff {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    RowMass u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hh : ∀ i : Fin m, u i = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hu i)).mp h
      exact fun i => hz i (Finset.mem_univ i)
    funext i
    exact hh i
  · rintro rfl
    simp [RowMass]

private theorem rowMass_smul {m : ℕ}
    (c : ℝ) (u : Fin m → ℝ) :
    RowMass (c • u) = c * RowMass u := by
  simp only [RowMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem rowMass_vecMul_smul {m : ℕ}
    (c : ℝ) (u : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) :
    RowMass (Matrix.vecMul (c • u) W) =
      c * RowMass (Matrix.vecMul u W) := by
  rw [Matrix.smul_vecMul, rowMass_smul]

private theorem logMass_zero {m : ℕ} :
    logMass (0 : Fin m → ℝ) = ⊥ := by
  simp [logMass, RowMass]

private theorem logMass_eq_bot {m : ℕ}
    (u : Fin m → ℝ) :
    logMass u = ⊥ ↔ RowMass u = 0 := by
  classical
  unfold logMass
  by_cases h : RowMass u = 0
  · simp [h]
  · simp [h]

private theorem logMass_of_pos {m : ℕ}
    (u : Fin m → ℝ) (hu : 0 < RowMass u) :
    logMass u = (Real.log (RowMass u) : WithBot ℝ) := by
  simp [logMass, hu.ne']

private theorem sumWithBotCoe {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : WithBot ℝ)) =
      ((∑ i ∈ s, f i : ℝ) : WithBot ℝ) :=
  (WithBot.coe_sum s f).symm

private theorem sum_constant_real {q : ℕ} (x : ℝ) :
    (∑ _a : Fin q, x) = (q : ℝ) * x := by
  simp [nsmul_eq_mul]

private theorem log_sum_tangent {q : ℕ} (U : ℝ) (hU : 0 < U)
    (t : Fin q → ℝ) (ht : ∀ a, 0 < t a)
    (hsum : (∑ a : Fin q, t a) ≤ (q : ℝ) * U) :
    (∑ a : Fin q, Real.log (t a)) ≤
      (q : ℝ) * Real.log U := by
  have hpoint (a : Fin q) :
      Real.log (t a) ≤ Real.log U + t a / U - 1 := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (ht a) hU)
    rw [Real.log_div (ht a).ne' hU.ne'] at h
    linarith
  have hsumlog :
      (∑ a : Fin q, Real.log (t a)) ≤
        ∑ a : Fin q, (Real.log U + t a / U - 1) :=
    Finset.sum_le_sum (fun a _ => hpoint a)
  have hsumdiv :
      (∑ a : Fin q, t a / U) =
        (∑ a : Fin q, t a) / U := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have heq :
      (∑ a : Fin q, (Real.log U + t a / U - 1)) =
        (q : ℝ) * Real.log U + (∑ a : Fin q, t a) / U - (q : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsumdiv]
    rw [sum_constant_real, sum_constant_real]
    ring
  have hratio : (∑ a : Fin q, t a) / U ≤ (q : ℝ) := by
    apply (div_le_iff₀ hU).mpr
    simpa only [mul_comm] using hsum
  linarith

private theorem log_sum_shifted {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (u : Fin m → ℝ) (hu : NonnegRow u) (d : ℝ)
    (hfinite : 0 < RowMass u →
        (∀ a : Fin q, 0 < RowMass (Matrix.vecMul u (M a))) →
        (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a)))) +
          (q : ℝ) * d ≤ (q : ℝ) * Real.log (RowMass u)) :
    (∑ a : Fin q,
      (logMass (Matrix.vecMul u (M a)) + (d : WithBot ℝ))) ≤
      ∑ _a : Fin q, logMass u := by
  classical
  by_cases hq : q = 0
  · subst q
    simp
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  by_cases hu0 : RowMass u = 0
  · have huzero : u = 0 := (rowMass_zero_iff u hu).mp hu0
    have hchild (a : Fin q) :
        logMass (Matrix.vecMul u (M a)) = ⊥ := by
      rw [huzero, Matrix.zero_vecMul, logMass_zero]
    have hbot :
        (∑ a : Fin q,
          (logMass (Matrix.vecMul u (M a)) + (d : WithBot ℝ))) = ⊥ :=
      WithBot.sum_eq_bot_iff.mpr
        ⟨⟨0, hqpos⟩, Finset.mem_univ _, by simp [hchild]⟩
    rw [hbot]
    exact bot_le
  have huPos : 0 < RowMass u :=
    lt_of_le_of_ne (rowMass_nonneg u hu) (Ne.symm hu0)
  by_cases hdead : ∃ a : Fin q,
      RowMass (Matrix.vecMul u (M a)) = 0
  · obtain ⟨a, ha⟩ := hdead
    have hbot :
        (∑ b : Fin q,
          (logMass (Matrix.vecMul u (M b)) + (d : WithBot ℝ))) = ⊥ :=
      WithBot.sum_eq_bot_iff.mpr
        ⟨a, Finset.mem_univ _, by simp [logMass, ha]⟩
    rw [hbot]
    exact bot_le
  have hchildPos (a : Fin q) :
      0 < RowMass (Matrix.vecMul u (M a)) := by
    have hnonneg : 0 ≤ RowMass (Matrix.vecMul u (M a)) :=
      rowMass_nonneg _ (vecMul_nonneg u (M a) hu (hM a))
    exact lt_of_le_of_ne hnonneg
      (by intro h; exact hdead ⟨a, h.symm⟩)
  have hleft :
      (∑ a : Fin q,
        (logMass (Matrix.vecMul u (M a)) + (d : WithBot ℝ))) =
        (((∑ a : Fin q,
          (Real.log (RowMass (Matrix.vecMul u (M a))) + d)) : ℝ) : WithBot ℝ) := by
    calc
      _ = ∑ a : Fin q,
            ((Real.log (RowMass (Matrix.vecMul u (M a))) + d : ℝ) : WithBot ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [logMass_of_pos _ (hchildPos a), WithBot.coe_add]
      _ = _ := sumWithBotCoe Finset.univ _
  have hright :
      (∑ _a : Fin q, logMass u) =
        (((∑ _a : Fin q, Real.log (RowMass u)) : ℝ) : WithBot ℝ) := by
    calc
      _ = ∑ _a : Fin q, (Real.log (RowMass u) : WithBot ℝ) := by
        apply Finset.sum_congr rfl
        intro _ _
        exact logMass_of_pos u huPos
      _ = _ := sumWithBotCoe Finset.univ _
  rw [hleft, hright]
  apply WithBot.coe_le_coe.mpr
  have hsum :
      (∑ a : Fin q, (Real.log (RowMass (Matrix.vecMul u (M a))) + d)) =
        (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a)))) +
          (q : ℝ) * d := by
    rw [Finset.sum_add_distrib, sum_constant_real]
  rw [hsum, sum_constant_real]
  exact hfinite huPos hchildPos

private theorem log_sum_superfair {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    (∑ a : Fin q, logMass (Matrix.vecMul u (M a))) ≤
      ∑ _a : Fin q, logMass u := by
  have h := log_sum_shifted M hM u hu 0 (by
    intro huPos hchildren
    have hs := log_sum_tangent (RowMass u) huPos
      (fun a => RowMass (Matrix.vecMul u (M a)))
      hchildren (hsf u hu)
    simpa using hs)
  simpa only [WithBot.coe_zero, add_zero] using h

/-- Logarithmic capital is a lower-extended supermartingale,
including absorbing zero capital. Bienvenu–Cifuentes–Gimbert,
Lemma 17. -/
theorem logCapital_supermartingale {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    LowerWordSupermartingale (logCapital M v) := by
  intro w
  let u : Fin m → ℝ := Matrix.vecMul v (wordMatrixList M w)
  have hu : NonnegRow u :=
    vecMul_nonneg v (wordMatrixList M w) hv
      (listMatrix_nonneg M hM w)
  have h := log_sum_superfair M hM hsf u hu
  change (∑ a : Fin q, logCapital M v (w ++ [a])) ≤
    ∑ _a : Fin q, logCapital M v w
  simp only [logCapital_snoc]
  exact h

/-- Once logarithmic capital is bottom, every successor remains
bottom. Bienvenu–Cifuentes–Gimbert, Lemma 17. -/
theorem logCapital_absorbsBottom {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    AbsorbsBottom (logCapital M v) := by
  intro w a hw
  let u : Fin m → ℝ := Matrix.vecMul v (wordMatrixList M w)
  have hu : NonnegRow u :=
    vecMul_nonneg v (wordMatrixList M w) hv
      (listMatrix_nonneg M hM w)
  have hzero : RowMass u = 0 :=
    (logMass_eq_bot u).mp hw
  have hrow : u = 0 := (rowMass_zero_iff u hu).mp hzero
  rw [logCapital_snoc]
  change logMass (Matrix.vecMul u (M a)) = ⊥
  rw [hrow, Matrix.zero_vecMul, logMass_zero]

/-- The clipped Jensen risk is nonnegative on the nonnegative
cone under superfairness. Bienvenu–Cifuentes–Gimbert,
Definition 18 and Lemma 17. -/
theorem wordRisk_nonneg {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    0 ≤ wordRisk M u := by
  classical
  by_cases huZero : RowMass u = 0
  · simp [wordRisk, huZero]
  by_cases hdead : ∃ a : Fin q,
      RowMass (Matrix.vecMul u (M a)) = 0
  · simp [wordRisk, huZero, hdead]
  have huPos : 0 < RowMass u :=
    lt_of_le_of_ne (rowMass_nonneg u hu) (Ne.symm huZero)
  have hchild (a : Fin q) :
      0 < RowMass (Matrix.vecMul u (M a)) := by
    have hnonneg : 0 ≤ RowMass (Matrix.vecMul u (M a)) :=
      rowMass_nonneg _ (vecMul_nonneg u (M a) hu (hM a))
    exact lt_of_le_of_ne hnonneg
      (by intro h; exact hdead ⟨a, h.symm⟩)
  have hlog := log_sum_tangent (RowMass u) huPos
    (fun a => RowMass (Matrix.vecMul u (M a))) hchild (hsf u hu)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hscaled :
      (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a)))) ≤
        Real.log (RowMass u) := by
    calc
      _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * Real.log (RowMass u)) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hqR.le)
      _ = Real.log (RowMass u) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqR.ne', one_mul]
  have hgap : 0 ≤ Real.log (RowMass u) -
      (q : ℝ)⁻¹ * ∑ a, Real.log (RowMass (Matrix.vecMul u (M a))) := by
    linarith
  simp only [wordRisk, if_neg huZero, if_neg hdead]
  exact le_min (by norm_num) hgap

/-- The clipped Jensen risk never exceeds one, including at
zero capital and in the presence of a zero child.
Bienvenu–Cifuentes–Gimbert, Definition 18. -/
theorem wordRisk_le_one {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    wordRisk M u ≤ 1 := by
  classical
  unfold wordRisk
  split_ifs
  · norm_num
  · exact le_rfl
  · exact min_le_left _ _

/-- Positive rescaling leaves the clipped Jensen risk unchanged.
Bienvenu–Cifuentes–Gimbert, Definition 18. -/
theorem wordRisk_smul {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    wordRisk M (c • u) = wordRisk M u := by
  classical
  have hparent : RowMass (c • u) = c * RowMass u :=
    rowMass_smul c u
  have hchild (a : Fin q) :
      RowMass (Matrix.vecMul (c • u) (M a)) =
        c * RowMass (Matrix.vecMul u (M a)) :=
    rowMass_vecMul_smul c u (M a)
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases hu0 : RowMass u = 0
  · have hc0 : RowMass (c • u) = 0 := by rw [hparent, hu0, mul_zero]
    simp only [wordRisk, if_pos hu0, if_pos hc0]
  have hu0' : RowMass (c • u) ≠ 0 := by
    rw [hparent]
    exact mul_ne_zero hc.ne' hu0
  by_cases hz : ∃ a : Fin q, RowMass (Matrix.vecMul u (M a)) = 0
  · have hz' :
        ∃ a : Fin q, RowMass (Matrix.vecMul (c • u) (M a)) = 0 := by
      obtain ⟨a, ha⟩ := hz
      exact ⟨a, by rw [hchild, ha, mul_zero]⟩
    simp only [wordRisk, if_neg hu0', if_pos hz', if_neg hu0, if_pos hz]
  have hz' :
      ¬ ∃ a : Fin q, RowMass (Matrix.vecMul (c • u) (M a)) = 0 := by
    rintro ⟨a, ha⟩
    have hca := hchild a
    rw [ha] at hca
    exact hz ⟨a, (mul_eq_zero.mp hca.symm).resolve_left hc.ne'⟩
  have hchildren (a : Fin q) :
      RowMass (Matrix.vecMul u (M a)) ≠ 0 :=
    fun ha => hz ⟨a, ha⟩
  have hlogParent :
      Real.log (RowMass (c • u)) =
        Real.log c + Real.log (RowMass u) := by
    rw [hparent, Real.log_mul hc.ne' hu0]
  have hlogChildren :
      (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul (c • u) (M a)))) =
        (q : ℝ) * Real.log c +
          ∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a))) := by
    have hsum :
        (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul (c • u) (M a)))) =
          ∑ a : Fin q,
            (Real.log c + Real.log (RowMass (Matrix.vecMul u (M a)))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hchild a, Real.log_mul hc.ne' (hchildren a)]
    rw [hsum, Finset.sum_add_distrib, sum_constant_real]
  simp only [wordRisk, if_neg hu0', if_neg hz', if_neg hu0, if_neg hz]
  rw [hlogParent, hlogChildren]
  congr 1
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hqne, one_mul]
  ring

/-- Appending one letter adds exactly the risk of the previous
full prefix. Bienvenu–Cifuentes–Gimbert, Definition 19. -/
theorem riskCompensator_append {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) :
    riskCompensator M v (w ++ [a]) =
      riskCompensator M v w +
        wordRisk M (Matrix.vecMul v (wordMatrixList M w)) := by
  have hprefix (k : ℕ) (hk : k < w.length) :
      (w ++ [a]).take k = w.take k :=
    List.take_append_of_le_length hk.le
  have hlast : (w ++ [a]).take w.length = w := by
    rw [List.take_append_of_le_length (le_refl w.length), List.take_length]
  unfold riskCompensator
  rw [show (w ++ [a]).length = w.length + 1 by simp,
    Finset.sum_range_succ]
  have hsum :
      (∑ k ∈ Finset.range w.length,
        wordRisk M (Matrix.vecMul v (wordMatrixList M ((w ++ [a]).take k)))) =
        ∑ k ∈ Finset.range w.length,
          wordRisk M (Matrix.vecMul v (wordMatrixList M (w.take k))) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hprefix k (Finset.mem_range.mp hk)]
  rw [hsum, hlast]

private theorem log_sum_with_risk {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    (∑ a : Fin q,
      (logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ))) ≤
      ∑ _a : Fin q, logMass u := by
  apply log_sum_shifted M hM u hu (wordRisk M u)
  intro huPos hchildren
  by_cases hq0 : q = 0
  · subst q
    simp
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have huNe : RowMass u ≠ 0 := huPos.ne'
  have hz :
      ¬ ∃ a : Fin q, RowMass (Matrix.vecMul u (M a)) = 0 := by
    rintro ⟨a, ha⟩
    exact (hchildren a).ne' ha
  have hδ :
      wordRisk M u =
        min 1 (Real.log (RowMass u) -
          (q : ℝ)⁻¹ * ∑ a, Real.log (RowMass (Matrix.vecMul u (M a)))) := by
    simp only [wordRisk, if_neg huNe, if_neg hz]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hgap :
      wordRisk M u ≤ Real.log (RowMass u) -
        (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a)))) := by
    rw [hδ]
    exact min_le_right _ _
  calc
    (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a)))) +
        (q : ℝ) * wordRisk M u ≤
      (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a)))) +
        (q : ℝ) *
          (Real.log (RowMass u) -
            (q : ℝ)⁻¹ *
              (∑ a : Fin q, Real.log (RowMass (Matrix.vecMul u (M a))))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap hqR.le)
    _ = (q : ℝ) * Real.log (RowMass u) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hqR.ne', one_mul]
      ring

/-- The logarithmic capital compensated by strict-prefix risk
is a lower-extended supermartingale. Bienvenu–Cifuentes–Gimbert,
Lemma 20. Superfairness is not required for this implication. -/
theorem compensatedCapital_supermartingale {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    LowerWordSupermartingale
      (fun w => logCapital M v w + (riskCompensator M v w : WithBot ℝ)) := by
  intro w
  let u : Fin m → ℝ := Matrix.vecMul v (wordMatrixList M w)
  let G : ℝ := riskCompensator M v w
  have hu : NonnegRow u :=
    vecMul_nonneg v (wordMatrixList M w) hv
      (listMatrix_nonneg M hM w)
  have hmean := log_sum_with_risk M hM u hu
  have hchild (a : Fin q) :
      logCapital M v (w ++ [a]) +
          (riskCompensator M v (w ++ [a]) : WithBot ℝ) =
        (logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ)) +
          (G : WithBot ℝ) := by
    rw [logCapital_snoc, riskCompensator_append, WithBot.coe_add]
    show logMass (Matrix.vecMul u (M a)) +
        ((G : WithBot ℝ) + (wordRisk M u : WithBot ℝ)) =
      (logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ)) +
        (G : WithBot ℝ)
    ac_rfl
  have hparent :
      logCapital M v w + (riskCompensator M v w : WithBot ℝ) =
        logMass u + (G : WithBot ℝ) := rfl
  change (∑ a : Fin q,
      (logCapital M v (w ++ [a]) +
        (riskCompensator M v (w ++ [a]) : WithBot ℝ))) ≤
      ∑ _a : Fin q,
        (logCapital M v w + (riskCompensator M v w : WithBot ℝ))
  calc
    _ = ∑ a : Fin q,
        ((logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ)) +
          (G : WithBot ℝ)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact hchild a
    _ = (∑ a : Fin q,
        (logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ))) +
          ∑ _a : Fin q, (G : WithBot ℝ) :=
      Finset.sum_add_distrib
    _ ≤ (∑ _a : Fin q, logMass u) + ∑ _a : Fin q, (G : WithBot ℝ) :=
      add_le_add hmean le_rfl
    _ = ∑ _a : Fin q, (logMass u + (G : WithBot ℝ)) :=
      Finset.sum_add_distrib.symm
    _ = ∑ _a : Fin q,
        (logCapital M v w + (riskCompensator M v w : WithBot ℝ)) := by
      apply Finset.sum_congr rfl
      intro _ _
      exact hparent.symm

private theorem logMass_letter_increment {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (u : Fin m → ℝ) (hu : NonnegRow u)
    (a : Fin q) :
    logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ) ≤
      logMass u + ((Real.log q + 1 : ℝ) : WithBot ℝ) := by
  classical
  by_cases hu0 : RowMass u = 0
  · have hz : u = 0 := (rowMass_zero_iff u hu).mp hu0
    rw [hz, Matrix.zero_vecMul, logMass_zero]
    exact bot_le
  have huPos : 0 < RowMass u :=
    lt_of_le_of_ne (rowMass_nonneg u hu) (Ne.symm hu0)
  by_cases hchild0 : RowMass (Matrix.vecMul u (M a)) = 0
  · rw [(logMass_eq_bot _).mpr hchild0]
    exact bot_le
  have hchildNonneg :
      0 ≤ RowMass (Matrix.vecMul u (M a)) :=
    rowMass_nonneg _ (vecMul_nonneg u (M a) hu (hM a))
  have hchildPos : 0 < RowMass (Matrix.vecMul u (M a)) :=
    lt_of_le_of_ne hchildNonneg (Ne.symm hchild0)
  have hchildAll (b : Fin q) :
      0 ≤ RowMass (Matrix.vecMul u (M b)) :=
    rowMass_nonneg _ (vecMul_nonneg u (M b) hu (hM b))
  have hbound :
      RowMass (Matrix.vecMul u (M a)) ≤ (q : ℝ) * RowMass u := by
    calc
      _ ≤ ∑ b : Fin q, RowMass (Matrix.vecMul u (M b)) :=
        Finset.single_le_sum (fun b _ => hchildAll b)
          (Finset.mem_univ a)
      _ ≤ (q : ℝ) * RowMass u := hsf u hu
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog :
      Real.log (RowMass (Matrix.vecMul u (M a))) ≤
        Real.log q + Real.log (RowMass u) := by
    calc
      _ ≤ Real.log ((q : ℝ) * RowMass u) :=
        Real.log_le_log hchildPos hbound
      _ = Real.log q + Real.log (RowMass u) :=
        Real.log_mul hqR.ne' huPos.ne'
  have hrisk := wordRisk_le_one M u
  have hreal :
      Real.log (RowMass (Matrix.vecMul u (M a))) + wordRisk M u ≤
        Real.log (RowMass u) + (Real.log q + 1) := by
    linarith
  rw [logMass_of_pos _ hchildPos, logMass_of_pos _ huPos,
    ← WithBot.coe_add, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr hreal

/-- A compensated logarithmic-capital edge has the uniform upper
increment bound used with Proposition 16, including zero edges.
Bienvenu–Cifuentes–Gimbert, Lemma 20. -/
theorem compensatedCapital_increment_le {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (w : List (Fin q)) (a : Fin q) :
    logCapital M v (w ++ [a]) +
        (riskCompensator M v (w ++ [a]) : WithBot ℝ) ≤
      logCapital M v w + (riskCompensator M v w : WithBot ℝ) +
        ((Real.log q + 1 : ℝ) : WithBot ℝ) := by
  let u : Fin m → ℝ := Matrix.vecMul v (wordMatrixList M w)
  have hu : NonnegRow u :=
    vecMul_nonneg v (wordMatrixList M w) hv
      (listMatrix_nonneg M hM w)
  have h := logMass_letter_increment hq M hM hsf u hu a
  rw [logCapital_snoc, riskCompensator_append, WithBot.coe_add]
  calc
    logMass (Matrix.vecMul u (M a)) +
        ((riskCompensator M v w : WithBot ℝ) + (wordRisk M u : WithBot ℝ)) =
      (logMass (Matrix.vecMul u (M a)) + (wordRisk M u : WithBot ℝ)) +
        (riskCompensator M v w : WithBot ℝ) := by ac_rfl
    _ ≤ (logMass u + ((Real.log q + 1 : ℝ) : WithBot ℝ)) +
        (riskCompensator M v w : WithBot ℝ) :=
      add_le_add h le_rfl
    _ = logMass u + (riskCompensator M v w : WithBot ℝ) +
        ((Real.log q + 1 : ℝ) : WithBot ℝ) := by ac_rfl

end Agafonov

#print axioms Agafonov.wordMatrix_eq_wordMatrixList
#print axioms Agafonov.logCapital_supermartingale
#print axioms Agafonov.logCapital_absorbsBottom
#print axioms Agafonov.wordRisk_nonneg
#print axioms Agafonov.wordRisk_le_one
#print axioms Agafonov.wordRisk_smul
#print axioms Agafonov.riskCompensator_append
#print axioms Agafonov.compensatedCapital_supermartingale
#print axioms Agafonov.compensatedCapital_increment_le
