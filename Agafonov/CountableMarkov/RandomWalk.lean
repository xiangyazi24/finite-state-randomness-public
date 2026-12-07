module
public import Agafonov.CountableMarkov.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
@[expose] public section

/-!
# The simple random walk on `ℤ`

The simple random walk is HLMS Example 3: in the countable Cesàro theorem (HLMS Theorem A.3)
positive recurrence cannot be weakened to recurrence. The walk is irreducible and recurrent, but
every state has `1/m_j = 0`.

This module proves the matrix facts:

* `srw`: the walk, stepping to `i ± 1` with probability `1/2` each;
* `srw_irreducible`;
* `srw_step_two_mul`: `p^(2n)_{00} = C(2n, n) / 4^n`, through the path count `walkCount`;
* `srw_tsum_step_eq_top`: `∑ₙ p^(n)_{00} = ∞`;
* `TransMatrix.firstPassage_equiv`, `returnProb_equiv`, `meanReturn_equiv`: return-time
  quantities are invariant under a symmetry of the matrix; for the walk, every state has the
  same `m_j` (`srw_meanReturn_eq`).
-/

namespace Agafonov.Markov

open scoped ENNReal

/-! ### Symmetries of a transition matrix -/

namespace TransMatrix

variable {I : Type*} (P : TransMatrix I)

/-- First-passage probabilities are invariant under a symmetry `σ` of `P`. -/
theorem firstPassage_equiv (σ : I ≃ I) (hσ : ∀ i j, P (σ i) (σ j) = P i j) (j : I) :
    ∀ (n : ℕ) (i : I), P.firstPassage (σ j) n (σ i) = P.firstPassage j n i
  | 0, _ => rfl
  | 1, i => hσ i j
  | n + 2, i => by
    simp only [firstPassage]
    let e : {k // k ≠ j} ≃ {k // k ≠ σ j} :=
      σ.subtypeEquiv fun k => by simp [σ.injective.eq_iff]
    rw [← e.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [e, Equiv.subtypeEquiv_apply, hσ, firstPassage_equiv σ hσ j (n + 1) k.1]

theorem returnProb_equiv (σ : I ≃ I) (hσ : ∀ i j, P (σ i) (σ j) = P i j) (j : I) :
    P.returnProb (σ j) = P.returnProb j := by
  simp only [returnProb, P.firstPassage_equiv σ hσ j]

theorem meanReturn_equiv (σ : I ≃ I) (hσ : ∀ i j, P (σ i) (σ j) = P i j) (j : I) :
    P.meanReturn (σ j) = P.meanReturn j := by
  simp only [meanReturn, P.firstPassage_equiv σ hσ j, P.returnProb_equiv σ hσ j]

end TransMatrix

/-! ### The walk -/

/-- Transition weights of the simple random walk. -/
noncomputable def srwWeight (i j : ℤ) : ℝ≥0∞ := if j = i + 1 ∨ j = i - 1 then 2⁻¹ else 0

/-- The simple random walk on `ℤ`. -/
noncomputable def srw : TransMatrix ℤ := fun i =>
  PMF.ofFinset (srwWeight i) {i + 1, i - 1}
    (by
      rw [Finset.sum_pair (by omega)]
      simp [srwWeight, ENNReal.inv_two_add_inv_two])
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp [srwWeight, ha])

theorem srw_apply (i j : ℤ) : srw i j = if j = i + 1 ∨ j = i - 1 then 2⁻¹ else 0 := rfl

theorem srw_add (c i j : ℤ) : srw (i + c) (j + c) = srw i j := by
  simp only [srw_apply]
  congr 1
  apply propext
  omega

/-- One step of the walk: `p^(n+1)_{ij} = (p^(n)_{i,j-1} + p^(n)_{i,j+1}) / 2`. -/
theorem srw_step_succ (n : ℕ) (i j : ℤ) :
    srw.step (n + 1) i j = 2⁻¹ * (srw.step n i (j - 1) + srw.step n i (j + 1)) := by
  rw [TransMatrix.step_succ, tsum_eq_sum (s := {j - 1, j + 1})]
  · rw [Finset.sum_pair (by omega), srw_apply, srw_apply]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [srw_apply, ite_eq_right (by omega), mul_zero]

/-- The number of `±1` paths of length `n` with displacement `d`. -/
def walkCount : ℕ → ℤ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, d => walkCount n (d - 1) + walkCount n (d + 1)

theorem srw_step_eq (n : ℕ) (i j : ℤ) :
    srw.step n i j = (walkCount n (j - i) : ℝ≥0∞) * 2⁻¹ ^ n := by
  induction n generalizing j with
  | zero =>
    rw [TransMatrix.step_zero]
    by_cases h : j = i <;> simp [walkCount, h, sub_eq_zero]
  | succ n ih =>
    rw [srw_step_succ, ih, ih, walkCount, pow_succ]
    push_cast
    rw [show j - 1 - i = j - i - 1 by ring, show j + 1 - i = j - i + 1 by ring]
    ring

theorem walkCount_eq_zero (n : ℕ) (d : ℤ) (hd : d < -n ∨ (n : ℤ) < d) : walkCount n d = 0 := by
  induction n generalizing d with
  | zero =>
    simp only [walkCount, ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  | succ n ih =>
    simp only [walkCount]
    rw [ih, ih] <;> omega

theorem walkCount_choose (n k : ℕ) (hk : k ≤ n) (d : ℤ) (hd : d = 2 * k - n) :
    walkCount n d = n.choose k := by
  induction n generalizing k d with
  | zero =>
    obtain rfl : k = 0 := by omega
    subst hd
    simp [walkCount]
  | succ n ih =>
    simp only [walkCount]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [walkCount_eq_zero n _ (by omega), ih 0 (Nat.zero_le _) _ (by omega)]
      simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk0
      rw [zero_add, Nat.choose_succ_succ]
      rcases Nat.lt_or_ge k n with hkn | hkn
      · rw [ih k (by omega) _ (by omega), ih (k + 1) (by omega) _ (by omega)]
      · rw [ih k (by omega) _ (by omega), walkCount_eq_zero n _ (by omega),
          Nat.choose_eq_zero_of_lt (n := n) (k := k + 1) (by omega)]

/-- `p^(2n)_{00} = C(2n, n) / 4^n`. -/
theorem srw_step_two_mul (n : ℕ) :
    srw.step (2 * n) 0 0 = ((2 * n).choose n : ℝ≥0∞) * 2⁻¹ ^ (2 * n) := by
  rw [srw_step_eq, sub_zero]
  congr 2
  exact_mod_cast walkCount_choose (2 * n) n (by omega) 0 (by push_cast; ring)

/-- `C(2n, n) / 4^n ≥ 1 / (2n + 1)`. -/
theorem inv_le_srw_step_two_mul (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ srw.step (2 * n) 0 0 := by
  have key : (4 : ℝ≥0∞) ^ n ≤ ((2 * n + 1 : ℕ) : ℝ≥0∞) * ((2 * n).choose n : ℝ≥0∞) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (2 * n) = ((4 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [pow_mul, ← ENNReal.inv_pow, ← ENNReal.inv_pow]
    norm_num
  rw [srw_step_two_mul, hpow, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp), ENNReal.inv_mul_le_iff
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (ENNReal.natCast_ne_top _)]
  exact key

theorem tsum_inv_two_mul_add_one : ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∞ := by
  have hle : ∀ n : ℕ, 2⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    rw [← ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_le_inv]
    exact_mod_cast (show 2 * n + 1 ≤ 2 * (n + 1) by omega)
  have hns : ¬ Summable (fun n : ℕ => ((((n + 1 : ℕ) : NNReal)⁻¹ : NNReal) : ℝ)) := by
    intro h
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) :=
      h.congr fun n => by simp
    exact (mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp
      Real.not_summable_one_div_natCast) h2
  have htop : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∞ := by
    have := (ENNReal.tsum_coe_eq_top_iff_not_summable_coe
      (f := fun n : ℕ => ((n + 1 : ℕ) : NNReal)⁻¹)).mpr hns
    rw [← this]
    congr 1
    funext n
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), ENNReal.coe_natCast]
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = 2⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by rw [htop]; simp
    _ = ∑' n : ℕ, 2⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_left.symm
    _ ≤ _ := tsum_le_tsum hle

/-- The walk returns to `0` infinitely often in expectation: `∑ₙ p^(n)_{00} = ∞`. -/
theorem srw_tsum_step_eq_top : ∑' n, srw.step n 0 0 = ∞ := by
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ := tsum_inv_two_mul_add_one.symm
    _ ≤ ∑' n : ℕ, srw.step (2 * n) 0 0 := tsum_le_tsum inv_le_srw_step_two_mul
    _ ≤ ∑' n, srw.step n 0 0 :=
      tsum_comp_le_tsum_of_injective (f := fun n : ℕ => 2 * n)
        (fun a b h => by simp only at h; omega) (fun n => srw.step n 0 0)

theorem srw_irreducible : srw.Irreducible := by
  have hup : ∀ (n : ℕ) (i : ℤ), srw.step n i (i + n) ≠ 0 := by
    intro n
    induction n with
    | zero => intro i; simp [TransMatrix.step_zero]
    | succ n ih =>
      intro i
      rw [srw_step_succ]
      push_cast
      rw [show i + (n + 1) - 1 = i + n by ring]
      simp [ih i]
  have hdown : ∀ (n : ℕ) (i : ℤ), srw.step n i (i - n) ≠ 0 := by
    intro n
    induction n with
    | zero => intro i; simp [TransMatrix.step_zero]
    | succ n ih =>
      intro i
      rw [srw_step_succ]
      push_cast
      rw [show i - (n + 1) + 1 = i - n by ring]
      simp [ih i]
  intro i j
  rcases le_total i j with h | h
  · refine ⟨(j - i).toNat, ?_⟩
    have := hup (j - i).toNat i
    rwa [Int.toNat_of_nonneg (by omega), show i + (j - i) = j by ring] at this
  · refine ⟨(i - j).toNat, ?_⟩
    have := hdown (i - j).toNat i
    rwa [Int.toNat_of_nonneg (by omega), show i - (i - j) = j by ring] at this

/-- Every state of the walk has the same expected return time. -/
theorem srw_meanReturn_eq (j : ℤ) : srw.meanReturn j = srw.meanReturn 0 := by
  have h := srw.meanReturn_equiv (Equiv.addRight j) (fun a b => srw_add j a b) 0
  simpa using h

end Agafonov.Markov
