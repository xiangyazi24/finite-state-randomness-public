module
public import Agafonov.Algthermo.Order.BlockRootArithmetic
public import Agafonov.Algthermo.Order.PairGeometry
public import Agafonov.Algthermo.SelectedLetterBias
@[expose] public section

/-!
# A finite-order null kernel for the multiplicative pair mask

Item 7, Proposition B and Theorem 4 use the product of a block
of multiplicative signs as a scalar kernel. The pair mask recovers
that product on the progression of block starts.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators

noncomputable section

/-- Product of the binary signs on one aligned block. -/
def multiplicativeBlockSign (Q : ℕ) (x : ℕ → Fin 2) (t : ℕ) : ℝ :=
  ∏ j : Fin Q, kernelLetterSign (x (Q * t + j.val))

/-- The product of the signs in a witness block has absolute value one. -/
theorem abs_multiplicativeBlockSign (Q : ℕ) (x : ℕ → Fin 2) (t : ℕ) :
    |multiplicativeBlockSign Q x t| = 1 :=
  kernelGroupParity_abs (fun j : Fin Q => x (Q * t + j.val))

/-- The aligned block sign is a null kernel at the given finite order. -/
theorem nullKernel_multiplicativeBlockSign
    (x : ℕ → Fin 2) (hx : IsNormal x)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → x (m * n) = x m + x n)
    (h : ℕ) (hh : 0 < h) :
    NullKernel (some h) (multiplicativeBlockSign (kernelBlockLength h) x) := by
  classical
  let Q := kernelBlockLength h
  have hQ : 0 < Q := kernelBlockLength_pos hh
  refine ⟨⟨1, fun t => (abs_multiplicativeBlockSign Q x t).le⟩, ?_⟩
  intro r hr f hf hs
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i, hi⟩ := exists_unique_block_root hh f hf (hs h (by simp))
  let g := blockAffineForm hQ f
  have H := multiplicative_affine_moment_of_unique_root x hx hmul g i hi
  apply scalarCesaro_eventually_congr H
  filter_upwards [eventually_nonnegative_slope_bases
    (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)]
      with t ht
  change (∏ j, kernelLetterSign (x ((g j).cell t))) =
    ∏ i, multiplicativeBlockSign Q x ((f i).cell t)
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have hcell : ((f i).cell t : ℤ) = (f i).slope * (t : ℤ) + (f i).offset :=
    Int.toNat_of_nonneg (ht i)
  have H' : (g (i, j)).cell t = Q * (f i).cell t + j.val := by
    have H'' : ((Q * (f i).slope : ℕ) : ℤ) * (t : ℤ) +
        ((Q : ℤ) * (f i).offset + j.val) =
        ((Q * (f i).cell t + j.val : ℕ) : ℤ) := by
      push_cast
      rw [hcell]
      ring
    change (((Q * (f i).slope : ℕ) : ℤ) * (t : ℤ) +
        ((Q : ℤ) * (f i).offset + j.val)).toNat = _
    rw [H'', Int.toNat_natCast]
  rw [H']

private theorem decode_odd_bit (x : ℕ → Fin 2) (n : ℕ) :
    (if rangeIndicator (pairEnumerator x) (2 * n + 1) then (-1 : ℝ) else 1) =
      kernelLetterSign (x n) := by
  by_cases h : x n = 1
  · have hmask := (rangeIndicator_pairEnumerator_odd_iff x n).mpr h
    simp [hmask, h, kernelLetterSign]
  · have hmask : rangeIndicator (pairEnumerator x) (2 * n + 1) = false :=
      Bool.eq_false_iff.mpr (fun H => h ((rangeIndicator_pairEnumerator_odd_iff x n).mp H))
    have hzero : x n = 0 := by
      apply Fin.ext
      have hx := (x n).isLt
      have hne : (x n).val ≠ 1 := fun he => h (Fin.ext he)
      omega
    simp [hmask, hzero, kernelLetterSign]

private theorem sum_period_starts {L : ℕ} (hL : 0 < L) (N : ℕ) :
    (∑ n ∈ Finset.range (N * L), if n % L = 0 then (1 : ℝ) else 0) = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ]
    congr 1
    have hterm (i : ℕ) (hi : i ∈ Finset.range L) :
        (if (N * L + i) % L = 0 then (1 : ℝ) else 0) = if i = 0 then 1 else 0 := by
      rw [Nat.mul_comm N L, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hL)]

/-- Each finite order admits a kernel with positive mask correlation for
the multiplicative pair selector. -/
theorem biasedKernel_multiplicativePair
    (x : ℕ → Fin 2) (hx : IsNormal x)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → x (m * n) = x m + x n)
    (h : ℕ) (hh : 0 < h) : BiasedKernel (pairEnumerator x) (some h) := by
  classical
  let Q := kernelBlockLength h
  let L := 2 * Q
  have hQ : 0 < Q := kernelBlockLength_pos hh
  have hL : 0 < L := by dsimp [L]; omega
  let β := multiplicativeBlockSign Q x
  let γ := progressionKernel L 0 β
  let G (w : Fin L → Bool) : ℝ := ∏ j : Fin Q,
    if w ⟨2 * j.val + 1, by have := j.isLt; dsimp [L]; omega⟩ then -1 else 1
  refine ⟨γ, nullKernel_progressionExtension
    (nullKernel_multiplicativeBlockSign x hx hmul h hh) L 0 hL, L, hL, G, ?_⟩
  let U (t : ℕ) := γ t * G (fun j => rangeIndicator (pairEnumerator x) (t + j.val))
  have hU (t : ℕ) : U t = if t % L = 0 then 1 else 0 := by
    by_cases ht : t % L = 0
    · have hdiv : t = (t / L) * L := by
        have H := Nat.div_add_mod t L
        rw [ht, add_zero, Nat.mul_comm] at H
        exact H.symm
      have hG : G (fun j => rangeIndicator (pairEnumerator x) (t + j.val)) = β (t / L) := by
        apply Finset.prod_congr rfl
        intro j _
        have hj : t + (2 * j.val + 1) = 2 * (Q * (t / L) + j.val) + 1 := by
          nth_rw 1 [hdiv]
          dsimp [L]
          ring
        simpa only [hj] using decode_odd_bit x (Q * (t / L) + j.val)
      dsimp only [U]
      rw [hG]
      change (if t % L = 0 then β (t / L) else 0) * β (t / L) =
        if t % L = 0 then 1 else 0
      simp only [ite_eq_left ht]
      rw [← pow_two, ← sq_abs, abs_multiplicativeBlockSign]
      norm_num
    · simp [U, γ, progressionKernel, ht]
  change 0 < limsup (fun N : ℕ => |scalarCesaro U N|) atTop
  have hexact (N : ℕ) (hN : 0 < N) : |scalarCesaro U (N * L)| = 1 / (L : ℝ) := by
    simp only [scalarCesaro, hU, sum_period_starts hL, Nat.cast_mul]
    rw [abs_of_nonneg (by positivity), div_mul_eq_div_div, div_self (by positivity)]
  have hT : Tendsto (fun N : ℕ => N * L) atTop atTop := by
    apply StrictMono.tendsto_atTop
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_right hij hL
  have hfreq : ∃ᶠ N : ℕ in atTop, 1 / (L : ℝ) ≤ |scalarCesaro U N| := by
    apply hT.frequently
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [hexact N (by omega)]
  have hbound (N : ℕ) : |scalarCesaro U N| ≤ 1 := by
    have heq : scalarCesaro U N = frequency (fun t => t % L = 0) N := by
      simp only [scalarCesaro, hU]
      unfold frequency
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ))
      ext t
      simp only [Finset.mem_filter]
    rw [heq, abs_of_nonneg (by unfold frequency; positivity)]
    exact eventFrequency_le_one _ _
  exact (by positivity : 0 < 1 / (L : ℝ)).trans_le
    (le_limsup_of_frequently_le hfreq (isBoundedUnder_of_eventually_le (Eventually.of_forall hbound)))

end

end Agafonov.Algthermo.Order
