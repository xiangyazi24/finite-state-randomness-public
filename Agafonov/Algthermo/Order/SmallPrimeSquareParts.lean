module
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Agafonov.Algthermo.Order.PrimeSigns
@[expose] public section

/-!
# Counting integers with a small-prime squarefree part

For the independent-prime construction in item 7, Theorem 2, the
exceptional positive integers have all odd prime exponents at small
primes. Summing over their squarefree parts gives a square-root bound
weighted by an elementary finite Euler product.
-/

namespace Agafonov.Algthermo.Order

open scoped BigOperators Classical

noncomputable section

private theorem exists_square_part_with_small_primes {n K : ℕ} (hn : 0 < n)
    (h : ∀ p, p.Prime → Odd (n.factorization p) → p < K) :
    ∃ s ⊆ K.primesBelow, ∃ m, 0 < m ∧ n = m^2 * ∏ p ∈ s, p := by
  obtain ⟨m, a, he, ha⟩ := exists_sq_mul_squarefree n
  have ha0 : a ≠ 0 := by
    intro h0
    simp [h0] at he
    omega
  have hm : 0 < m := by
    by_contra! h0
    simp [show m = 0 by omega] at he
    omega
  refine ⟨a.primeFactors, ?_, m, hm, ?_⟩
  · intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hfa := Nat.factorization_eq_one_of_squarefree ha hpp hd
    have hfn : n.factorization p = 2 * m.factorization p + 1 := by
      rw [← he, Nat.factorization_mul (pow_ne_zero _ hm.ne') ha0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfa]
    refine Nat.mem_primesBelow.mpr ⟨h p hpp ?_, hpp⟩
    exact ⟨m.factorization p, by omega⟩
  rw [Nat.prod_primeFactors_of_squarefree ha, he]

private theorem inv_sqrt_sum_bound (K : ℕ) :
    (∑ n ∈ Finset.range K, (Real.sqrt ((n : ℝ) + 1))⁻¹) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    let a := Real.sqrt (K : ℝ)
    let b := Real.sqrt ((K : ℝ) + 1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha₂ : a^2 = K := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb₂ : b^2 = (K : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hprod : (b-a)*(b+a) = 1 := by nlinarith
    have hstep : b⁻¹ ≤ 2 * (b-a) := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hb).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab)]
    change _ + b⁻¹ ≤ 2*b
    change _ ≤ 2*a at ih
    linarith

private theorem prime_inv_sqrt_sum_bound (K : ℕ) :
    (∑ p ∈ K.primesBelow, (Real.sqrt (p : ℝ))⁻¹) ≤ 2 * Real.sqrt (K : ℝ) := by
  have hs : K.primesBelow ⊆ Finset.range K := fun _ hp =>
    Finset.mem_range.mpr (Nat.mem_primesBelow.mp hp).1
  calc
    _ ≤ ∑ n ∈ Finset.range K, (Real.sqrt (n : ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity)
    _ ≤ _ := by
      cases K with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ' (f := fun n => (Real.sqrt (n : ℝ))⁻¹)]
        simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, add_zero, Nat.cast_succ]
        apply (inv_sqrt_sum_bound m).trans
        gcongr
        linarith

private theorem sqrt_nat_product {s : Finset ℕ} :
    Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, Real.sqrt (p : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ih,
      Finset.prod_insert hp]

private theorem small_prime_product_bound (K : ℕ) :
    (∏ p ∈ K.primesBelow, (1 + (Real.sqrt (p : ℝ))⁻¹)) ≤
      Real.exp (2 * Real.sqrt (K : ℝ)) := by
  calc
    _ ≤ ∏ p ∈ K.primesBelow, Real.exp ((Real.sqrt (p : ℝ))⁻¹) := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p _
      simpa only [add_comm] using Real.add_one_le_exp ((Real.sqrt (p : ℝ))⁻¹)
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (prime_inv_sqrt_sum_bound K)

/-- The exceptional integers up to N have count at most the square
root of N times an exponential in the square root of the prime cutoff. -/
theorem small_prime_square_part_count (N K : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → Odd (n.factorization p) → p < K)).card : ℝ) ≤
      Real.sqrt (N : ℝ) * Real.exp (2 * Real.sqrt (K : ℝ)) := by
  classical
  let S := K.primesBelow.powerset
  let P (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
  let B (s : Finset ℕ) := (Finset.Icc 1 (N / P s).sqrt).image (fun m => m^2 * P s)
  have hP (s : Finset ℕ) (hs : s ∈ S) : 0 < P s :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hs hp)).pos
  have hsub : (Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → Odd (n.factorization p) → p < K) ⊆
      S.biUnion B := by
    intro n hn
    obtain ⟨hn, h⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    obtain ⟨s, hs, m, hm, he⟩ := exists_square_part_with_small_primes (by omega) h
    have hs' : s ∈ S := Finset.mem_powerset.mpr hs
    refine Finset.mem_biUnion.mpr ⟨s, hs', Finset.mem_image.mpr ⟨m, ?_, he.symm⟩⟩
    refine Finset.mem_Icc.mpr ⟨hm, Nat.le_sqrt'.mpr ?_⟩
    exact (Nat.le_div_iff_mul_le (hP s hs')).mpr (he ▸ hn₂)
  have hB (s : Finset ℕ) (hs : s ∈ S) : ((B s).card : ℝ) ≤
      Real.sqrt (N : ℝ) * ∏ p ∈ s, (Real.sqrt (p : ℝ))⁻¹ := by
    have hnat : (B s).card ≤ (N / P s).sqrt := by
      calc
        _ ≤ (Finset.Icc 1 (N / P s).sqrt).card := Finset.card_image_le
        _ = _ := by simp [Nat.card_Icc]
    have hsqrt : (((N / P s).sqrt : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / P s) := by
      apply (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr
      have H : (((N / P s).sqrt : ℕ) : ℝ)^2 ≤ ((N / P s : ℕ) : ℝ) := by
        exact_mod_cast Nat.sqrt_le' (N / P s)
      exact H.trans (Nat.cast_div_le (α := ℝ))
    calc
      _ ≤ (((N / P s).sqrt : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ _ := hsqrt
      _ = _ := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]
        simp only [P, sqrt_nat_product, Finset.prod_inv_distrib]
  calc
    _ ≤ ((S.biUnion B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S, ((B s).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ s ∈ S, Real.sqrt (N : ℝ) * ∏ p ∈ s, (Real.sqrt (p : ℝ))⁻¹ :=
      Finset.sum_le_sum hB
    _ = Real.sqrt (N : ℝ) * ∏ p ∈ K.primesBelow, (1 + (Real.sqrt (p : ℝ))⁻¹) := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (small_prime_product_bound K) (Real.sqrt_nonneg _)

end

end Agafonov.Algthermo.Order
