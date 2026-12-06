module
public import Agafonov.FSD.StatementsDLLM
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Cycle.Type
@[expose] public section

/-!
# Input lengths and residue classes in the MOD3 lower bound

The Razborov–Smolensky argument uses square power-of-two lengths, a
characteristic-two field with a cubic root of unity, and two fixed input
bits to select each residue class.
-/

namespace Agafonov.Closing.ModThree

open Agafonov.FSD Filter Asymptotics

/-- There is an even power-of-two input length where the approximation degree fits the square-root bound. -/
theorem exists_large_cube (c e d : ℕ) :
    ∃ k : ℕ, 9_000_000 < 2 ^ (2 * k) ∧
      ((2 * k + 2) * e + 120 * c) ^ d ≤ 2 ^ k := by
  let B := 4 * e + 120 * c
  let ε := 1 / ((B : ℝ) ^ d + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hevent := (isLittleO_pow_const_const_pow_of_one_lt
    (R := ℝ) d (r := 2) (by norm_num)).bound hε
  rw [eventually_atTop] at hevent
  obtain ⟨k₀, hk₀⟩ := hevent
  let k := max k₀ 9_000_001
  have hk : 9_000_001 ≤ k := le_max_right _ _
  have hbound := hk₀ k (le_max_left _ _)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hbound
  have ht : (2 * k + 2) * e + 120 * c ≤ B * k := by
    have hk1 : 1 ≤ k := by omega
    have h₁ := Nat.mul_le_mul_right e (show 2 * k + 2 ≤ 4 * k by omega)
    have h₂ := Nat.mul_le_mul_left (120 * c) hk1
    have hsum := Nat.add_le_add h₁ h₂
    simpa [B, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum
  have hpow : (B * k) ^ d ≤ 2 ^ k := by
    have hcoef : (B : ℝ) ^ d * ε ≤ 1 := by
      dsimp [ε]
      rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (B : ℝ) ^ d + 1)]
      linarith
    have hreal : ((B : ℝ) * k) ^ d ≤ (2 : ℝ) ^ k := calc
      _ = (B : ℝ) ^ d * (k : ℝ) ^ d := mul_pow _ _ _
      _ ≤ (B : ℝ) ^ d * (ε * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ (2 : ℝ) ^ k := by
        rw [← mul_assoc]
        simpa using mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (2 : ℝ) ^ k)
    exact_mod_cast hreal
  refine ⟨k, ?_, (Nat.pow_le_pow_left ht d).trans hpow⟩
  have hkpow : 2 * k < 2 ^ (2 * k) := Nat.lt_two_pow_self
  omega

/-- The test count makes the circuit size small relative to the number of test outcomes. -/
theorem circuit_size_scaled (c e k s : ℕ)
    (hs : s ≤ c * (2 ^ (2 * k) + 3) ^ e) :
    120 * s ≤ 2 ^ ((2 * k + 2) * e + 120 * c) := by
  have hpos : 0 < (2 : ℕ) ^ (2 * k) := by positivity
  have hbase : 2 ^ (2 * k) + 3 ≤ 2 ^ (2 * k + 2) := by
    rw [pow_add]
    norm_num
    omega
  have hc : 120 * c ≤ 2 ^ (120 * c) := (show 120 * c < 2 ^ (120 * c) from Nat.lt_two_pow_self).le
  calc
    120 * s ≤ 120 * (c * (2 ^ (2 * k) + 3) ^ e) := Nat.mul_le_mul_left _ hs
    _ ≤ (120 * c) * (2 ^ (2 * k + 2)) ^ e := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ ≤ (2 ^ (120 * c)) * (2 ^ (2 * k + 2)) ^ e := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_comm (120 * c)]

/-- Prefix two constants so that a chosen Hamming-weight class becomes residue zero. -/
def residueInput {n : ℕ} (i : Fin 3) (x : Fin n → Bool) : Fin (n + 2) → Bool :=
  Fin.cons (decide (i.val ≠ 0)) (Fin.cons (decide (i.val = 1)) x)

private theorem count_word {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = ∑ j, (x j).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, Fin.sum_univ_succ]
      cases x 0 <;> simp [ih, Nat.add_comm]

/-- The padded word has Hamming weight divisible by three precisely on the chosen residue class. -/
theorem residueInput_mod {n : ℕ} (i : Fin 3) (x : Fin n → Bool) :
    List.ofFn (residueInput i x) ∈ modThreeLanguage ↔ (∑ j, (x j).toNat) % 3 = i.val := by
  change (List.ofFn (residueInput i x)).count true % 3 = 0 ↔ _
  rw [count_word]
  simp only [residueInput, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hi := i.isLt
  by_cases h₀ : i.val = 0
  · simp [h₀]
  · by_cases h₁ : i.val = 1
    · simp [h₁]
      omega
    · simp [h₀, h₁]
      omega

/-- The order of the unit group of GF(4) gives a nontrivial cubic root of unity. -/
theorem cubic_root :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ ω : GaloisField 2 2, ω ≠ 1 ∧ ω ^ 3 = 1 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  let : Fintype K := Fintype.ofFinite K
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card, show Nat.card K = 2 ^ 2 from GaloisField.card 2 2 (by decide)]
    norm_num
  have hu : (3 : ℕ) ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units, hc]
  obtain ⟨u, hu_order⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) 3 hu
  refine ⟨(u : K), ?_, ?_⟩
  · intro h
    have he : u = 1 := Units.ext h
    simp [he] at hu_order
  · have h := pow_orderOf_eq_one u
    rw [hu_order] at h
    exact congrArg Units.val h

end Agafonov.Closing.ModThree
