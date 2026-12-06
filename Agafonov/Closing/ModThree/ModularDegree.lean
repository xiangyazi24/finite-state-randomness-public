/-
Adapted from formalcs/circuit-complexity by Saint Wesonga and contributors
under the Apache License 2.0. This copy changes namespaces and proof code.
See the third-party notice (docs/THIRD-PARTY.md in the public library) for the license.
-/
module
public import Agafonov.Closing.ModThree.BooleanDegree
public import Agafonov.Closing.ModThree.MultilinearMonomialCount
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

namespace Agafonov.Closing.ModThree

open scoped FinsetFamily

/-!
# Low-degree polynomial disagreement with modular counting

Adapted from formalcs/circuit-complexity (Apache License 2.0).

This file states the low-degree polynomial lower bound for the residue-class
functions `MOD_{r,i}`.  Boolean inputs are represented by functions
`Fin n → Bool`, and a family indexed by `Fin r` represents
`F₀, …, Fᵣ₋₁`.
-/


variable {K : Type*} [Field K]

/-- The indicator of inputs of Hamming weight congruent to `i` modulo `r`. -/
def modIndicator {n r : ℕ} (i : Fin r) (x : Fin n → Bool) : K :=
  if (∑ j, (x j).toNat) % r = i then 1 else 0

/-- Modulo-class indicators cannot all agree with degree-`d` functions off
a set smaller than one tenth of the cube when `d ≤ √n`. -/
theorem modIndicators_error_card
    {r n d : ℕ} (hr : 0 < r) (hn : 9_000_000 < n)
    (ω : K) (hω_ne : ω ≠ 1) (hω_pow : ω ^ r = 1)
    (F : Fin r → ((Fin n → Bool) → K)) (E : Finset (Fin n → Bool))
    (hF : ∀ i, F i ∈ degreeSpace (K := K) (Fin n) d)
    (hd : (d : ℝ) ≤ Real.sqrt n)
    (hagree : ∀ i x, x ∉ E → F i x = modIndicator i x) :
    2 ^ n ≤ 10 * E.card := by
  classical
  have hω_zero : ω ≠ 0 := by
    intro hω_zero
    subst ω
    simp [zero_pow (Nat.ne_of_gt hr)] at hω_pow
  have hn_large : 9_000_000 ≤ n := by omega
  let q : ℝ := (n : ℝ) / 2 - Real.sqrt n / 2
  let a : ℕ := Nat.ceil q - 1
  let P : (Fin n → Bool) → K := ∑ i : Fin r, ω ^ (i : ℕ) • F i
  have hP_degree : P ∈ degreeSpace (K := K) (Fin n) d :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hF i)
  have hcharacter (x : Fin n → Bool) :
      twist ω (1 : (Fin n → Bool) → K) x =
        ω ^ (∑ j, (x j).toNat) := by
    simp only [twist, Pi.one_apply, mul_one]
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    cases x j <;> simp
  have hpow_mod (m : ℕ) : ω ^ (m % r) = ω ^ m := by
    nth_rw 2 [← Nat.mod_add_div m r]
    rw [pow_add, pow_mul, hω_pow, one_pow, mul_one]
  have hP_agrees (x : Fin n → Bool) (hx : x ∉ E) :
      P x = twist ω (1 : (Fin n → Bool) → K) x := by
    let residue : Fin r := ⟨(∑ j, (x j).toNat) % r, Nat.mod_lt _ hr⟩
    have hP_residue : P x = ω ^ (residue : ℕ) := by
      simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single residue]
      · rw [hagree residue x hx]
        simp [modIndicator, residue]
      · intro i _ hi
        rw [hagree i x hx]
        have hne : (∑ j, (x j).toNat) % r ≠ (i : ℕ) := by
          intro heq
          exact hi (Fin.ext heq.symm)
        simp [modIndicator, hne]
      · simp
    rw [hP_residue, hcharacter, show (residue : ℕ) =
      (∑ j, (x j).toNat) % r by rfl, hpow_mod]
  have hq_nonneg : 0 ≤ q := by
    have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hsqrt_le : Real.sqrt n ≤ n := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.sqrt_nonneg n]
    dsimp [q]
    linarith
  have ha_lt : (a : ℝ) < q := by
    have hceil := Nat.ceil_lt_add_one hq_nonneg
    have hceil_pos : 0 < Nat.ceil q := by
      rw [Nat.ceil_pos]
      dsimp [q]
      have hnR : (9_000_000 : ℝ) ≤ n := by exact_mod_cast hn_large
      have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg n]
    have hsub : Nat.ceil q - 1 + 1 = Nat.ceil q := by omega
    have hsub_real : ((Nat.ceil q - 1 : ℕ) : ℝ) + 1 = Nat.ceil q := by
      exact_mod_cast hsub
    dsimp [a]
    linarith
  have hdegree_rank : a + (d + a) < n := by
    have hreal : (a : ℝ) + ((d : ℝ) + a) < n := by
      dsimp [q] at ha_lt
      linarith
    exact_mod_cast hreal
  have hrank := lowDegreeMonomials_card_le_error
    (K := K) ω hω_zero hω_ne d a P hP_degree
    E hP_agrees (by simpa using hdegree_rank)
  let A : Finset (Finset (Fin n)) := lowDegreeMonomials n
  let B : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun s ↦ s.card ≤ a
  have hcompl_to_B : ∀ s ∈ Aᶜ, (sᶜ) ∈ B := by
    intro s hs
    have hs_high : (n : ℝ) / 2 + Real.sqrt n / 2 < (s.card : ℝ) := by
      simpa [A, lowDegreeMonomials] using hs
    have hcard_sum : s.card + sᶜ.card = n := by
      simpa only [Fintype.card_fin] using Finset.card_add_card_compl s
    have hscomp_lt : (sᶜ.card : ℝ) < q := by
      have hcast : (s.card : ℝ) + (sᶜ.card : ℝ) = n := by exact_mod_cast hcard_sum
      dsimp [q]
      linarith
    have hscomp_ceil : sᶜ.card < Nat.ceil q := by
      exact_mod_cast (lt_of_lt_of_le hscomp_lt (Nat.le_ceil q))
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [a]
    omega
  have hcompl_card : (Aᶜ).card ≤ B.card := by
    let e : (↑(Aᶜ)) ↪ (↑B) :=
      ⟨fun s ↦ ⟨s.1ᶜ, hcompl_to_B s.1 s.2⟩, by
        intro s t hst
        apply Subtype.ext
        simpa using congrArg (fun u : Finset (Fin n) ↦ uᶜ) (Subtype.ext_iff.mp hst)⟩
    simpa only [Fintype.card_coe] using
      Fintype.card_le_of_injective e e.injective
  have hB_rank : B.card ≤ E.card := by
    have hBcard : B.card = Fintype.card {s : Finset (Fin n) // s.card ≤ a} := by
      simp [B, Fintype.card_subtype]
    rw [hBcard]
    exact hrank
  have htotal : 2 ^ n ≤ A.card + E.card := by
    have hcard_compl := Finset.card_compl A
    have hcard_univ : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp
    rw [hcard_univ] at hcard_compl
    omega
  have hA_real := lowDegreeMonomials_card_le n hn_large
  have htotal_real : (2 : ℝ) ^ n ≤
      (A.card : ℝ) + (E.card : ℝ) := by
    exact_mod_cast htotal
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := by positivity
  have herror_real : (1 / 10 : ℝ) * (2 : ℝ) ^ n ≤
      (E.card : ℝ) := by
    change ((A.card : ℝ) ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ n) at hA_real
    nlinarith
  exact_mod_cast (show (2 : ℝ) ^ n ≤
    10 * (E.card : ℝ) by nlinarith)


end Agafonov.Closing.ModThree
