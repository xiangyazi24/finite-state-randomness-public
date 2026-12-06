module
public import Agafonov.Closing.ModThree.CircuitApproximation
public import Agafonov.Closing.ModThree.ModularDegree
public import Agafonov.Closing.ModThree.ModularParameters
@[expose] public section

/-!
# The nonuniform AC⁰ lower bound for MOD3

The Razborov–Smolensky argument compares a low-degree approximation over
characteristic two with the cubic character on a Boolean cube over GF(4).
-/

namespace Agafonov.Closing.ModThree

open Agafonov.FSD

private theorem residueInput_degree {K : Type*} [Field K] {n : ℕ} (i : Fin 3)
    (j : Fin (n + 2)) :
    (fun x => bitValue (K := K) (residueInput i x j)) ∈ degreeSpace (K := K) (Fin n) 1 := by
  refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun a => ?_) j') j
  · simpa only [residueInput, Fin.cons_zero] using
      (constant_mem_degreeSpace (α := Fin n) (bitValue (K := K) (decide (i.val ≠ 0))) 1)
  · simpa only [residueInput, Fin.cons_succ, Fin.cons_zero] using
      (constant_mem_degreeSpace (α := Fin n) (bitValue (K := K) (decide (i.val = 1))) 1)
  · exact coordinate_mem_degreeSpace a

/-- No fixed-depth polynomial-size family of the repository's Boolean
circuits recognizes divisibility by three of the Hamming weight. -/
theorem modThree_nonuniform_lowerBound : ¬ NonuniformACZero modThreeLanguage := by
  rintro ⟨C, ⟨d, c, e, hc, hbounds⟩, hrecognizes⟩
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  obtain ⟨ω, hω, hωpow⟩ := cubic_root
  obtain ⟨k, hn, htd⟩ := exists_large_cube c e d
  let n := 2 ^ (2 * k)
  let t := (2 * k + 2) * e + 120 * c
  let D := C (n + 2)
  have ht : 1 ≤ t := by
    dsimp [t]
    omega
  have hscaled : 120 * D.size ≤ 2 ^ t := circuit_size_scaled c e k _ (hbounds (n + 2)).1
  have hdegree : (↑(t ^ d) : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (t ^ d) ^ 2 ≤ n := calc
      _ ≤ ((2 : ℕ) ^ k) ^ 2 := Nat.pow_le_pow_left htd 2
      _ = n := by rw [← pow_mul, Nat.mul_comm k 2]
    exact_mod_cast hsq
  choose p E hp herr he using fun i : Fin 3 =>
    exists_circuitApprox (K := K) D (residueInput i) t d ht (hbounds _).2 (residueInput_degree i)
  let bad := Finset.univ.biUnion E
  have hagree (i : Fin 3) (x : Fin n → Bool) (hx : x ∉ bad) : p i x = modIndicator i x := by
    rw [he i x (fun hh => hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hh⟩))]
    obtain ⟨v, hv, hok⟩ := hrecognizes (n + 2) (residueInput i x)
    have hv' := D.evaluation_unique _ hv (D.eval_evaluation _)
    rw [hv', residueInput_mod] at hok
    have hval : D.eval (residueInput i x) D.output =
        decide ((∑ j, (x j).toNat) % 3 = i.val) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hok.symm
    rw [hval]
    by_cases h : (∑ j, (x j).toNat) % 3 = i.val <;> simp [modIndicator, h]
  have hlower : 2 ^ n ≤ 10 * bad.card :=
    modIndicators_error_card (K := K) (by decide) hn ω hω hωpow p bad hp hdegree hagree
  have hupper : 2 ^ t * bad.card ≤ 3 * (D.size * 2 ^ n) := calc
    _ ≤ 2 ^ t * ∑ i, (E i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, 2 ^ t * (E i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin 3, D.size * 2 ^ n := Finset.sum_le_sum fun i _ => by simpa using herr i
    _ = _ := by simp
  have hprod : 120 * (D.size * 2 ^ n) ≤ 30 * (D.size * 2 ^ n) := calc
    _ = (120 * D.size) * 2 ^ n := by rw [Nat.mul_assoc]
    _ ≤ 2 ^ t * 2 ^ n := Nat.mul_le_mul_right _ hscaled
    _ ≤ 2 ^ t * (10 * bad.card) := Nat.mul_le_mul_left _ hlower
    _ = 10 * (2 ^ t * bad.card) := by ac_rfl
    _ ≤ 10 * (3 * (D.size * 2 ^ n)) := Nat.mul_le_mul_left _ hupper
    _ = _ := by rw [← Nat.mul_assoc]
  have hpos : 0 < D.size * 2 ^ n := Nat.mul_pos (Nat.zero_lt_of_lt D.output.isLt) (by positivity)
  exact (by decide : ¬ (120 : ℕ) ≤ 30) (Nat.le_of_mul_le_mul_right hprod hpos)

end Agafonov.Closing.ModThree

namespace Agafonov.FSD

/-- The frozen MOD3 nonuniform circuit lower bound. -/
theorem modThreeLowerBound_holds : modThreeLowerBoundStatement :=
  Agafonov.Closing.ModThree.modThree_nonuniform_lowerBound

end Agafonov.FSD
