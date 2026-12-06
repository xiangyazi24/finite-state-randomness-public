module
public import Agafonov.Algthermo.Order.SmallPrimeSquareParts
@[expose] public section

/-!
# Second moments of shifted multiplicative prime signs

In the random construction for item 7, Theorem 2, a large prime
appearing to odd order in one shifted factor forces a partner to
hit a multiple of that prime. The remaining starts have a small-prime
squarefree part and are bounded by the finite Euler product estimate.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The independent law of all the prime bits. -/
def primeBitMeasure : Measure (ℕ → Fin 2) :=
  Measure.infinitePi (fun _ => fairBitLaw)

/-- The independent prime bits carry a probability measure. -/
instance primeBitMeasure_probability : IsProbabilityMeasure primeBitMeasure := by
  unfold primeBitMeasure
  infer_instance

private def shiftedIntegerProduct (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ s ∈ S, (n+s+1)

/-- A product of signed letters at the prescribed positive shifts. -/
def primeShiftMoment (S : Finset ℕ) (n : ℕ) (z : ℕ → Fin 2) : ℝ :=
  ∏ s ∈ S, kernelLetterSign (primeBitTape z (n+s+1))

private theorem primeShiftMoment_eq (S : Finset ℕ) (n : ℕ) (z : ℕ → Fin 2) :
    primeShiftMoment S n z = kernelLetterSign (primeBitTape z (shiftedIntegerProduct S n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primeShiftMoment, shiftedIntegerProduct, primeBitTape, kernelLetterSign]
  | insert s S hs ih =>
    rw [primeShiftMoment, shiftedIntegerProduct, Finset.prod_insert hs, Finset.prod_insert hs,
      primeBitTape_mul z (by omega) (Finset.prod_pos (fun t _ => by omega)), letterSign_add]
    exact congrArg (kernelLetterSign (primeBitTape z (n+s+1)) * ·) ih

private theorem measurable_primeSign (n : ℕ) :
    Measurable (fun z : ℕ → Fin 2 => kernelLetterSign (primeBitTape z n)) := by
  simp only [primeBitTape_sign]
  exact Finset.measurable_prod _ fun p _ =>
    ((measurable_of_finite kernelLetterSign).comp (measurable_pi_apply p)).pow_const _

private theorem abs_primeSign (z : ℕ → Fin 2) (n : ℕ) :
    |kernelLetterSign (primeBitTape z n)| = 1 := by
  unfold kernelLetterSign
  split_ifs <;> norm_num

private theorem primeShiftMoment_integrable_mul (S : Finset ℕ) (n m : ℕ) :
    Integrable (fun z => primeShiftMoment S n z * primeShiftMoment S m z) primeBitMeasure := by
  simp_rw [primeShiftMoment_eq]
  apply Integrable.of_bound
    ((measurable_primeSign _).mul (measurable_primeSign _)).aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by
    change |kernelLetterSign (primeBitTape z (shiftedIntegerProduct S n)) *
      kernelLetterSign (primeBitTape z (shiftedIntegerProduct S m))| ≤ 1
    simp only [abs_mul, abs_primeSign, mul_one, le_refl]

private theorem shiftedIntegerProduct_pos (S : Finset ℕ) (n : ℕ) :
    0 < shiftedIntegerProduct S n := Finset.prod_pos fun _ _ => by omega

private theorem primeShiftMoment_mul_integral_le (S : Finset ℕ) (n m : ℕ) :
    (∫ z, primeShiftMoment S n z * primeShiftMoment S m z ∂primeBitMeasure) ≤ 1 := by
  calc
    _ ≤ ∫ _ : ℕ → Fin 2, (1 : ℝ) ∂primeBitMeasure := by
      apply integral_mono (primeShiftMoment_integrable_mul S n m) (integrable_const _)
      intro z
      calc
        _ ≤ |primeShiftMoment S n z * primeShiftMoment S m z| := le_abs_self _
        _ = 1 := by simp only [primeShiftMoment_eq, abs_mul, abs_primeSign, mul_one]
    _ = _ := by simp

private theorem shift_factorization_odd {S : Finset ℕ} {W : ℕ}
    (hS : ∀ s ∈ S, s ≤ W) {s : ℕ} (hs : s ∈ S) {p n : ℕ}
    (hlarge : W < p) (hodd : Odd ((n+s+1).factorization p)) :
    Odd ((shiftedIntegerProduct S n).factorization p) := by
  have hd : p ∣ n+s+1 := by
    by_contra H
    exact (by decide : ¬ Odd (0 : ℕ)) (by
      simpa only [Nat.factorization_eq_zero_of_not_dvd H] using hodd)
  have hno (t : ℕ) (ht : t ∈ S.erase s) : ¬ p ∣ n+t+1 := by
    intro H
    have hne := (Finset.mem_erase.mp ht).1
    have hlo : t ≤ W := hS t (Finset.mem_erase.mp ht).2
    have hhi : s ≤ W := hS s hs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv : p ∣ s - t := by
        have hn' := Nat.dvd_sub hd H
        convert hn' using 1
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < s-t) hdiv
      omega
    · have hdiv : p ∣ t - s := by
        have hn' := Nat.dvd_sub H hd
        convert hn' using 1
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < t-s) hdiv
      omega
  unfold shiftedIntegerProduct
  rw [Nat.factorization_prod_apply (fun _ _ => by omega), ← Finset.sum_erase_add _ _ hs]
  have hzero : ∑ t ∈ S.erase s, (n+t+1).factorization p = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact Nat.factorization_eq_zero_of_not_dvd (hno t ht)
  rwa [hzero, zero_add]

private theorem primeShiftMoment_mul_integral_zero {S : Finset ℕ} {W : ℕ}
    (hS : ∀ s ∈ S, s ≤ W) {s : ℕ} (hs : s ∈ S) {p n m : ℕ}
    (hlarge : W < p) (hodd : Odd ((n+s+1).factorization p))
    (hm : ∀ t ∈ S, ¬ p ∣ m+t+1) :
    (∫ z, primeShiftMoment S n z * primeShiftMoment S m z ∂primeBitMeasure) = 0 := by
  have h0 : (shiftedIntegerProduct S m).factorization p = 0 := by
    unfold shiftedIntegerProduct
    rw [Nat.factorization_prod_apply (fun _ _ => by omega)]
    exact Finset.sum_eq_zero (fun t ht => Nat.factorization_eq_zero_of_not_dvd (hm t ht))
  have H : Odd ((shiftedIntegerProduct S n * shiftedIntegerProduct S m).factorization p) := by
    rw [Nat.factorization_mul (shiftedIntegerProduct_pos S n).ne' (shiftedIntegerProduct_pos S m).ne',
      Finsupp.add_apply, h0, add_zero]
    exact shift_factorization_odd hS hs hlarge hodd
  simp_rw [primeShiftMoment_eq, ← letterSign_add,
    ← primeBitTape_mul _ (shiftedIntegerProduct_pos S n) (shiftedIntegerProduct_pos S m)]
  exact primeBitTape_mean_of_odd_exponent _ p H

private theorem count_shifted_multiples_le {N W p s : ℕ} (hW : s ≤ W) :
    ((Finset.range N).filter (fun m => p ∣ m+s+1)).card ≤ (N + W) / p := by
  rw [← Nat.card_multiples (N+W) p]
  apply Finset.card_le_card_of_injOn (fun m => m+s)
  · intro m hm
    obtain ⟨hm, hdiv⟩ := Finset.mem_filter.mp hm
    have hm' : m < N := Finset.mem_range.mp hm
    have hms : m + s < N + W := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hms, hdiv⟩
  · intro a _ b _ he
    exact Nat.add_right_cancel he

/-- The square moment for a nonempty shifted product is controlled
by the exceptional starts and large-prime multiples. -/
theorem primeShiftMoment_second_le {S : Finset ℕ} {s W K N : ℕ}
    (hs : s ∈ S) (hS : ∀ t ∈ S, t ≤ W) (hK : W < K) :
    (∫ z, (∑ n ∈ Finset.range N, primeShiftMoment S n z)^2 ∂primeBitMeasure) ≤
      (N : ℝ) * (Real.sqrt (N+W) * Real.exp (2 * Real.sqrt K)) +
        (N : ℝ) * S.card * ((N+W : ℝ) / K) := by
  let bad (n : ℕ) := ∀ p, p.Prime → Odd ((n+s+1).factorization p) → p < K
  let R := Finset.range N
  let C (n m : ℕ) := ∫ z, primeShiftMoment S n z * primeShiftMoment S m z ∂primeBitMeasure
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hC (n : ℕ) : ∑ m ∈ R, C n m ≤ if bad n then (N : ℝ) else S.card * ((N+W : ℝ) / K) := by
    by_cases hn : bad n
    · rw [ite_eq_left hn]
      exact (Finset.sum_le_sum (fun m _ => primeShiftMoment_mul_integral_le S n m)).trans_eq (by simp [R])
    · rw [ite_eq_right hn]
      obtain ⟨p, _, ho, hpk⟩ : ∃ p, p.Prime ∧ Odd ((n+s+1).factorization p) ∧ K ≤ p := by
        by_contra hex
        apply hn
        intro p hp ho
        exact lt_of_not_ge (fun hkp => hex ⟨p, hp, ho, hkp⟩)
      let hit (m : ℕ) := ∃ t ∈ S, p ∣ m+t+1
      have hpoint (m : ℕ) : C n m ≤ if hit m then 1 else 0 := by
        by_cases hm : hit m
        · rw [ite_eq_left hm]
          exact primeShiftMoment_mul_integral_le S n m
        · rw [ite_eq_right hm]
          exact le_of_eq (primeShiftMoment_mul_integral_zero hS hs (hK.trans_le hpk) ho
            (fun t ht hdiv => hm ⟨t, ht, hdiv⟩))
      have hhit : (R.filter hit).card ≤ S.card * ((N+W) / p) := by
        have he : R.filter hit = S.biUnion (fun t => R.filter (fun m => p ∣ m+t+1)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_biUnion, hit]
          exact ⟨fun ⟨hm, t, ht, hd⟩ => ⟨t, ht, hm, hd⟩, fun ⟨t, ht, hm, hd⟩ => ⟨hm, t, ht, hd⟩⟩
        calc
          _ ≤ ∑ t ∈ S, (R.filter (fun m => p ∣ m+t+1)).card := by
            rw [he]
            exact Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ S, (N+W) / p := Finset.sum_le_sum (fun t ht => count_shifted_multiples_le (hS t ht))
          _ = _ := by simp
      calc
        _ ≤ ((R.filter hit).card : ℝ) := by
          rw [← Finset.sum_boole hit R]
          exact Finset.sum_le_sum (fun m _ => hpoint m)
        _ ≤ (S.card : ℝ) * (((N+W) / p : ℕ) : ℝ) := by exact_mod_cast hhit
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hcast : (((N + W) / p : ℕ) : ℝ) ≤ (N + W : ℝ) / p := by
            simpa only [Nat.cast_add] using (Nat.cast_div_le (α := ℝ) (m := N + W) (n := p))
          exact hcast.trans (div_le_div_of_nonneg_left (by positivity) hKpos (by exact_mod_cast hpk))
  have hbad : ((R.filter bad).card : ℝ) ≤ Real.sqrt (N+W) * Real.exp (2 * Real.sqrt K) := by
    let B := (Finset.Icc 1 (N + W)).filter fun n =>
      ∀ p, p.Prime → Odd (n.factorization p) → p < K
    have hcard : (R.filter bad).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => n + s + 1)
      · intro n hn
        obtain ⟨hn, hb⟩ := Finset.mem_filter.mp hn
        have hn' : n < N := Finset.mem_range.mp hn
        have hspan : s ≤ W := hS s hs
        have hlo : 1 ≤ n + s + 1 := by omega
        have hhi : n + s + 1 ≤ N + W := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hb⟩
      · intro a _ b _ H
        change a + s + 1 = b + s + 1 at H
        omega
    calc
      _ ≤ (B.card : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := by simpa only [B, Nat.cast_add] using small_prime_square_part_count (N + W) K
  have hExp : (∫ z, (∑ n ∈ R, primeShiftMoment S n z)^2 ∂primeBitMeasure) =
      ∑ n ∈ R, ∑ m ∈ R, C n m := by
    have hsq (z : ℕ → Fin 2) : (∑ n ∈ R, primeShiftMoment S n z) ^ 2 =
        ∑ n ∈ R, ∑ m ∈ R, primeShiftMoment S n z * primeShiftMoment S m z := by
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp only [hsq]
    rw [integral_finsetSum R (fun n _ =>
      integrable_finsetSum R (fun m _ => primeShiftMoment_integrable_mul S n m))]
    apply Finset.sum_congr rfl
    intro n _
    exact integral_finsetSum R (fun m _ => primeShiftMoment_integrable_mul S n m)
  rw [hExp]
  calc
    _ ≤ ∑ n ∈ R, if bad n then (N : ℝ) else S.card * ((N+W : ℝ) / K) :=
      Finset.sum_le_sum (fun n _ => hC n)
    _ = ((R.filter bad).card : ℝ) * N + ((R.filter (fun n => ¬bad n)).card : ℝ) *
        ((S.card : ℝ) * ((N+W : ℝ) / K)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := by
      have hgood : ((R.filter (fun n => ¬bad n)).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
      calc
        _ ≤ (Real.sqrt (N+W) * Real.exp (2 * Real.sqrt K)) * (N : ℝ) +
            (N : ℝ) * ((S.card : ℝ) * ((N+W : ℝ) / K)) :=
          add_le_add (mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg N))
            (mul_le_mul_of_nonneg_right hgood (by positivity))
        _ = _ := by ring

end

end Agafonov.Algthermo.Order
