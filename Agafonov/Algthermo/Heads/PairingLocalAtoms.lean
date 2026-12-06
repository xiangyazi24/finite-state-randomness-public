module
public import Agafonov.Algthermo.Heads.PairingActiveSigns
public import Agafonov.Algthermo.Heads.FairCountAtoms
public import Agafonov.Algthermo.Heads.StoppedReplayMass
@[expose] public section

/-!
# Local atoms of the pairing walk

For the lag occupation proof of the adaptive three-head separation
(§5), reveal the initial excursion word before adding auxiliary fair
signs at the unit excursions. A point event of the resulting walk is
then one binomial atom, except on the small event with too few signs.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem resampledPairing_displacement {n : ℕ}
    (w : Fin n → PairingExcursion) (b : Fin n → Fin 2) :
    let S := (Finset.univ : Finset (Fin n)).filter (fun i => pairingUnitExcursion (w i))
    let a : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let base := ∑ i, if pairingUnitExcursion (w i) then (-1 : ℤ) else (w i).displacement
    (∑ i, (pairingSignExchange (w i,b i)).1.displacement) =
      base+2*(finiteOneCount (fun i => b (a i).val) : ℤ) := by
  intro S a base
  have he (i : Fin n) :
      (pairingSignExchange (w i,b i)).1.displacement =
        (if pairingUnitExcursion (w i) then (-1 : ℤ) else (w i).displacement) +
        2*(if pairingUnitExcursion (w i) then ((b i).val : ℤ) else 0) := by
    rw [pairingSignExchange_displacement]
    split <;> simp_all
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
  congr 2
  change (∑ i ∈ S, ((b i).val : ℤ)) = _
  calc
    _ = ∑ i : S, ((b i.val).val : ℤ) := by rw [← Finset.sum_attach S]; rfl
    _ = ∑ j : Fin S.card, ((b (a j).val).val : ℤ) :=
      (a.sum_comp (fun i : S => ((b i.val).val : ℤ))).symm
    _ = _ := by
      have hf {d : ℕ} (v : Fin d → Fin 2) : (∑ j, ((v j).val : ℤ)) = (finiteOneCount v : ℤ) := by
        unfold finiteOneCount
        rw [Finset.card_filter,Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        generalize v j = c
        fin_cases c <;> norm_num
      exact hf (fun j => b (a j).val)

private theorem resampledPairing_atom_le {n : ℕ} (w : Fin n → PairingExcursion) (y : ℤ) :
    rootTestFraction (fun b => (∑ i, (pairingSignExchange (w i,b i)).1.displacement) = y) ≤
      ENNReal.ofReal (Real.sqrt (2/(pairingSignCount w+1 : ℝ))) := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => pairingUnitExcursion (w i))
  let a : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let base := ∑ i, if pairingUnitExcursion (w i) then (-1 : ℤ) else (w i).displacement
  let P : Set (Fin n → Fin 2) := Set.univ
  let test (b : Fin n → Fin 2) := (∑ i, (pairingSignExchange (w i,b i)).1.displacement) = y
  have hP (x z : Fin n → Fin 2) (_ : ∀ i ∈ (∅ : Finset (Fin n)), x i = z i) :
      x ∈ P ↔ z ∈ P := Iff.rfl
  have hm : fairRootLaw (Fin n) {b | test b} = rootTestFraction test := by
    simpa only [P,Set.univ_inter,measure_univ,one_mul,id,rootTestFraction] using
      fairRoot_finiteEvent_test ∅ P hP id (fun _ _ h => h) (fun i => Finset.notMem_empty i) test
  rw [← hm]
  have he : {b | test b} =
      {b : Fin n → Fin 2 | base+2*(finiteOneCount (fun j => b (a j).val) : ℤ) = y} := by
    ext b
    simp only [Set.mem_ofPred_eq,test,resampledPairing_displacement,S,a,base]
  rw [he]
  exact fairRoot_linear_count_atom_le (fun j => (a j).val)
    (fun _ _ h => a.injective (Subtype.ext h)) base 2 y (by norm_num)

/-- The product weight of any point displacement event is bounded
by the binomial atom at a deterministic cutoff and an exponential
lower-tail error. -/
theorem pairingDisplacement_word_atom (n : ℕ) (y : ℤ) :
    (∑' w : Fin n → PairingExcursion, if (∑ i, (w i).displacement) = y
      then ∏ i, pairingExcursionWeight (w i) else 0) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ)/((n/16+1 : ℕ) : ℝ)))+
        ENNReal.ofReal (Real.exp (-(n : ℝ)/16)) := by
  let K := n/16
  let A := ENNReal.ofReal (Real.sqrt ((2 : ℝ)/((K+1 : ℕ) : ℝ)))
  let W (w : Fin n → PairingExcursion) := ∏ i, pairingExcursionWeight (w i)
  let P (w : Fin n → PairingExcursion) := (∑ i, (w i).displacement) = y
  let T (w : Fin n → PairingExcursion) (b : Fin n → Fin 2) :=
    P (fun i => (pairingSignExchange (w i,b i)).1)
  have hW : (∑' w, W w) = 1 := by
    rw [show (∑' w, W w) = (∑' a, pairingExcursionWeight a)^n from finiteWordWeights_tsum _ n,
      pairingExcursionWeight_tsum,one_pow]
  have hB (w : Fin n → PairingExcursion) : rootTestFraction (T w) ≤
      A+(if pairingSignCount w < K then 1 else 0) := by
    by_cases hw : pairingSignCount w < K
    · have h₁ : rootTestFraction (T w) ≤ 1 := by
        have hf (test : (Fin n → Fin 2) → Prop) : rootTestFraction test ≤ 1 := by
          unfold rootTestFraction
          have hcard := Finset.card_le_card (Finset.filter_subset test
            (Finset.univ : Finset (Fin n → Fin 2)))
          have hcast : ((Finset.univ.filter test).card : ℝ≥0∞) ≤
              ((Finset.univ : Finset (Fin n → Fin 2)).card : ℝ≥0∞) := Nat.cast_le.mpr hcard
          refine (mul_le_mul_left hcast (((2 : ℝ≥0∞)⁻¹)^n)).trans_eq ?_
          rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
            Nat.cast_pow,Nat.cast_two,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
        exact hf (T w)
      exact h₁.trans (by simp [hw])
    · have hK : (K+1 : ℝ) ≤ (pairingSignCount w+1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.le_of_not_gt hw)
      have hR := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hK
      simpa only [ite_eq_right hw,add_zero,A,Nat.cast_add,Nat.cast_one] using
        (resampledPairing_atom_le w y).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hR))
  calc
    _ = ∑' w : Fin n → PairingExcursion, W w*(if P w then 1 else 0) := by
      apply tsum_congr
      intro w
      change (if P w then W w else 0) = _
      by_cases hw : P w <;> simp [hw]
    _ = ∑' w : Fin n → PairingExcursion, W w*rootTestFraction (T w) := by
      have h := finiteWordWeights_resample pairingExcursionWeight pairingSignExchange
        pairingSignExchange_weight n (fun w => if P w then 1 else 0)
      have he (w : Fin n → PairingExcursion) :
          (∑ b : Fin n → Fin 2, if T w b then (1 : ℝ≥0∞) else 0) *
            ((2 : ℝ≥0∞)⁻¹)^n = rootTestFraction (T w) := by
        rw [rootTestFraction,Finset.card_filter,Nat.cast_sum]
        simp [T]
      simpa only [W,T,he] using h.symm
    _ ≤ ∑' w : Fin n → PairingExcursion, W w*(A+(if pairingSignCount w < K then 1 else 0)) :=
      tsum_le_tsum (fun w => mul_le_mul_right (hB w) (W w))
    _ ≤ _ := by
      simp_rw [mul_add,tsum_add,ENNReal.tsum_mul_right,hW,one_mul,mul_ite,mul_one,mul_zero]
      exact add_le_add_right (pairingSignCount_lower_tail n) _

end
end Agafonov.Algthermo.Heads
