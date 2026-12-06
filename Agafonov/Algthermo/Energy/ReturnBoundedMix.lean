module
public import Agafonov.Algthermo.Energy.ReturnTupleUngrouping
public import Agafonov.Algthermo.Energy.ReturnWindowCovariance
@[expose] public section

/-!
# Uniform expectation bounds and bounded return energies

This proves the bounded-mixture step in the variance argument following Theorem C.

The lower concatenation inequality in the variance criterion charges a
fixed cut cost on either side of a successful window. All unsuccessful
windows accumulate in the gap before the next success. The expected
number of successes in a fixed number of aligned iid windows is their
number times the mass of the specified word.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- Each successful block contributes its energy less two cut costs.
The arbitrary initial list is part of the first gap. -/
theorem returnMix_count_lower {Ω : Type*} (F : List Ω → ℝ) (K : ℝ)
    (hlo : ∀ u w, F u + F w - K ≤ F (u ++ w))
    (h0 : ∀ u, 0 ≤ F u) (W : List Ω) (G : List (List Ω)) (P : List Ω) :
    (F W - 2 * K) * (G.map (returnWindowIndicator (fun w => w = W))).sum ≤
      F (P ++ G.flatten) := by
  classical
  induction G generalizing P with
  | nil =>
      simpa only [List.map_nil, List.sum_nil, List.flatten_nil, List.append_nil, mul_zero] using h0 P
  | cons w G ih =>
      by_cases hw : w = W
      · subst w
        have hOne : returnWindowIndicator (fun w => w = W) W = 1 := by
          simp [returnWindowIndicator]
        have htail := ih []
        rw [List.nil_append] at htail
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, hOne, mul_add, mul_one]
        linarith only [htail, h0 P, hlo P (W ++ G.flatten), hlo W G.flatten]
      · have hZero : returnWindowIndicator (fun w => w = W) w = 0 := by
          simp only [returnWindowIndicator, ite_eq_right hw]
        simpa only [List.map_cons, List.sum_cons, List.flatten_cons, hZero, zero_add,
          List.append_assoc] using ih (P ++ w)

/-- The counted windows are literal equality tests on the grouped slots. -/
theorem returnMix_grouped_count_lower {Ω : Type*} {n p : ℕ} (F : List Ω → ℝ) (K : ℝ)
    (hlo : ∀ u w, F u + F w - K ≤ F (u ++ w))
    (h0 : ∀ u, 0 ≤ F u) (U : Fin p → Ω) (Y : Fin n → Fin p → Ω) :
    (F (List.ofFn U) - 2 * K) * (∑ i, returnWindowIndicator (fun Y => Y i = U) Y) ≤
      F (List.ofFn (returnTupleUngrouping n p Y)) := by
  classical
  have hI (z : Fin p → Ω) :
      returnWindowIndicator (fun w => w = List.ofFn U) (List.ofFn z) =
        returnWindowIndicator (fun z => z = U) z := by
    by_cases hz : z = U
    · simp [returnWindowIndicator, hz]
    · have hn : List.ofFn z ≠ List.ofFn U := fun h => hz (List.ofFn_injective h)
      simp only [returnWindowIndicator, ite_eq_right hn, ite_eq_right hz]
  rw [returnTupleUngrouping_ofFn]
  have h := returnMix_count_lower F K hlo h0 (List.ofFn U) (List.ofFn fun i => List.ofFn (Y i)) []
  simp only [List.nil_append, List.map_ofFn, List.sum_ofFn, Function.comp_apply] at h
  have hsum :
      (∑ i, returnWindowIndicator (fun Y => Y i = U) Y) =
        ∑ i, returnWindowIndicator (fun w => w = List.ofFn U) (List.ofFn (Y i)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (hI (Y i)).symm
  rw [hsum]
  exact h

/-- A nonnegative observable with a lower cut bound and uniformly bounded
iid expectations is bounded by twice the cut allowance on every word
whose coordinates have positive mass. -/
theorem returnMix_le_two_mul_of_expectation {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (F : List Ω → ℝ) (K : ℝ)
    (hlo : ∀ u w, F u + F w - K ≤ F (u ++ w))
    (h0 : ∀ u, 0 ≤ F u)
    (hs : ∀ n : ℕ, Summable (fun y : Fin n → Ω => plantingTupleWeight Q y * F (List.ofFn y)))
    (hE : ∀ n : ℕ, (∑' y : Fin n → Ω, plantingTupleWeight Q y * F (List.ofFn y)) ≤ K)
    (W : List Ω) (hpos : ∀ x ∈ W, 0 < Q.mass x) :
    F W ≤ 2 * K := by
  classical
  by_contra hneg
  let p := W.length
  let U : Fin p → Ω := W.get
  have hU : List.ofFn U = W := List.ofFn_get W
  let D := F W - 2 * K
  have hD : 0 < D := sub_pos.mpr (lt_of_not_ge hneg)
  let P := plantingIIDTupleLaw Q hℓ p
  have hP : 0 < P.mass U := by
    change 0 < ∏ i, Q.mass (U i)
    apply Finset.prod_pos
    intro i _
    apply hpos
    rw [← hU]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (P.mass U * D))
  have hstrict : K < (n : ℝ) * (P.mass U * D) := (div_lt_iff₀ (mul_pos hP hD)).mp hn
  let e : (Fin n → Fin p → Ω) ≃ (Fin (n * p) → Ω) := returnTupleUngrouping n p
  let C : (Fin n → Fin p → Ω) → ℝ := fun y => ∑ i, returnWindowIndicator (fun z => z i = U) y
  let G : (Fin n → Fin p → Ω) → ℝ :=
    fun y => plantingTupleWeight P y * F (List.ofFn (e y))
  have hWeight (Y : Fin n → Fin p → Ω) : plantingTupleWeight P Y = plantingTupleWeight Q (e Y) :=
    returnTupleUngrouping_prod Q.mass Y
  have hG : Summable G := by
    have h := e.summable_iff.mpr (hs (n * p))
    simpa only [Function.comp_def, ← hWeight, G] using h
  have hMean : (∑' Y, G Y) ≤ K := by
    have h := e.tsum_eq (fun y => plantingTupleWeight Q y * F (List.ofFn y))
    have he : (∑' Y, G Y) =
        ∑' y : Fin (n * p) → Ω, plantingTupleWeight Q y * F (List.ofFn y) := by
      simpa only [G, ← hWeight] using h
    rw [he]
    exact hE (n * p)
  have hC : HasSum (fun Y => plantingTupleWeight P Y * C Y) ((n : ℝ) * P.mass U) := by
    have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => returnWindow_iid_event_hasSum P i U)
    simpa only [C, Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hsum
  have hCut (Y : Fin n → Fin p → Ω) : D * C Y ≤ F (List.ofFn (e Y)) := by
    simpa only [D, C, e, hU] using returnMix_grouped_count_lower F K hlo h0 U Y
  have hscaled := hC.mul_left D
  have hle : D * ((n : ℝ) * P.mass U) ≤ ∑' Y, G Y := by
    rw [← hscaled.tsum_eq]
    apply hscaled.summable.tsum_le_tsum _ hG
    intro Y
    change D * (plantingTupleWeight P Y * C Y) ≤ plantingTupleWeight P Y * F (List.ofFn (e Y))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hCut Y) (plantingTupleWeight_nonneg P Y)
  have hle' : (n : ℝ) * (P.mass U * D) ≤ K := by
    calc
      _ = D * ((n : ℝ) * P.mass U) := by ring
      _ ≤ _ := hle.trans hMean
  exact (not_lt_of_ge hle') hstrict

/-- A length bound supplies the summability for the uniform expectation
criterion. -/
theorem returnMix_le_two_mul_of_lengthBound {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (F : List Ω → ℝ) (K : ℝ)
    (hlo : ∀ u w, F u + F w - K ≤ F (u ++ w))
    (h0 : ∀ u, 0 ≤ F u) (hF : PlantingLengthBound ℓ F)
    (hE : ∀ n : ℕ, (∑' y : Fin n → Ω, plantingTupleWeight Q y * F (List.ofFn y)) ≤ K)
    (W : List Ω) (hpos : ∀ x ∈ W, 0 < Q.mass x) :
    F W ≤ 2 * K :=
  returnMix_le_two_mul_of_expectation Q hℓ F K hlo h0
    (fun n => (plantingWeightedExpect_iid_hasSum Q n F hF).2.summable) hE W hpos


end Agafonov.Algthermo.Energy
