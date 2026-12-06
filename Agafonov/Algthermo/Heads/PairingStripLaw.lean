module
public import Agafonov.Algthermo.Heads.PairingLagBands
public import Agafonov.Algthermo.Heads.PairingLocalAtoms
public import Agafonov.Algthermo.Heads.WeightedHitMoments
@[expose] public section

/-!
# Conditional lag-band counts for the pairing walk

In the occupation estimate of the adaptive three-head separation
(§5), one samples the signed excursion walk at the boundaries of
fixed-length words. At every sampled boundary, a translate of the
one-word atom estimate bounds the probability of a lag-band hit.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators ENNReal Classical

noncomputable section

/-- Product weight of a word containing a fixed number of excursions. -/
def pairingStrideWeight {d : ℕ} (v : Fin d → PairingExcursion) : ℝ≥0∞ :=
  ∏ i, pairingExcursionWeight (v i)

/-- Sum of signed increments in a fixed-length excursion word. -/
def pairingStrideDisplacement {d : ℕ} (v : Fin d → PairingExcursion) : ℤ :=
  ∑ i, (v i).displacement

/-- Uniform upper bound on the weight of a single signed atom. -/
def pairingStrideAtomBound (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt ((2 : ℝ)/((d/16+1 : ℕ) : ℝ)))+
    ENNReal.ofReal (Real.exp (-(d : ℝ)/16))

private theorem pairingStrideWeight_tsum (d : ℕ) :
    (∑' v : Fin d → PairingExcursion, pairingStrideWeight v) = 1 := by
  unfold pairingStrideWeight
  rw [finiteWordWeights_tsum,pairingExcursionWeight_tsum,one_pow]

/-- Given an arbitrary starting displacement, the weight of a lag
hit after the stride is bounded by the band width times the point bound. -/
theorem pairingStride_band_le (d z w : ℕ) (hw : 0 < w) (s : ℤ) :
    (∑' v : Fin d → PairingExcursion,
      if z ≤ Int.natAbs (4*(s+pairingStrideDisplacement v)+1) ∧
         Int.natAbs (4*(s+pairingStrideDisplacement v)+1) < z+4*w then pairingStrideWeight v else 0) ≤
      ((4*w : ℕ) : ℝ≥0∞)*pairingStrideAtomBound d := by
  let D := pairingLagCandidates z w
  let atom (x : ℤ) (v : Fin d → PairingExcursion) :=
    if pairingStrideDisplacement v = x-s then pairingStrideWeight v else 0
  have hA (x : ℤ) : (∑' v, atom x v) ≤ pairingStrideAtomBound d :=
    pairingDisplacement_word_atom d (x-s)
  calc
    _ ≤ ∑' v : Fin d → PairingExcursion, ∑ x ∈ D, atom x v := by
      apply tsum_le_tsum
      intro v
      change (if z ≤ Int.natAbs (4*(s+pairingStrideDisplacement v)+1) ∧
          Int.natAbs (4*(s+pairingStrideDisplacement v)+1) < z+4*w
        then pairingStrideWeight v else 0) ≤ ∑ x ∈ D, atom x v
      split
      · rename_i h
        have hm : s+pairingStrideDisplacement v ∈ D := pairingLag_mem_candidates h.1 h.2
        have he : atom (s+pairingStrideDisplacement v) v = pairingStrideWeight v := by
          simp [atom]
        rw [← he]
        exact Finset.single_le_sum (f := fun x : ℤ => atom x v)
          (fun _ _ => zero_le) hm
      · exact zero_le
    _ = ∑ x ∈ D, ∑' v, atom x v := by
      have hf (S : Finset ℤ) :
          (∑' v : Fin d → PairingExcursion, ∑ x ∈ S, atom x v) =
            ∑ x ∈ S, ∑' v, atom x v := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih =>
          simp only [Finset.sum_insert hx,tsum_add,ih]
      exact hf D
    _ ≤ ∑ _x ∈ D, pairingStrideAtomBound d := Finset.sum_le_sum (fun x _ => hA x)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.mpr (pairingLagCandidates_card z w hw)) _

/-- Test the lag after adding the next stride displacement to all
previous strides and a fixed initial signed displacement. -/
def pairingStrideHit {d : ℕ} (s : ℤ) (z w : ℕ)
    (past : List (Fin d → PairingExcursion)) (v : Fin d → PairingExcursion) : Bool :=
  let S := s+(past.map pairingStrideDisplacement).sum+pairingStrideDisplacement v
  decide (z ≤ Int.natAbs (4*S+1) ∧ Int.natAbs (4*S+1) < z+4*w)

/-- A fixed residue row of a lag-band count obeys an exponential
upper tail. The starting displacement may be arbitrary. -/
theorem pairingStride_count_tail (d z w : ℕ) (hw : 0 < w) (s : ℤ) (m K : ℕ) :
    (∑' v : Fin m → Fin d → PairingExcursion,
      if K ≤ causalHitCount (pairingStrideHit s z w) [] (List.ofFn v)
      then ∏ i, pairingStrideWeight (v i) else 0) ≤
      (1+((4*w : ℕ) : ℝ≥0∞)*pairingStrideAtomBound d)^m*((2 : ℝ≥0∞)⁻¹)^K := by
  apply weightedCausalHit_upper_tail pairingStrideWeight (pairingStrideWeight_tsum d)
  intro past
  simpa only [pairingStrideHit,decide_eq_true_eq] using
    pairingStride_band_le d z w hw (s+(past.map pairingStrideDisplacement).sum)

end
end Agafonov.Algthermo.Heads
