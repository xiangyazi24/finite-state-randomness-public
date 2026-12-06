module
public import Agafonov.Closing.Holzer2.BussEdgeNormalize
@[expose] public section

/-!
# Time of the numbered edge scans

Holzer (2002), Lemma 7. A fixed multiple of the ruler length
bounds all predecessor, payload, workspace, and coordinate passes.
-/

namespace Agafonov.Closing.Holzer2

/-- A payload of at most one extra column bit can be copied and
scanned in a linear number of ruler steps. -/
theorem bussEdgePayloadSteps_le (k q n : ℕ) (bits : List Bool)
    (hlen : bits.length ≤ k * bussRulerExponent n + bussDyadicWidthConstant k q + 1) :
    bussEdgePayloadSteps k n bits ≤ (11 * k + bussDyadicWidthConstant k q + 5) *
      (bussRulerExponent n + 1) := by
  let e := bussRulerExponent n
  let C := bussDyadicWidthConstant k q
  have hdrop : (bits.drop (k + 1 + dyadicPositionBits n * k)).length ≤ bits.length := by
    rw [List.length_drop]
    exact Nat.sub_le ..
  unfold bussEdgePayloadSteps
  change k + 2 + k * (2 * e + 7) + ((bits.drop (k + 1 + dyadicPositionBits n * k)).length + 2) ≤
    (11 * k + C + 5) * (e + 1)
  have hm : 3 * (k * e) ≤ (11 * k + C + 5) * e := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  change bits.length ≤ k * e + C + 1 at hlen
  have hproduct : k * (2 * e + 7) = 2 * (k * e) + 7 * k := by
    rw [Nat.mul_add, Nat.mul_left_comm k 2 e, Nat.mul_comm k 7]
  have hbudget : (11 * k + C + 5) * (e + 1) = (11 * k + C + 5) * e + (11 * k + C + 5) :=
    Nat.mul_succ _ _
  rw [hproduct, hbudget]
  omega

/-- A common linear bound for the configured edge evaluator. -/
def bussEdgeTimeConstant (k q : ℕ) : ℕ := 143 * k + 10 * bussDyadicWidthConstant k q + 44

/-- Add the bounds for the field normalization, both payloads,
the query workspace, and all coordinate pairs. -/
theorem bussEdgeTime_le (k q n norm row col pairs : ℕ)
    (hn : norm ≤ (43 * k + 8 * bussDyadicWidthConstant k q + 20) * (bussRulerExponent n + 1))
    (hr : row ≤ (11 * k + bussDyadicWidthConstant k q + 5) * (bussRulerExponent n + 1))
    (hc : col ≤ (11 * k + bussDyadicWidthConstant k q + 5) * (bussRulerExponent n + 1))
    (hp : pairs ≤ k * (19 * bussRulerExponent n + 78)) :
    norm + (row + col) + (4 * bussRulerExponent n + 14) + pairs ≤
      2 * bussEdgeTimeConstant k q * (Nat.log 2 (n + 2) + 1) := by
  let e := bussRulerExponent n
  let C := bussDyadicWidthConstant k q
  let R := 43 * k + 8 * C + 20
  let P := 11 * k + C + 5
  have hsetup : 4 * e + 14 ≤ 14 * (e + 1) := by omega
  have hpairs : pairs ≤ (78 * k) * (e + 1) := by
    rw [Nat.mul_comm 78 k, Nat.mul_assoc]
    exact hp.trans (Nat.mul_le_mul_left k (by omega))
  have htotal := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn (Nat.add_le_add hr hc)) hsetup) hpairs
  change _ ≤ R * (e + 1) + (P * (e + 1) + P * (e + 1)) + 14 * (e + 1) + (78 * k) * (e + 1) at htotal
  simp only [← Nat.add_mul] at htotal
  have ht : R + (P + P) + 14 + 78 * k = bussEdgeTimeConstant k q := by
    change R + (P + P) + 14 + 78 * k = 143 * k + 10 * C + 44
    dsimp [R, P]
    omega
  rw [ht] at htotal
  refine htotal.trans ?_
  rw [Nat.mul_comm 2, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_succ _) (bussRulerExponent_time n)


end Agafonov.Closing.Holzer2
