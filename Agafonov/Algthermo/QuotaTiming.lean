import Agafonov.Algthermo.QuotaSelection
import Agafonov.Algthermo.SelectionRanks
import Mathlib.Tactic.Ring

/-!
# Physical-time bounds for exact quota

The raw physical clock and the selected rank are different clocks.
An aligned block contributes a fixed number of selections. The estimates
below keep both scale factors in natural-number arithmetic.
-/

namespace Agafonov.Algthermo

open scoped Classical

noncomputable section

/-- The local increase of a retained count never exceeds elapsed raw time. -/
theorem retainedIntervalBound (P : ℕ → Prop) (a d : ℕ) :
    retained P a ≤ retained P (a + d) ∧
      retained P (a + d) ≤ retained P a + d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega, retained_succ]
      by_cases hp : P (a + d)
      · rw [if_pos hp]
        omega
      · rw [if_neg hp]
        omega

/-- A realized quota is no greater than its block length. -/
theorem quota_le_length (P : ℕ → Prop) (N L k : ℕ)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) : k ≤ L := by
  have he : retained P (N + L) = retained P N + k := by
    simpa using hq 0
  have h := (retainedIntervalBound P N L).2
  omega

/-- The proposed decisions in an interval count exactly the new selections. -/
theorem quotaProposalCount_retained (P : ℕ → Prop) (a d : ℕ) :
    retained P (a + d) =
      retained P a + quotaProposalCount (fun t => decide (P (a + t))) d := by
  classical
  induction d with
  | zero => simp [quotaProposalCount]
  | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega, retained_succ, ih]
      change (retained P a + quotaProposalCount
          (fun t => decide (P (a + t))) d) + (if P (a + d) then 1 else 0) =
        retained P a + (quotaProposalCount (fun t => decide (P (a + t))) d +
          (decide (P (a + d))).toNat)
      have hb : (decide (P (a + d))).toNat = (if P (a + d) then 1 else 0) := by
        by_cases hp : P (a + d) <;> simp [hp]
      rw [hb, Nat.add_assoc]

/-- The normalized pre-read decisions at individual times. -/
def normalizedQuotaFlag (k L : ℕ) (proposal : ℕ → Bool) (t : ℕ) : Bool :=
  quotaDecision k (quotaRun k L proposal t) (L - t) (proposal t)

/-- The normalized flags have exactly the count computed by the counter. -/
theorem normalizedQuotaFlag_count (k L : ℕ) (proposal : ℕ → Bool) (t : ℕ) :
    quotaProposalCount (normalizedQuotaFlag k L proposal) t =
      quotaRun k L proposal t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change quotaProposalCount (normalizedQuotaFlag k L proposal) t +
        (normalizedQuotaFlag k L proposal t).toNat =
        quotaRun k L proposal t + (normalizedQuotaFlag k L proposal t).toNat
      rw [ih]

/-- Every proposed block, including a synthetic one, has exact quota after
normalization. -/
theorem normalizedQuotaFlag_exact (k L : ℕ) (hkl : k ≤ L) (proposal : ℕ → Bool) :
    quotaProposalCount (normalizedQuotaFlag k L proposal) L = k := by
  rw [normalizedQuotaFlag_count, quotaRunExact k L hkl proposal]

/-- On a block already realizing the quota every individual decision is
unchanged, not merely its final count. -/
theorem normalizedQuotaFlag_agrees (k L : ℕ) (proposal : ℕ → Bool)
    (hq : quotaProposalCount proposal L = k) (t : ℕ) (ht : t < L) :
    normalizedQuotaFlag k L proposal t = proposal t := by
  have h := quotaProposalCountInterval proposal (t + 1) (L - (t + 1))
  rw [show t + 1 + (L - (t + 1)) = L by omega, hq] at h
  have hnow : quotaProposalCount proposal t + (proposal t).toNat ≤ k := h.1
  have hlater : k - (quotaProposalCount proposal t + (proposal t).toNat) ≤
      (L - t) - 1 := by
    change quotaProposalCount proposal (t + 1) ≤ k ∧
      k ≤ quotaProposalCount proposal (t + 1) + (L - (t + 1)) at h
    have he : quotaProposalCount proposal (t + 1) =
        quotaProposalCount proposal t + (proposal t).toNat := rfl
    rw [he] at h
    omega
  unfold normalizedQuotaFlag
  rw [quotaRunAgreement k L proposal hq t (by omega)]
  exact quotaDecisionAgrees k _ _ _ hnow hlater (by omega)

/-- Exact aligned boundary count with the chosen alignment and quota. -/
theorem quotaBoundaryCount (P : ℕ → Prop) (N L k : ℕ)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) (j : ℕ) :
    retained P (N + j * L) = retained P N + j * k := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc
        retained P (N + (j + 1) * L) = retained P (N + j * L) + k := hq j
        _ = retained P N + (j + 1) * k := by
          rw [ih, Nat.succ_mul, Nat.add_assoc]

/-- Scaled discrepancy from the chosen alignment. All quantities are
natural numbers, and no division by the quota is used. -/
theorem quotaScaledDiscrepancy (P : ℕ → Prop) (N L k : ℕ) (hL : 0 < L)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) (n : ℕ) (hn : N ≤ n) :
    (n - N) * k ≤ (retained P n - retained P N) * L + L * k ∧
      (retained P n - retained P N) * L ≤ (n - N) * k + L * k := by
  let j := (n - N) / L
  have hlo : j * L ≤ n - N := Nat.div_mul_le_self _ _
  have hhi : n - N < (j + 1) * L := by
    simpa [j, Nat.mul_comm] using (Nat.lt_mul_div_succ (n - N) hL)
  have hlow : N + j * L ≤ n := by omega
  have hhigh : n ≤ N + (j + 1) * L := by omega
  have hcountlow := retainedMonotone P hlow
  have hcounthigh := retainedMonotone P hhigh
  rw [quotaBoundaryCount P N L k hq j] at hcountlow
  rw [quotaBoundaryCount P N L k hq (j + 1)] at hcounthigh
  have hretlo : j * k ≤ retained P n - retained P N := by omega
  have hretHi : retained P n - retained P N ≤ (j + 1) * k := by omega
  have hprodlo := Nat.mul_le_mul_right L hretlo
  have hprodhi := Nat.mul_le_mul_right L hretHi
  have htlo := Nat.mul_le_mul_right k hlo
  have hthi := Nat.mul_le_mul_right k (le_of_lt hhi)
  have he : j * k * L = j * L * k := by ring
  have he' : (j + 1) * k * L = j * L * k + L * k := by ring
  have he'' : (j + 1) * L * k = j * L * k + L * k := by ring
  rw [he] at hprodlo
  rw [he'] at hprodhi
  rw [he''] at hthi
  exact ⟨by omega, by omega⟩

/-- Local retained-count bounds in the raw physical clock. These are
the production and consumption estimates for replay queues. -/
theorem quotaScaledInterval (P : ℕ → Prop) (N L k : ℕ) (hL : 0 < L)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) (u v : ℕ) (hu : N ≤ u) (hv : u ≤ v) :
    (v - u) * k ≤ (retained P v - retained P u) * L + L * k + L * k ∧
      (retained P v - retained P u) * L ≤ (v - u) * k + L * k + L * k := by
  have hNu := retainedMonotone P hu
  have huv := retainedMonotone P hv
  have hu' := quotaScaledDiscrepancy P N L k hL hq u hu
  have hv' := quotaScaledDiscrepancy P N L k hL hq v (hu.trans hv)
  have ht : (v - N) * k = (u - N) * k + (v - u) * k := by
    rw [← Nat.add_mul, show u - N + (v - u) = v - N by omega]
  have hr : (retained P v - retained P N) * L =
      (retained P u - retained P N) * L + (retained P v - retained P u) * L := by
    rw [← Nat.add_mul, show retained P u - retained P N +
      (retained P v - retained P u) = retained P v - retained P N by omega]
  rw [ht, hr] at hv'
  exact ⟨by omega, by omega⟩

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.retainedIntervalBound
#print axioms Agafonov.Algthermo.quota_le_length
#print axioms Agafonov.Algthermo.quotaProposalCount_retained
#print axioms Agafonov.Algthermo.normalizedQuotaFlag_count
#print axioms Agafonov.Algthermo.normalizedQuotaFlag_exact
#print axioms Agafonov.Algthermo.normalizedQuotaFlag_agrees
#print axioms Agafonov.Algthermo.quotaBoundaryCount
#print axioms Agafonov.Algthermo.quotaScaledDiscrepancy
#print axioms Agafonov.Algthermo.quotaScaledInterval
