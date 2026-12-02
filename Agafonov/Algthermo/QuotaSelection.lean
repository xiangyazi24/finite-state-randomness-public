import Agafonov.Algthermo.ObservationSelection

/-!
# Fixed selection quotas and normalized decisions

The fixed-quota selection argument uses two finite arithmetic facts: a
block with a positive quota has a predictable cumulative count at its
aligned boundaries, and a finite counter can enforce the quota on every
proposed decision stream without changing a stream already satisfying it.
These are the quota-counting steps of the Kamae–Weiss selection theorem.
-/

namespace Agafonov.Algthermo

/-- Suppress choices after the quota is filled, and require a choice when
all remaining slots must be used. -/
def quotaDecision (k used remaining : ℕ) (proposal : Bool) : Bool :=
  if used = k then false
  else if remaining = k - used then true
  else proposal

/-- One quota decision preserves the feasibility of filling the block. -/
theorem quotaDecisionFeasible (k used remaining : ℕ) (proposal : Bool)
    (hused : used ≤ k) (hneed : k - used ≤ remaining)
    (hremaining : 0 < remaining) :
    used + (quotaDecision k used remaining proposal).toNat ≤ k ∧
      k - (used + (quotaDecision k used remaining proposal).toNat) ≤ remaining - 1 := by
  unfold quotaDecision
  by_cases hfull : used = k
  · simp [hfull]
  · by_cases hforce : remaining = k - used
    · simp [hfull, hforce]
      omega
    · cases proposal <;> simp [hfull, hforce] <;> omega

/-- A proposed choice that permits completion of an exact quota is unchanged. -/
theorem quotaDecisionAgrees (k used remaining : ℕ) (proposal : Bool)
    (hnow : used + proposal.toNat ≤ k)
    (hlater : k - (used + proposal.toNat) ≤ remaining - 1)
    (hremaining : 0 < remaining) :
    quotaDecision k used remaining proposal = proposal := by
  unfold quotaDecision
  cases proposal with
  | false =>
      by_cases hfull : used = k
      · simp [hfull]
      · by_cases hforce : remaining = k - used
        · have himpossible : False := by
            simp at hlater
            omega
          exact himpossible.elim
        · simp [hfull, hforce]
  | true =>
      have hnotfull : used ≠ k := by
        simp at hnow
        omega
      simp [hnotfull]

/-- The cumulative number of decisions produced by the quota counter. -/
def quotaRun (k L : ℕ) (proposal : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      let used := quotaRun k L proposal t
      used + (quotaDecision k used (L - t) (proposal t)).toNat

/-- The quota counter can fill all remaining places without exceeding k. -/
theorem quotaRunFeasible (k L : ℕ) (hkl : k ≤ L)
    (proposal : ℕ → Bool) :
    ∀ t, t ≤ L →
      quotaRun k L proposal t ≤ k ∧
        k - quotaRun k L proposal t ≤ L - t := by
  intro t
  induction t with
  | zero =>
      intro _
      simpa [quotaRun] using hkl
  | succ t ih =>
      intro ht
      have htL : t ≤ L := by omega
      have hremaining : 0 < L - t := by omega
      obtain ⟨hused, hneed⟩ := ih htL
      have hs := quotaDecisionFeasible k (quotaRun k L proposal t)
        (L - t) (proposal t) hused hneed hremaining
      change
        quotaRun k L proposal t +
          (quotaDecision k (quotaRun k L proposal t)
            (L - t) (proposal t)).toNat ≤ k ∧
        k - (quotaRun k L proposal t +
          (quotaDecision k (quotaRun k L proposal t)
            (L - t) (proposal t)).toNat) ≤ L - (t + 1)
      exact ⟨hs.1, by omega⟩

/-- Every stream of proposed decisions is normalized to exactly k choices
in a complete block of length L. -/
theorem quotaRunExact (k L : ℕ) (hkl : k ≤ L)
    (proposal : ℕ → Bool) :
    quotaRun k L proposal L = k := by
  obtain ⟨hupper, hlower⟩ := quotaRunFeasible k L hkl proposal L le_rfl
  omega

/-- The count of the unmodified proposed decisions. -/
def quotaProposalCount (proposal : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => quotaProposalCount proposal t + (proposal t).toNat

/-- In any u consecutive places the proposed count increases by between
zero and u. -/
theorem quotaProposalCountInterval (proposal : ℕ → Bool) (t u : ℕ) :
    quotaProposalCount proposal t ≤ quotaProposalCount proposal (t + u) ∧
      quotaProposalCount proposal (t + u) ≤ quotaProposalCount proposal t + u := by
  induction u with
  | zero =>
      simp
  | succ u ih =>
      have hs :
          quotaProposalCount proposal (t + (u + 1)) =
            quotaProposalCount proposal (t + u) +
              (proposal (t + u)).toNat := by
        have hadd : t + (u + 1) = (t + u) + 1 := by omega
        rw [hadd]
        rfl
      have hbit : (proposal (t + u)).toNat ≤ 1 := by
        cases proposal (t + u) <;> decide
      rw [hs]
      constructor <;> omega

/-- Exact total quota makes every intermediate proposal count feasible. -/
private theorem quotaProposalCountFeasible (k L : ℕ)
    (proposal : ℕ → Bool)
    (hq : quotaProposalCount proposal L = k)
    (t : ℕ) (ht : t ≤ L) :
    quotaProposalCount proposal t ≤ k ∧
      k - quotaProposalCount proposal t ≤ L - t := by
  have h := quotaProposalCountInterval proposal t (L - t)
  have hs : t + (L - t) = L := by omega
  rw [hs, hq] at h
  omega

/-- A stream already containing exactly k proposals in its block is
unchanged by the universal quota counter, at every intermediate time. -/
theorem quotaRunAgreement (k L : ℕ) (proposal : ℕ → Bool)
    (hq : quotaProposalCount proposal L = k) :
    ∀ t, t ≤ L →
      quotaRun k L proposal t = quotaProposalCount proposal t := by
  intro t
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro ht
      have htL : t ≤ L := by omega
      have hremaining : 0 < L - t := by omega
      have hafter :=
        quotaProposalCountFeasible k L proposal hq (t + 1) ht
      have hstep :
          quotaProposalCount proposal (t + 1) =
            quotaProposalCount proposal t + (proposal t).toNat := rfl
      have hnow :
          quotaProposalCount proposal t + (proposal t).toNat ≤ k := by
        rw [← hstep]
        exact hafter.1
      have hlater :
          k - (quotaProposalCount proposal t + (proposal t).toNat) ≤
            (L - t) - 1 := by
        rw [← hstep]
        omega
      have hagree := quotaDecisionAgrees k (quotaProposalCount proposal t)
        (L - t) (proposal t) hnow hlater hremaining
      calc
        quotaRun k L proposal (t + 1) =
            quotaRun k L proposal t +
              (quotaDecision k (quotaRun k L proposal t)
                (L - t) (proposal t)).toNat := rfl
        _ = quotaProposalCount proposal t + (proposal t).toNat := by
              rw [ih htL, hagree]
        _ = quotaProposalCount proposal (t + 1) := hstep.symm

/-- The number of retained points is monotone in the physical cutoff. -/
theorem retainedMonotone (P : ℕ → Prop) : Monotone (retained P) := by
  intro m n hmn
  classical
  unfold retained
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- Exact block quotas give an affine count at aligned physical boundaries.
The initial count is retained rather than silently set to zero. -/
theorem quotaRetainedAtBoundaries (P : ℕ → Prop) (h : HasQuota P) :
    ∃ N L k : ℕ, 0 < k ∧ 0 < L ∧
      ∀ j, retained P (N + j * L) = retained P N + j * k := by
  obtain ⟨N, L, k, hk, hL, hquota⟩ := h
  refine ⟨N, L, k, hk, hL, ?_⟩
  intro j
  induction j with
  | zero =>
      simp
  | succ j ih =>
      calc
        retained P (N + (j + 1) * L) =
            retained P (N + j * L) + k := hquota j
        _ = retained P N + (j + 1) * k := by
              rw [ih, Nat.succ_mul, Nat.add_assoc]

/-- At an arbitrary cutoff the retained count lies between the
counts at the two enclosing aligned quota boundaries. -/
theorem quotaRetainedWindow (P : ℕ → Prop) (h : HasQuota P) :
    ∃ N L k : ℕ, 0 < k ∧ 0 < L ∧ ∀ n, N ≤ n →
      retained P N + ((n - N) / L) * k ≤ retained P n ∧
      retained P n ≤ retained P N + (((n - N) / L) + 1) * k := by
  obtain ⟨N, L, k, hk, hL, hboundary⟩ :=
    quotaRetainedAtBoundaries P h
  refine ⟨N, L, k, hk, hL, ?_⟩
  intro n hn
  let j := (n - N) / L
  have hlow : N + j * L ≤ n := by
    dsimp [j]
    have hd := Nat.div_mul_le_self (n - N) L
    omega
  have hhigh : n ≤ N + (j + 1) * L := by
    dsimp [j]
    have hd : n - N < ((n - N) / L + 1) * L := by
      simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ (n - N) hL)
    omega
  change
    retained P N + j * k ≤ retained P n ∧
      retained P n ≤ retained P N + (j + 1) * k
  constructor
  · calc
      retained P N + j * k = retained P (N + j * L) :=
        (hboundary j).symm
      _ ≤ retained P n := retainedMonotone P hlow
  · calc
      retained P n ≤ retained P (N + (j + 1) * L) :=
        retainedMonotone P hhigh
      _ = retained P N + (j + 1) * k := hboundary (j + 1)

/-- Positive quota gives an unbounded number of retained positions. -/
theorem quotaRetainedUnbounded (P : ℕ → Prop) (h : HasQuota P) :
    ∀ C : ℕ, ∃ n : ℕ, C ≤ retained P n := by
  obtain ⟨N, L, k, hk, _hL, hboundary⟩ :=
    quotaRetainedAtBoundaries P h
  intro C
  refine ⟨N + C * L, ?_⟩
  rw [hboundary C]
  have hmul : C ≤ C * k := by
    have hkone : 1 ≤ k := by omega
    simpa using (Nat.mul_le_mul_left C hkone)
  omega

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaDecisionFeasible
#print axioms Agafonov.Algthermo.quotaDecisionAgrees
#print axioms Agafonov.Algthermo.quotaRunFeasible
#print axioms Agafonov.Algthermo.quotaRunExact
#print axioms Agafonov.Algthermo.quotaProposalCountInterval
#print axioms Agafonov.Algthermo.quotaRunAgreement
#print axioms Agafonov.Algthermo.retainedMonotone
#print axioms Agafonov.Algthermo.quotaRetainedAtBoundaries
#print axioms Agafonov.Algthermo.quotaRetainedWindow
#print axioms Agafonov.Algthermo.quotaRetainedUnbounded
