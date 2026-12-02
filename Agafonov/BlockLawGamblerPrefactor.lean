import Agafonov.BlockLawGambler

/-!
# A positive partial-block prefactor

This module proves the positive-prefactor versions of Huang, Lutz,
Mayordomo, and Stull (2021), ADSD, Equations (19) and (32).
Erratum P01 explains why the printed argument cannot use a possibly
singular empirical block law: its minimum partial-block capital factor
can be zero. Here the chosen block law has full support.

The prefactor below is an explicit reciprocal finite sum over all proper
block-prefix states. It is positive and is no larger than the partial
capital ratio at any such state. The resulting estimate holds at every
input prefix. Rationality is not needed for this estimate; when the
coordinates of the block law are rational, the existing
blockLawGambler_rational theorem supplies rational wagers.
-/

namespace Agafonov

open scoped BigOperators

noncomputable section

variable {b k : ℕ}

/-- A positive lower envelope for all proper partial-block likelihood ratios.

The sum ranges over every word of length less than the block length, represented
by the states of the block-prefix machine. Its reciprocal is a convenient
explicit substitute for the minimum of these finitely many ratios. -/
def blockLawGamblerPrefactor (α : LetterDistribution b)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) : ℝ :=
  1 / ∑ q : BlockPrefixState b k,
    α.wordMass q.val / β.blockPrefixMass q.val

private theorem blockLawGamblerPrefactor_denominator_pos
    (α : LetterDistribution b) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) :
    0 < ∑ q : BlockPrefixState b k,
      α.wordMass q.val / β.blockPrefixMass q.val := by
  classical
  have hnonneg (q : BlockPrefixState b k) :
      0 ≤ α.wordMass q.val / β.blockPrefixMass q.val :=
    div_nonneg (α.wordMass_nonneg _) (le_of_lt
      (β.blockPrefixMass_pos hβ α.alphabet_pos q.val q.property.le))
  have hterm :
      0 < α.wordMass (blockPrefixStart hk).val /
        β.blockPrefixMass (blockPrefixStart hk).val := by
    simp [blockPrefixStart]
  have hsum :
      α.wordMass (blockPrefixStart hk).val /
        β.blockPrefixMass (blockPrefixStart hk).val ≤
          ∑ q : BlockPrefixState b k,
            α.wordMass q.val / β.blockPrefixMass q.val :=
    Finset.single_le_sum
      (s := Finset.univ)
      (f := fun q : BlockPrefixState b k =>
        α.wordMass q.val / β.blockPrefixMass q.val)
      (fun q _ => hnonneg q)
      (Finset.mem_univ (blockPrefixStart hk))
  exact lt_of_lt_of_le hterm hsum

/-- The explicit partial-block prefactor is strictly positive. -/
theorem blockLawGamblerPrefactor_pos
    (α : LetterDistribution b) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) :
    0 < blockLawGamblerPrefactor α β := by
  unfold blockLawGamblerPrefactor
  exact div_pos one_pos
    (blockLawGamblerPrefactor_denominator_pos α hk β hβ)

/-- The prefactor is bounded by every proper partial-block likelihood ratio.

This is the finite-state minimum property needed for the repaired
Equations (19) and (32). -/
theorem blockLawGamblerPrefactor_le_partial
    (α : LetterDistribution b) (hα : α.FullSupport)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (q : BlockPrefixState b k) :
    blockLawGamblerPrefactor α β ≤
      β.blockPrefixMass q.val / α.wordMass q.val := by
  classical
  let S : ℝ := ∑ p : BlockPrefixState b k,
    α.wordMass p.val / β.blockPrefixMass p.val
  have hkpos : 0 < k := by
    have h := q.property
    omega
  have hSpos : 0 < S := by
    dsimp [S]
    exact blockLawGamblerPrefactor_denominator_pos α hkpos β hβ
  have hαpos : 0 < α.wordMass q.val :=
    α.wordMass_pos hα q.val
  have hβpos : 0 < β.blockPrefixMass q.val :=
    β.blockPrefixMass_pos hβ α.alphabet_pos q.val q.property.le
  have hratio_pos :
      0 < β.blockPrefixMass q.val / α.wordMass q.val :=
    div_pos hβpos hαpos
  have hterm :
      α.wordMass q.val / β.blockPrefixMass q.val ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun p : BlockPrefixState b k =>
        α.wordMass p.val / β.blockPrefixMass p.val)
      (fun p _ => div_nonneg (α.wordMass_nonneg _) (le_of_lt
        (β.blockPrefixMass_pos hβ α.alphabet_pos p.val p.property.le)))
      (Finset.mem_univ q)
  have hcancel :
      (α.wordMass q.val / β.blockPrefixMass q.val) *
        (β.blockPrefixMass q.val / α.wordMass q.val) = 1 := by
    field_simp [ne_of_gt hαpos, ne_of_gt hβpos]
  change 1 / S ≤ β.blockPrefixMass q.val / α.wordMass q.val
  apply (div_le_iff₀ hSpos).2
  calc
    1 = (α.wordMass q.val / β.blockPrefixMass q.val) *
        (β.blockPrefixMass q.val / α.wordMass q.val) := hcancel.symm
    _ ≤ S * (β.blockPrefixMass q.val / α.wordMass q.val) :=
      mul_le_mul_of_nonneg_right hterm (le_of_lt hratio_pos)
    _ = (β.blockPrefixMass q.val / α.wordMass q.val) * S := by ring

private theorem blockLawGambler_capital_lower_bound_blocks
    (α : LetterDistribution b) (hα : α.FullSupport) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (n r : ℕ) (hr : r < k) :
    blockLawGamblerPrefactor α β *
      ∏ i ∈ Finset.range n,
        β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
          α.wordMass (prefixList (fun j => x (i * k + j)) k) ≤
      (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
        (prefixList x (n * k + r)) := by
  classical
  let tail := prefixList (fun j => x (n * k + j)) r
  have htailLength : tail.length = r := by
    dsimp [tail]
    exact prefix_length _ _
  have hv : (blockPrefixStart (b := b) hk).val.length + tail.length ≤ k := by
    simpa [blockPrefixStart, htailLength] using (Nat.le_of_lt hr)
  have htailExact :
      (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk) tail =
        β.blockPrefixMass tail / α.wordMass tail := by
    simpa [blockPrefixStart] using
      (blockLawGambler_capital_partial α hα hk β hβ
        (blockPrefixStart hk) tail hv)
  have htailBound :
      blockLawGamblerPrefactor α β ≤
        (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk) tail := by
    rw [htailExact]
    exact blockLawGamblerPrefactor_le_partial α hα β hβ
      (⟨tail, by simpa [htailLength] using hr⟩ : BlockPrefixState b k)
  have hcomplete_nonneg :
      0 ≤ ∏ i ∈ Finset.range n,
        β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
          α.wordMass (prefixList (fun j => x (i * k + j)) k) := by
    rw [← blockLawGambler_capital_product α hα hk β hβ x n]
    exact WeightedGambler.capital_nonneg
      (blockLawGambler α hα hk β hβ) (blockPrefixStart hk)
      (prefixList x (n * k))
  have htotal :
      (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
          (prefixList x (n * k + r)) =
        (∏ i ∈ Finset.range n,
          β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
            α.wordMass (prefixList (fun j => x (i * k + j)) k)) *
          (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
            (prefixList (fun j => x (n * k + j)) r) := by
    rw [prefix_add, WeightedGambler.capital_append,
      blockLawGambler_run_aligned α hα hk β hβ x n,
      blockLawGambler_capital_product α hα hk β hβ x n]
  calc
    blockLawGamblerPrefactor α β *
        ∏ i ∈ Finset.range n,
          β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
            α.wordMass (prefixList (fun j => x (i * k + j)) k) =
      (∏ i ∈ Finset.range n,
        β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
          α.wordMass (prefixList (fun j => x (i * k + j)) k)) *
        blockLawGamblerPrefactor α β := by ring
    _ ≤ (∏ i ∈ Finset.range n,
          β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
            α.wordMass (prefixList (fun j => x (i * k + j)) k)) *
        (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk) tail :=
      mul_le_mul_of_nonneg_left htailBound hcomplete_nonneg
    _ = (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
          (prefixList x (n * k + r)) := by
      simpa [tail] using htotal.symm

/-- At every input prefix, capital dominates the complete-block likelihood
product multiplied by the positive prefactor. This is the repaired form of
ADSD Equations (19) and (32), with the positive block-law hypothesis required
by erratum P01. -/
theorem blockLawGambler_capital_lower_bound
    (α : LetterDistribution b) (hα : α.FullSupport) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (m : ℕ) :
    blockLawGamblerPrefactor α β *
      ∏ i ∈ Finset.range (m / k),
        β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
          α.wordMass (prefixList (fun j => x (i * k + j)) k) ≤
      (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
        (prefixList x m) := by
  have hdivision : m = (m / k) * k + m % k := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod m k).symm
  have hprefix :
      prefixList x m = prefixList x ((m / k) * k + m % k) :=
    congrArg (prefixList x) hdivision
  rw [hprefix]
  exact blockLawGambler_capital_lower_bound_blocks
    α hα hk β hβ x (m / k) (m % k) (Nat.mod_lt _ hk)

/-- Taking logarithms gives the all-prefix additive form of the repaired
ADSD Equations (19) and (32). -/
theorem blockLawGambler_log_capital_lower_bound
    (α : LetterDistribution b) (hα : α.FullSupport) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (m : ℕ) :
    Real.log ((blockLawGambler α hα hk β hβ).capital
      (blockPrefixStart hk) (prefixList x m)) ≥
      Real.log (blockLawGamblerPrefactor α β) +
        ∑ i ∈ Finset.range (m / k),
          Real.log (β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
            α.wordMass (prefixList (fun j => x (i * k + j)) k)) := by
  have hC0 : 0 < blockLawGamblerPrefactor α β :=
    blockLawGamblerPrefactor_pos α hk β hβ
  have hratio_pos (i : ℕ) (_hi : i ∈ Finset.range (m / k)) :
      0 < β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
        α.wordMass (prefixList (fun j => x (i * k + j)) k) := by
    apply div_pos
    · have hlen : (prefixList (fun j => x (i * k + j)) k).length = k :=
        prefix_length _ _
      exact β.blockPrefixMass_pos hβ α.alphabet_pos _ (by rw [hlen])
    · exact α.wordMass_pos hα _
  have hprod_pos :
      0 < ∏ i ∈ Finset.range (m / k),
        β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
          α.wordMass (prefixList (fun j => x (i * k + j)) k) := by
    apply Finset.prod_pos
    intro i hi
    exact hratio_pos i hi
  have hbound := blockLawGambler_capital_lower_bound
    α hα hk β hβ x m
  have hlog := Real.log_le_log (mul_pos hC0 hprod_pos) hbound
  rw [Real.log_mul (ne_of_gt hC0) (ne_of_gt hprod_pos),
    Real.log_prod (fun i hi => ne_of_gt (hratio_pos i hi))] at hlog
  exact hlog

end
end Agafonov

#print axioms Agafonov.blockLawGamblerPrefactor_pos
#print axioms Agafonov.blockLawGamblerPrefactor_le_partial
#print axioms Agafonov.blockLawGambler_capital_lower_bound
#print axioms Agafonov.blockLawGambler_log_capital_lower_bound
