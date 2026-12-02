import Agafonov.ADSDSupportedDimensionBaseline

/-!
# The conditional finite-state dimension chain

The strong-success exponent set being nonempty rules out the degenerate
boundary cases that invalidate the unrestricted dimension chain.  On
supported inputs it forces at least two letters into the support; on an
input containing a zero-mass letter it forces the exponent to be exactly
one.  This proves the conditional form of the Section IV baseline in
Huang–Lutz–Mayordomo–Stull, *Asymptotic Divergences and Strong Dichotomy*.
-/

namespace Agafonov

open Filter

/-- A nonempty strong-success exponent set gives the ordinary/strong
finite-state dimension chain, including the upper bound one.  This is the
conditional boundary form of the Section IV dimension baseline. 
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem finiteStateDimension_chain_of_strongSuccess_nonempty
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hstrong : (finiteStateStrongSuccessExponents α S).Nonempty) :
    0 ≤ finiteStateDimension α S ∧
      finiteStateDimension α S ≤ finiteStateStrongDimension α S ∧
      finiteStateStrongDimension α S ≤ 1 := by
  have hne := hstrong
  obtain ⟨s, hs⟩ := hstrong
  have hs_mem := hs
  rcases hs with ⟨_hs_nonneg, Q, _hQ, G, _hRat, hG⟩
  have horder : finiteStateDimension α S ≤ finiteStateStrongDimension α S := by
    apply le_csInf hne
    intro t ht
    rcases ht with ⟨ht_nonneg, R, hR, H, hRat, hH⟩
    exact finiteStateDimension_le_of_mem
      ⟨ht_nonneg, R, hR, H, hRat, hH.succeeds⟩
  have hupper : finiteStateStrongDimension α S ≤ 1 := by
    by_cases hS : ADSDSupported α S
    · have htwo : ADSDTwoSupportedLetters α := by
        by_contra htwo
        obtain ⟨a, ha⟩ := α.exists_pos
        have hz (c : Fin b) (hca : c ≠ a) : α.prob c = 0 := by
          have hnot : ¬ 0 < α.prob c := by
            intro hc
            exact htwo ⟨a, c, hca.symm, ha, hc⟩
          exact le_antisymm (le_of_not_gt hnot) (α.nonneg c)
        have hsum : (∑ c : Fin b, α.prob c) = α.prob a := by
          refine Finset.sum_eq_single a ?_ ?_
          · intro c _ hca
            exact hz c hca
          · simp
        have hpa : α.prob a = 1 := by
          calc
            α.prob a = ∑ c : Fin b, α.prob c := hsum.symm
            _ = 1 := α.sum_eq_one
        have hSeq (k : ℕ) : S k = a := by
          by_contra hne
          exact (ne_of_gt (hS k)) (hz (S k) hne)
        have hsumFactor (q : Q) :
            (∑ c : Fin b, α.prob c * G.factor q c) =
              α.prob a * G.factor q a := by
          refine Finset.sum_eq_single a ?_ ?_
          · intro c _ hca
            simp [hz c hca]
          · simp
        have hfac (q : Q) : G.factor q a = 1 := by
          have hf := G.fair q
          rw [hsumFactor q, hpa] at hf
          simpa using hf
        have hcap : ∀ k : ℕ, G.capital G.start (prefixList S k) = 1 := by
          intro k
          induction k with
          | zero => simp [WeightedGambler.capital]
          | succ k ih =>
            rw [G.capital_prefix_succ S G.start k, hSeq k]
            simp [ih, hfac]
        have hmass (k : ℕ) : α.wordMass (prefixList S k) = 1 := by
          change α.wordMass (List.ofFn (fun i : Fin k => S i)) = 1
          rw [LetterDistribution.wordMass_ofFn]
          simp [hSeq, hpa]
        have hvalue (k : ℕ) :
            G.galeValue s G.start (prefixList S k) = 1 := by
          rw [WeightedGambler.galeValue, hmass k, hcap k]
          simp
        have hlarge := hG.eventually (Filter.eventually_gt_atTop (1 : ℝ))
        obtain ⟨k, _hk, hgt⟩ :=
          (eventually_ge_atTop (0 : ℕ)).and hlarge |>.exists
        rw [hvalue k] at hgt
        norm_num at hgt
      exact (ADSD_finiteState_dimension_chain_supported α S htwo hS).2.2
    · change ¬ ∀ n : ℕ, 0 < α.prob (S n) at hS
      obtain ⟨n, hn⟩ := not_forall.mp hS
      have hz : α.prob (S n) = 0 :=
        le_antisymm (le_of_not_gt hn) (α.nonneg (S n))
      have hmem : S n ∈ prefixList S (n + 1) := by
        change S n ∈ List.ofFn (fun i : Fin (n + 1) => S i)
        exact List.mem_ofFn.mpr ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
      have hmasszero (k : ℕ) (hk : n + 1 ≤ k) :
          α.wordMass (prefixList S k) = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [prefix_add]
        exact LetterDistribution.wordMass_eq_zero_of_mem α hz
          (List.mem_append_left _ hmem)
      have hsEq : s = 1 := by
        by_contra hsne
        have hexp : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsne)
        have hzeroGale (k : ℕ) (hk : n + 1 ≤ k) :
            G.galeValue s G.start (prefixList S k) = 0 := by
          simp [WeightedGambler.galeValue, hmasszero k hk,
            Real.zero_rpow hexp]
        have hlarge := hG.eventually (Filter.eventually_gt_atTop (1 : ℝ))
        obtain ⟨k, hk, hgt⟩ :=
          (eventually_ge_atTop (n + 1)).and hlarge |>.exists
        rw [hzeroGale k hk] at hgt
        norm_num at hgt
      have hmemOne : (1 : ℝ) ∈ finiteStateStrongSuccessExponents α S := by
        simpa [hsEq] using hs_mem
      exact finiteStateStrongDimension_le_of_mem hmemOne
  exact ⟨finiteStateDimension_nonneg α S, horder, hupper⟩

#print axioms Agafonov.finiteStateDimension_chain_of_strongSuccess_nonempty
