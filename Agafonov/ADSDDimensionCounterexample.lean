module
public import Agafonov.FiniteStateDimension
public import Agafonov.BlockEntropy
public import Agafonov.ZeroWagerExamples
@[expose] public section

/-! ADSD E06: a source-defined finite-state dimension counterexample to the
printed unrestricted gamma < 1 range in Theorem V.2, p. 9. -/
namespace Agafonov.ADSDDimensionCounterexample
open Filter Topology PositiveRiskExamples ZeroWagerExamples
open scoped BigOperators ENNReal Classical
noncomputable section

/-- The explicit binary constant stream. -/
def zeroStream : ℕ → Fin 2 := fun _ => 0

theorem zeroStream_prefix (n : ℕ) : prefixList zeroStream n = List.replicate n 0 := by
  simp [prefixList, zeroStream]

theorem ruin_zeroStream_capital (n : ℕ) :
    ruin.capital ruin.start (prefixList zeroStream n) = (2 : ℝ) ^ n := by
  rw [zeroStream_prefix]
  induction n with
  | zero => simp [WeightedGambler.capital]
  | succ n ih =>
    rw [List.replicate_succ, WeightedGambler.capital]
    simpa [ruin, pow_succ, mul_comm] using congrArg (fun t : ℝ => 2 * t) ih

theorem ruin_zeroStream_gale (s : ℝ) (n : ℕ) :
    ruin.galeValue s ruin.start (prefixList zeroStream n) = ((2 : ℝ) ^ s) ^ n := by
  rw [WeightedGambler.galeValue, ruin_zeroStream_capital]
  simp only [fairCoin, LetterDistribution.uniform_wordMass, prefixList, List.length_ofFn]
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_pow_comm (by norm_num)]
  have he : (2 : ℝ) ^ (-(1-s)) * 2 = (2 : ℝ) ^ s := by
    calc
      _ = (2 : ℝ) ^ (-(1-s) + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = _ := by congr 1; ring
  rw [← mul_pow]
  norm_num only [Nat.cast_ofNat]
  rw [he]

theorem ruin_zeroStream_strong_success {s : ℝ} (hs : 0 < s) :
    ruin.GaleSucceedsStrongly s zeroStream := by
  have hp : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  simpa only [WeightedGambler.GaleSucceedsStrongly, ruin_zeroStream_gale] using
    (tendsto_pow_atTop_atTop_of_one_lt hp)

theorem zeroStream_successExponent {s : ℝ} (hs : 0 < s) :
    s ∈ finiteStateSuccessExponents fairCoin zeroStream :=
  ⟨hs.le, Unit, inferInstance, ruin, ruin_rationalWagers,
    (ruin_zeroStream_strong_success hs).succeeds⟩

theorem zeroStream_strongSuccessExponent {s : ℝ} (hs : 0 < s) :
    s ∈ finiteStateStrongSuccessExponents fairCoin zeroStream :=
  ⟨hs.le, Unit, inferInstance, ruin, ruin_rationalWagers, ruin_zeroStream_strong_success hs⟩

theorem zeroStream_successExponents_nonempty :
    (finiteStateSuccessExponents fairCoin zeroStream).Nonempty :=
  ⟨1, zeroStream_successExponent (by norm_num)⟩

theorem zeroStream_strongSuccessExponents_nonempty :
    (finiteStateStrongSuccessExponents fairCoin zeroStream).Nonempty :=
  ⟨1, zeroStream_strongSuccessExponent (by norm_num)⟩

theorem zeroStream_dimension : finiteStateDimension fairCoin zeroStream = 0 := by
  apply le_antisymm _ (finiteStateDimension_nonneg _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  simpa using finiteStateDimension_le_of_mem (zeroStream_successExponent hε)

theorem zeroStream_strongDimension : finiteStateStrongDimension fairCoin zeroStream = 0 := by
  apply le_antisymm _ (finiteStateStrongDimension_nonneg _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  simpa using finiteStateStrongDimension_le_of_mem (zeroStream_strongSuccessExponent hε)

/-- Every sampled block in the constant stream is the zero word, exactly. -/
theorem zeroStream_stepBlockCount (w : List (Fin 2)) (d s n : ℕ) :
    stepBlockCount zeroStream w d s n =
      if w = List.replicate w.length 0 then n else 0 := by
  by_cases h : w = List.replicate w.length 0
  · simp [stepBlockCount, blockIndicator, prefixList, zeroStream, h.symm]
  · have h' : List.replicate w.length (0 : Fin 2) ≠ w := Ne.symm h
    simp [stepBlockCount, blockIndicator, prefixList, zeroStream, h, h']

/-- Index of the zero word in the existing empirical-block enumeration. -/
def zeroWordIndex (k : ℕ) : Fin (Fintype.card (Fin k → Fin 2)) :=
  (blockWordEquiv 2 k).symm (fun _ => 0)

theorem zeroStream_empirical_prob (k n : ℕ) (i : Fin (Fintype.card (Fin k → Fin 2))) :
    (empiricalBlockLaw zeroStream k n).prob i = if i = zeroWordIndex k then 1 else 0 := by
  have he : List.ofFn (blockWordEquiv 2 k i) =
      List.replicate (List.ofFn (blockWordEquiv 2 k i)).length 0 ↔ i = zeroWordIndex k := by
    rw [List.length_ofFn, ← List.ofFn_const (n := k) (0 : Fin 2), List.ofFn_inj]
    exact (blockWordEquiv 2 k).eq_symm_apply.symm
  simp only [empiricalBlockLaw, zeroStream_stepBlockCount, he]
  split <;> simp_all
  positivity

theorem zeroStream_empirical_entropy (k n : ℕ) :
    (empiricalBlockLaw zeroStream k n).entropyBits = 0 := by
  simp [LetterDistribution.entropyBits, zeroStream_empirical_prob]

theorem zeroStream_upperBlockEntropy (k : ℕ) : upperBlockEntropy zeroStream k = 0 := by
  simp [upperBlockEntropy, zeroStream_empirical_entropy]

theorem zeroStream_lowerBlockEntropy (k : ℕ) : lowerBlockEntropy zeroStream k = 0 := by
  simp [lowerBlockEntropy, zeroStream_empirical_entropy]

theorem zeroStream_lowerEntropy : lowerEntropy zeroStream = 0 := by
  simp [lowerEntropy, zeroStream_lowerBlockEntropy]

theorem zeroStream_upperEntropy : upperEntropy zeroStream = 0 := by
  simp [upperEntropy, zeroStream_upperBlockEntropy]

/-- Every actual positive empirical block law has exactly k bits of KL against
fairCoin's product law, including k=0 as a harmless auxiliary case. -/
theorem zeroStream_blockKL (k n : ℕ) : blockKL zeroStream fairCoin k n = (k : ℝ≥0∞) := by
  rw [blockKL, LetterDistribution.klBits_of_fullSupport_right _ _
    (fairCoin.blockLaw_fullSupport fairCoin_fullSupport k)]
  have hs : (∑ i, (empiricalBlockLaw zeroStream k n).prob i *
      Real.log ((empiricalBlockLaw zeroStream k n).prob i / (fairCoin.blockLaw k).prob i)) =
      Real.log ((2 : ℝ) ^ k) := by
    classical
    rw [Finset.sum_eq_single (zeroWordIndex k)]
    · simp [zeroStream_empirical_prob, LetterDistribution.blockLaw, fairCoin,
        LetterDistribution.uniform]
    · intro i _ hi
      simp [zeroStream_empirical_prob, hi]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  rw [hs, Real.log_pow]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [mul_div_cancel_right₀ _ hlog]
  exact ENNReal.ofReal_natCast k

theorem zeroStream_lowerBlockDivergence (k : ℕ) :
    lowerBlockDivergence zeroStream fairCoin k = (k : ℝ≥0∞) := by
  have he : blockKL zeroStream fairCoin k = fun _ => (k : ℝ≥0∞) :=
    funext (zeroStream_blockKL k)
  simp [lowerBlockDivergence, he]

theorem zeroStream_upperBlockDivergence (k : ℕ) :
    upperBlockDivergence zeroStream fairCoin k = (k : ℝ≥0∞) := by
  have he : blockKL zeroStream fairCoin k = fun _ => (k : ℝ≥0∞) :=
    funext (zeroStream_blockKL k)
  simp [upperBlockDivergence, he]

theorem zeroStream_lowerDivergence : lowerDivergence zeroStream fairCoin = 1 := by
  simp [lowerDivergence, zeroStream_lowerBlockDivergence, ENNReal.div_self]

theorem zeroStream_upperDivergence : upperDivergence zeroStream fairCoin = 1 := by
  simp [upperDivergence, zeroStream_upperBlockDivergence, ENNReal.div_self]

/-- The literal real right side of Theorem V.2 for this finite-divergence witness.
The toReal projection is justified here by the proved exact value one. -/
theorem E06_right_side (k : ℕ) :
    (upperBlockEntropy zeroStream k + (1 - (-1 : ℝ)) *
      (lowerDivergence zeroStream fairCoin).toReal) /
    (lowerEntropy zeroStream + (-1 : ℝ) *
      (lowerDivergence zeroStream fairCoin).toReal) = -2 := by
  rw [zeroStream_upperBlockEntropy, zeroStream_lowerEntropy, zeroStream_lowerDivergence]
  norm_num

/-- The counterexample satisfies all printed hypotheses and fails for every
positive block length. The dimension is the infimum over actual rational FSGs. 
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem V.2 (corrected). -/
theorem E06_parameter_range_counterexample :
    fairCoin.FullSupport ∧ (-1 : ℝ) < 1 ∧
    finiteStateDimension fairCoin zeroStream = 0 ∧
    lowerDivergence zeroStream fairCoin = 1 ∧
    ∀ k : ℕ, 0 < k → ¬ finiteStateDimension fairCoin zeroStream ≤
      (upperBlockEntropy zeroStream k + (1 - (-1 : ℝ)) *
        (lowerDivergence zeroStream fairCoin).toReal) /
      (lowerEntropy zeroStream + (-1 : ℝ) *
        (lowerDivergence zeroStream fairCoin).toReal) := by
  refine ⟨fairCoin_fullSupport, by norm_num, zeroStream_dimension,
    zeroStream_lowerDivergence, ?_⟩
  intro k _
  rw [E06_right_side, zeroStream_dimension]
  norm_num

/-- The printed binary-alphabet universal assertion itself is false. 
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem V.2 (corrected). -/
theorem E06_printed_universal_bound_false :
    ¬ (∀ (α : LetterDistribution 2), α.FullSupport → ∀ x : ℕ → Fin 2,
      ∀ γ : ℝ, γ < 1 → ∃ k : ℕ, 0 < k ∧
        finiteStateDimension α x ≤
          (upperBlockEntropy x k + (1-γ) * (lowerDivergence x α).toReal) /
          (lowerEntropy x + γ * (lowerDivergence x α).toReal)) := by
  intro h
  obtain ⟨k, hk, hb⟩ := h fairCoin fairCoin_fullSupport zeroStream (-1) (by norm_num)
  exact E06_parameter_range_counterexample.2.2.2.2 k hk hb

/-- Even restricting the universal claim to explicitly finite divergence does
not rescue it; no convention for the real projection of infinity is involved. 
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem V.2 (corrected). -/
theorem E06_printed_finite_divergence_bound_false :
    ¬ (∀ (α : LetterDistribution 2), α.FullSupport → ∀ x : ℕ → Fin 2,
      lowerDivergence x α ≠ ∞ → ∀ γ : ℝ, γ < 1 → ∃ k : ℕ, 0 < k ∧
        finiteStateDimension α x ≤
          (upperBlockEntropy x k + (1-γ) * (lowerDivergence x α).toReal) /
          (lowerEntropy x + γ * (lowerDivergence x α).toReal)) := by
  intro h
  obtain ⟨k, hk, hb⟩ := h fairCoin fairCoin_fullSupport zeroStream
    (by simp [zeroStream_lowerDivergence]) (-1) (by norm_num)
  exact E06_parameter_range_counterexample.2.2.2.2 k hk hb

end
end Agafonov.ADSDDimensionCounterexample
