import Agafonov.Wall1949.WallOVMetricRelative
import Agafonov.Wall1949.WallOVTransversality
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite positive top gaps in Wall's metric argument

Wall (1949), Section 2, item A2: finite signed truncations have summably
small sublevel sets. Borel--Cantelli gives a positive gap uniform over
all signed streams with a prescribed positive top exponent. Removing
leading zero digits gives uniformity for every bounded range of tops.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace Agafonov.Wall1949

private def topGapRadius (s L : ℕ) : ℝ := 4 * 11 ^ s * (1 / 10 : ℝ) ^ L

private def topGapDigits (L : ℕ) (p : Fin (L + 1) → Fin 3) (j : ℕ) : ℤ :=
  if hj : j < L + 1 then ((p ⟨j, hj⟩ : ℕ) : ℤ) - 1 else 0

private theorem topGapDigits_signed (L : ℕ) (p : Fin (L + 1) → Fin 3) :
    IsSigned (topGapDigits L p) := by
  intro j
  unfold topGapDigits
  split_ifs with hj
  · have hp := (p ⟨j, hj⟩).isLt
    omega
  · exact Or.inr (Or.inl rfl)

private def topGapPatternSet (h s L : ℕ) (p : Fin (L + 1) → Fin 3) : Set ℝ :=
  {β | β ∈ G ∧ topGapDigits L p 0 ≠ 0 ∧
    |signedTruncationFunction h s L (topGapDigits L p) β| ≤ topGapRadius s L}

private def topGapBad (h s L : ℕ) : Set ℝ :=
  ⋃ p : Fin (L + 1) → Fin 3, topGapPatternSet h s L p

private theorem topGapPatternSet_measure (h s L : ℕ) (hs : 1 ≤ s)
    (p : Fin (L + 1) → Fin 3) :
    volume (topGapPatternSet h s L p) ≤ ENNReal.ofReal (4 * topGapRadius s L) := by
  by_cases hp : topGapDigits L p 0 = 0
  · have he : topGapPatternSet h s L p = ∅ := by
      ext β
      simp [topGapPatternSet, hp]
    rw [he, measure_empty]
    exact bot_le
  · calc
      volume (topGapPatternSet h s L p) ≤
          volume {β : ℝ | β ∈ G ∧
            |signedTruncationFunction h s L (topGapDigits L p) β| ≤
              topGapRadius s L} :=
        measure_mono (fun _ hβ => ⟨hβ.1, hβ.2.2⟩)
      _ ≤ _ := signedTruncation_sublevel h s L (topGapDigits L p) hs
        (topGapDigits_signed L p) hp

private theorem topGapBad_measure (h s L : ℕ) (hs : 1 ≤ s) :
    volume (topGapBad h s L) ≤
      ENNReal.ofReal (48 * 11 ^ s * (3 / 10 : ℝ) ^ L) := by
  calc
    volume (topGapBad h s L) ≤
        ∑ p : Fin (L + 1) → Fin 3, volume (topGapPatternSet h s L p) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ _p : Fin (L + 1) → Fin 3,
        ENNReal.ofReal (4 * topGapRadius s L) :=
      Finset.sum_le_sum (fun p _ => topGapPatternSet_measure h s L hs p)
    _ = ENNReal.ofReal (48 * 11 ^ s * (3 / 10 : ℝ) ^ L) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      unfold topGapRadius
      simp only [pow_succ, div_pow, one_pow]
      ring

private theorem topGapBad_eventually (h s : ℕ) (hs : 1 ≤ s) :
    ∀ᵐ β ∂volume, ∀ᶠ L in atTop, β ∉ topGapBad h s L := by
  have hsum : Summable (fun L : ℕ => 48 * (11 : ℝ) ^ s * (3 / 10 : ℝ) ^ L) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 10)
      (by norm_num : (3 / 10 : ℝ) < 1)).mul_left _
  apply ae_eventually_notMem
  exact ne_of_lt ((ENNReal.tsum_le_tsum (fun L => topGapBad_measure h s L hs)).trans_lt
    hsum.tsum_ofReal_lt_top)

private theorem topGapTail_bound (β : ℝ) (s L : ℕ) (hβ : β ∈ G)
    (σ : ℕ → ℤ) (hσ : IsSigned σ) :
    ‖signedValue β (s : ℤ) σ - signedSum β (s : ℤ) σ L‖ ≤
      topGapRadius s L / 2 := by
  have hβpos : 0 < β := by have := hβ.1; linarith
  have hq : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
  have hqle : β⁻¹ ≤ (1 / 10 : ℝ) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hβ.1.le
  have hden : 0 < 1 - β⁻¹ := by linarith
  have hfac0 : 0 ≤ (1 - β⁻¹)⁻¹ := inv_nonneg.mpr hden.le
  have hfactor : (1 - β⁻¹)⁻¹ ≤ (2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hden).2
    linarith
  have hpow : β ^ s ≤ (11 : ℝ) ^ s := pow_le_pow_left₀ hβpos.le hβ.2.le s
  have htail := signedValue_tail_bound β (s : ℤ) σ L hβ.1 hσ
  rw [zpow_natCast] at htail
  calc
    _ ≤ β ^ s * (β⁻¹) ^ (L + 1) * (1 - β⁻¹)⁻¹ := htail
    _ ≤ 11 ^ s * (1 / 10 : ℝ) ^ (L + 1) * 2 := by
      gcongr
    _ ≤ topGapRadius s L / 2 := by
      unfold topGapRadius
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 11) s,
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) L]

private theorem topGap_pattern_representation (L : ℕ) (σ : ℕ → ℤ)
    (hσ : IsSigned σ) :
    ∃ p : Fin (L + 1) → Fin 3, ∀ j, j < L + 1 → topGapDigits L p j = σ j := by
  let p : Fin (L + 1) → Fin 3 := fun j =>
    ⟨(σ j + 1).toNat, by rcases hσ j with h | h | h <;> simp [h]⟩
  refine ⟨p, ?_⟩
  intro j hj
  unfold topGapDigits
  rw [dif_pos hj]
  rcases hσ j with h | h | h <;> simp [p, h]

private theorem topGap_of_not_bad (h s L : ℕ) (β : ℝ) (hβ : β ∈ G)
    (hbad : β ∉ topGapBad h s L) :
    ∀ σ : ℕ → ℤ, IsSigned σ → σ 0 ≠ 0 →
      topGapRadius s L / 2 ≤ |(h : ℝ) + signedValue β (s : ℤ) σ| := by
  intro σ hσ htop
  obtain ⟨p, hp⟩ := topGap_pattern_representation L σ hσ
  have heq : signedTruncationFunction h s L (topGapDigits L p) β =
      (h : ℝ) + signedSum β (s : ℤ) σ L := by
    unfold signedTruncationFunction signedSum signedTerm
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hp j (Finset.mem_range.mp hj)]
  have hsmall : topGapRadius s L < |(h : ℝ) + signedSum β (s : ℤ) σ L| := by
    apply lt_of_not_ge
    intro hle
    apply hbad
    apply mem_iUnion.mpr
    refine ⟨p, hβ, ?_, ?_⟩
    · rw [hp 0 (by omega)]
      exact htop
    · rw [heq]
      exact hle
  have htail := topGapTail_bound β s L hβ σ hσ
  have htriangle : |(h : ℝ) + signedSum β (s : ℤ) σ L| ≤
      |(h : ℝ) + signedValue β (s : ℤ) σ| +
        ‖signedValue β (s : ℤ) σ - signedSum β (s : ℤ) σ L‖ := by
    rw [Real.norm_eq_abs]
    calc
      _ = |((h : ℝ) + signedValue β (s : ℤ) σ) -
          (signedValue β (s : ℤ) σ - signedSum β (s : ℤ) σ L)| := by
        congr 1
        ring
      _ ≤ _ := abs_sub _ _
  linarith

/-- Almost every base admits a positive separation for each nonzero
leading digit and each prescribed positive top exponent. -/
theorem ae_positiveTopGap :
    ∀ᵐ β ∂(volume.restrict G), ∀ h s : ℕ, 1 ≤ s →
      ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℕ → ℤ, IsSigned σ → σ 0 ≠ 0 →
        δ ≤ |(h : ℝ) + signedValue β (s : ℤ) σ| := by
  have heach (h s : ℕ) : ∀ᵐ β ∂volume, 1 ≤ s →
      ∀ᶠ L in atTop, β ∉ topGapBad h s L := by
    by_cases hs : 1 ≤ s
    · filter_upwards [topGapBad_eventually h s hs] with β hβ using fun _ => hβ
    · filter_upwards with β using fun h => (hs h).elim
  have hall : ∀ᵐ β ∂volume, ∀ h s : ℕ, 1 ≤ s →
      ∀ᶠ L in atTop, β ∉ topGapBad h s L :=
    ae_all_iff.2 (fun h => ae_all_iff.2 (heach h))
  have hrestrict := ae_restrict_of_ae (s := G) hall
  filter_upwards [hrestrict, ae_restrict_mem measurableSet_Ioo] with β hgood hβ
  intro h s hs
  obtain ⟨L, hL⟩ := (hgood h s hs).exists
  refine ⟨topGapRadius s L / 2, ?_, topGap_of_not_bad h s L β hβ hL⟩
  unfold topGapRadius
  positivity

private theorem topGap_shift_zero (β : ℝ) (s : ℕ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) (hzero : σ 0 = 0) :
    signedValue β (s : ℤ) σ =
      signedValue β ((s : ℤ) - 1) (fun j => σ (j + 1)) := by
  have hsplit := (signedTerm_summable β (s : ℤ) σ hβ hσ).sum_add_tsum_nat_add 1
  have htail : (∑' j : ℕ, signedTerm β (s : ℤ) σ (j + 1)) =
      signedValue β ((s : ℤ) - 1) (fun j => σ (j + 1)) := by
    apply tsum_congr
    intro j
    unfold signedTerm
    congr 2
    push_cast
    ring
  calc
    signedValue β (s : ℤ) σ =
        (∑ j ∈ Finset.range 1, signedTerm β (s : ℤ) σ j) +
          ∑' j : ℕ, signedTerm β (s : ℤ) σ (j + 1) := hsplit.symm
    _ = signedValue β ((s : ℤ) - 1) (fun j => σ (j + 1)) := by
      rw [htail]
      simp [signedTerm, hzero]

private theorem finitePositiveTopGap_of_positiveTopGap (β : ℝ) (hβ : β ∈ G)
    (hgap : ∀ h s : ℕ, 1 ≤ s → ∃ δ : ℝ, 0 < δ ∧
      ∀ σ : ℕ → ℤ, IsSigned σ → σ 0 ≠ 0 →
        δ ≤ |(h : ℝ) + signedValue β (s : ℤ) σ|) :
    FinitePositiveTopGap β := by
  intro h hh S
  have hind : ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℕ, s < N → ∀ σ : ℕ → ℤ, IsSigned σ →
        δ ≤ |(h : ℝ) + signedValue β (s : ℤ) σ| := by
    intro N
    induction N with
    | zero => exact ⟨1, by norm_num, by intro s hs; omega⟩
    | succ N ih =>
      obtain ⟨δ, hδ, hold⟩ := ih
      by_cases hN : N = 0
      · subst N
        refine ⟨8 / 9, by norm_num, ?_⟩
        intro s hs σ hσ
        have hszero : s = 0 := by omega
        subst s
        exact signedValue_nonpos_distance β 0 σ h hβ.1 hσ hh (by omega)
      · obtain ⟨ε, hε, hnew⟩ := hgap h N (by omega)
        refine ⟨min δ ε, lt_min hδ hε, ?_⟩
        intro s hs σ hσ
        by_cases hsN : s < N
        · exact (min_le_left _ _).trans (hold s hsN σ hσ)
        · have heq : s = N := by omega
          subst s
          by_cases hz : σ 0 = 0
          · have hshift := topGap_shift_zero β N σ hβ.1 hσ hz
            have hcast : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) := by omega
            rw [hcast] at hshift
            rw [hshift]
            exact (min_le_left _ _).trans
              (hold (N - 1) (by omega) (fun j => σ (j + 1)) (fun j => hσ (j + 1)))
          · exact (min_le_right _ _).trans (hnew σ hσ hz)
  obtain ⟨δ, hδ, hδbound⟩ := hind S
  exact ⟨δ, hδ, fun s _hs hs => hδbound s hs⟩

/-- Almost every beta in Wall's interval has uniform positive gaps for
every finite range of positive top exponents, including leading zeros. -/
theorem ae_finitePositiveTopGap :
    ∀ᵐ β ∂(volume.restrict G), β ∈ G ∧ FinitePositiveTopGap β := by
  filter_upwards [ae_positiveTopGap, ae_restrict_mem measurableSet_Ioo] with β hgap hβ
  exact ⟨hβ, finitePositiveTopGap_of_positiveTopGap β hβ hgap⟩

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.ae_positiveTopGap
#print axioms Agafonov.Wall1949.ae_finitePositiveTopGap
