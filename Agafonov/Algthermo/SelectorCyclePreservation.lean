import Agafonov.Algthermo.SelectorBoundedReplay

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped Classical

/-- Exact selected capital and positive lower density transfer a
successful subunit gale to a successful subunit input gale. -/
theorem positiveDensityGale_transfer {b q r k l : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) l)
    (x : ℕ → Fin b) (P : ℕ → Prop) (hP : PositiveDensity P)
    (hcap : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P) (retained P n)))
    (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hslt : s < 1)
    (hwin : Success (G.gale c s) (output x P)) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ Success (H.gale c u) x := by
  obtain ⟨δ, hδ, hfreq⟩ := hP
  have hδle : δ ≤ 1 := by
    obtain ⟨n, hn⟩ := hfreq.exists
    exact hn.trans (frequency_mem_unitInterval P n).2
  have hInf := positiveDensity_infinite P ⟨δ, hδ, hfreq⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (rank_time_upper_of_eventual_frequency P hInf hδ hfreq)
  let u : ℝ := 1 - (1 - s) * δ
  have hu0 : 0 ≤ u := by
    apply sub_nonneg.mpr
    calc
      (1 - s) * δ ≤ (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left hδle (sub_nonneg.mpr hslt.le)
      _ = 1 - s := mul_one _
      _ ≤ 1 := sub_le_self _ hs
  have hu1 : u < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hslt) hδ)
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨u, hu0, hu1, ?_⟩
  intro M
  obtain ⟨j, hj, hw⟩ :=
    (success_iff_limsupInfinite (G.gale c s) (output x P)).mp hwin M J
  let n := Nat.nth P j
  have hrank : retained P n = j :=
    (retained_eq_natCount P n).trans (Nat.count_nth_of_infinite hInf j)
  have htime : (n : ℝ) ≤ (j : ℝ) / δ := hJ j hj
  have hlinear : δ * (n : ℝ) ≤ (retained P n : ℝ) := by
    rw [hrank, mul_comm]
    exact (le_div_iff₀ hδ).mp htime
  have hexp : (s - 1) * (retained P n : ℝ) ≤ (u - 1) * (n : ℝ) := by
    calc
      _ ≤ (s - 1) * (δ * (n : ℝ)) :=
        mul_le_mul_of_nonpos_left hlinear (sub_nonpos.mpr hslt.le)
      _ = _ := by dsimp only [u]; ring
  have hcompare :
      G.gale c s (prefixList (output x P) (retained P n)) ≤
        H.gale c u (prefixList x n) := by
    simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
      Fintype.card_fin, prefix_length, hcap n]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hbR hexp)
      (mul_nonneg hc (G.finiteNormalizedCapital_nonneg _))
  refine ⟨n, ?_⟩
  apply le_trans _ hcompare
  rw [hrank]
  exact hw

/-- Positive density and exact capital also transfer ordinary
unbounded success, with no rate hypothesis. -/
theorem positiveDensitySuccess_transfer {b q r k l : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) l)
    (x : ℕ → Fin b) (P : ℕ → Prop) (hP : PositiveDensity P)
    (hcap : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P) (retained P n)))
    (hwin : Success G.finiteNormalizedCapital (output x P)) :
    Success H.finiteNormalizedCapital x := by
  intro M
  obtain ⟨j, hj⟩ := hwin M
  obtain ⟨n, _, hn⟩ := positiveDensity_rank_exists P hP j
  refine ⟨n, ?_⟩
  rw [hcap n, hn]
  exact hj

/-- Bounded discrepancy for a proper one-head finite selector transfers
both full adaptive dimension and adaptive randomness at the same head
count. The two conclusions use different success arguments. -/
theorem selectorBounded_preservation {q h : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hh : 0 < h)
    (x : ℕ → Fin 2) (hp : PositiveDensity (selectorPhysicalFlag S x))
    (hd : BoundedDiscrepancy (selectorPhysicalFlag S x)) :
    (DimensionNormal h x → DimensionNormal h (output x (selectorPhysicalFlag S x))) ∧
    (AdaptiveRandom h x → AdaptiveRandom h (output x (selectorPhysicalFlag S x))) := by
  let P := selectorPhysicalFlag S x
  let y := output x P
  constructor
  · intro hx
    change adim h {y} = 1
    apply le_antisymm (adim_le_one (by decide) hh {y})
    unfold adim
    have hne : (adaptiveSuccessParameters h {y}).Nonempty :=
      ⟨2, adaptiveParameters_above_one (by decide) hh {y} (by norm_num)⟩
    apply le_csInf hne
    intro s hs
    by_cases hle : 1 ≤ s
    · exact hle
    · exfalso
      obtain ⟨_, hs0, r, _, G, c, hc, hS⟩ := hs
      obtain ⟨t, H, hcap⟩ := exists_selectorReplay_capital S G x hd
      obtain ⟨u, hu0, hu1, hwin⟩ :=
        positiveDensityGale_transfer (by decide) G H x P hp hcap c s hc hs0
          (lt_of_not_ge hle) (hS y (by simp))
      have ht : 0 < t := Nat.zero_lt_of_lt H.start.isLt
      have hm : u ∈ adaptiveSuccessParameters h {x} := by
        refine ⟨hh, hu0, t, ht, H, c, hc, ?_⟩
        intro z hz
        have he : z = x := Set.mem_singleton_iff.mp hz
        rw [he]
        exact hwin
      have hbad := adim_le_of_mem hm
      have hx' : adim h {x} = 1 := hx
      rw [hx'] at hbad
      exact (not_le_of_gt hu1) hbad
  · intro hx r G hwin
    obtain ⟨t, H, hcap⟩ := exists_selectorReplay_capital S G x hd
    exact hx t H (positiveDensitySuccess_transfer G H x P hp hcap hwin)

/-- The sufficient direction of the cycle criterion at every positive
finite head count, with no extra physical head. -/
theorem selectorBalance_preserves_dimension {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S) :
    ∀ h : ℕ, 0 < h → OneHeadPreserves S (DimensionNormal h) (DimensionNormal h) := by
  intro h hh
  change ∀ x : ℕ → Fin 2, DimensionNormal h x →
    PositiveDensity (selectorPhysicalFlag S x) →
    DimensionNormal h (output x (selectorPhysicalFlag S x))
  intro x hx hp
  have hd := selectorBalanced_dimensionDiscrepancy S hbalance hh x hx hp
  exact (selectorBounded_preservation S hh x hp hd).1 hx

/-- The cycle condition also suffices for adaptive randomness at each
positive finite head count. -/
theorem selectorBalance_preserves_random {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S) :
    ∀ h : ℕ, 0 < h → OneHeadPreserves S (AdaptiveRandom h) (AdaptiveRandom h) := by
  intro h hh
  change ∀ x : ℕ → Fin 2, AdaptiveRandom h x →
    PositiveDensity (selectorPhysicalFlag S x) →
    AdaptiveRandom h (output x (selectorPhysicalFlag S x))
  intro x hx hp
  have hd := selectorBalanced_randomDiscrepancy S hbalance hh x hx hp
  exact (selectorBounded_preservation S hh x hp hd).2 hx

/-- The other sufficient direction is obtained by specializing to
head count two on an all-head-normal tape. -/
theorem selectorBalance_preserves_allHeadNormal {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S) :
    OneHeadPreserves S AllHeadNormal (DimensionNormal 2) := by
  change ∀ x : ℕ → Fin 2, AllHeadNormal x →
    PositiveDensity (selectorPhysicalFlag S x) →
    DimensionNormal 2 (output x (selectorPhysicalFlag S x))
  intro x hx hp
  exact selectorBalance_preserves_dimension S hbalance 2 (by decide)
    x (hx 2 (by decide)) hp

/-- Failure of cycle balance is localized to one reachable closed
communicating class containing a retained state. -/
theorem selectorUnbalanced_class {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbad : ¬ SelectorCycleBalance S) :
    ∃ C : Finset (Fin q), ClosedLetterClass S.step C ∧
      (∃ w, S.run S.start w ∈ C) ∧ (∃ z ∈ C, S.keep z = true) ∧
      ¬ (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ w : List (Fin 2),
        w ≠ [] → S.run z w = z →
          ((S.select z w).length : ℝ) = δ * w.length) := by
  classical
  by_cases he : ∃ C : Finset (Fin q), ClosedLetterClass S.step C ∧
      (∃ w, S.run S.start w ∈ C) ∧ (∃ z ∈ C, S.keep z = true) ∧
      ¬ (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ w : List (Fin 2),
        w ≠ [] → S.run z w = z →
          ((S.select z w).length : ℝ) = δ * w.length)
  · exact he
  · exfalso
    apply hbad
    intro C hC hreach hkeep
    by_cases hratio : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ w : List (Fin 2),
        w ≠ [] → S.run z w = z →
          ((S.select z w).length : ℝ) = δ * w.length
    · exact hratio
    · exact (he ⟨C, hC, hreach, hkeep, hratio⟩).elim

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.positiveDensityGale_transfer
#print axioms Agafonov.Algthermo.positiveDensitySuccess_transfer
#print axioms Agafonov.Algthermo.selectorBounded_preservation
#print axioms Agafonov.Algthermo.selectorBalance_preserves_dimension
#print axioms Agafonov.Algthermo.selectorBalance_preserves_random
#print axioms Agafonov.Algthermo.selectorBalance_preserves_allHeadNormal
#print axioms Agafonov.Algthermo.selectorUnbalanced_class
