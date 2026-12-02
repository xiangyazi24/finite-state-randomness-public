import Agafonov.Algthermo.DiscrepancyReplayBounds
import Agafonov.Algthermo.SelectedHeadCount
import Agafonov.Algthermo.QuotaCapitalTransfer

namespace Agafonov.Algthermo

open Multihead Filter
open scoped Classical

noncomputable section

/-- Positive density suffices for surjectivity of the retained rank;
exact quota is not needed. -/
theorem densityRetained_surjective (P : ℕ → Prop)
    (hP : PositiveDensity P) : Function.Surjective (retained P) := by
  intro j
  obtain ⟨n, _, hn⟩ := positiveDensity_rank_exists P hP j
  exact ⟨n, hn⟩

/-- A positive slope at most one supplies a uniform lower retained
rank bound at all sufficiently late physical times. -/
theorem densityRetained_positiveSlope (P : ℕ → Prop)
    (hP : PositiveDensity P) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ T : ℕ, ∀ n ≥ T,
      δ * (n : ℝ) ≤ (retained P n : ℝ) := by
  obtain ⟨δ, hδ, htail⟩ := positiveDensity_retained_lower P hP
  obtain ⟨T, hT⟩ := eventually_atTop.mp htail
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, T, ?_⟩
  intro n hn
  exact (mul_le_mul_of_nonneg_right (min_le_left δ 1)
    (Nat.cast_nonneg n)).trans (hT n hn)

/-- A capital-preserving lift transfers fair-parameter success whenever
all output ranks are attained. -/
theorem densitySuccess_transfer {b q p h t : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) t)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin p) h)
    (x : ℕ → Fin b) (P : ℕ → Prop) (hP : PositiveDensity P)
    (hcapital : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P) (retained P n)))
    (hwin : Success G.finiteNormalizedCapital (output x P)) :
    Success H.finiteNormalizedCapital x := by
  intro B
  obtain ⟨j, hj⟩ := hwin B
  obtain ⟨n, hn⟩ := densityRetained_surjective P hP j
  refine ⟨n, ?_⟩
  rw [hcapital n, hn]
  exact hj

/-- A successful output gale with a parameter below one gives a
successful input gale with a parameter still strictly below one.
This uses the physical-to-output density, not an equivalence of
adaptive randomness and full dimension. -/
theorem densityGale_transfer {b q p h t : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) t)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin p) h)
    (x : ℕ → Fin b) (P : ℕ → Prop) (hP : PositiveDensity P)
    (hcapital : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P) (retained P n)))
    (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hslt : s < 1)
    (hwin : Success (G.gale c s) (output x P)) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ Success (H.gale c u) x := by
  obtain ⟨δ, hδ, hδle, T, hT⟩ := densityRetained_positiveSlope P hP
  let u : ℝ := 1 - (1 - s) * δ
  have hu : 0 ≤ u := by
    apply sub_nonneg.mpr
    calc
      (1 - s) * δ ≤ (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left hδle (sub_nonneg.mpr hslt.le)
      _ = 1 - s := mul_one _
      _ ≤ 1 := sub_le_self _ hs
  have hult : u < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hslt) hδ)
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨u, hu, hult, ?_⟩
  intro B
  obtain ⟨j, hj, hw⟩ :=
    (success_iff_limsupInfinite (G.gale c s) (output x P)).mp hwin
      B (retained P T + 1)
  obtain ⟨n, hn⟩ := densityRetained_surjective P hP j
  have hTn : T ≤ n := by
    apply Nat.le_of_not_gt
    intro hbad
    have hm := retainedMonotone P hbad.le
    omega
  have hexp : (s - 1) * (retained P n : ℝ) ≤ (u - 1) * (n : ℝ) := by
    calc
      _ ≤ (s - 1) * (δ * (n : ℝ)) :=
        mul_le_mul_of_nonpos_left (hT n hTn) (sub_nonpos.mpr hslt.le)
      _ = _ := by dsimp only [u]; ring
  have hcompare :
      G.gale c s (prefixList (output x P) (retained P n)) ≤
        H.gale c u (prefixList x n) := by
    simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
      Fintype.card_fin, prefix_length, hcapital n]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hbR hexp)
      (mul_nonneg hc (G.finiteNormalizedCapital_nonneg _))
  refine ⟨n, ?_⟩
  apply le_trans _ hcompare
  rw [hn]
  exact hw

/-- The two adaptive conclusions follow from an exact finite-state
capital compiler with the stated number of heads. The compiler premise
is a machine-level identity, not a normality hypothesis. -/
theorem densityAdaptiveCapitalTransfer {b g r : ℕ} (hb : 2 ≤ b)
    (hg : 0 < g) (hr : 0 < r) (x : ℕ → Fin b) (P : ℕ → Prop)
    (hP : PositiveDensity P)
    (hcompiler : ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (r - 1)),
      ∃ (p : ℕ) (H : AdaptiveMultiheadGambler (Fin b) (Fin p) (g * r - 1)),
        ∀ n, H.finiteNormalizedCapital (prefixList x n) =
          G.finiteNormalizedCapital (prefixList (output x P) (retained P n))) :
    (DimensionNormal (g * r) x → DimensionNormal r (output x P)) ∧
      (AdaptiveRandom (g * r) x → AdaptiveRandom r (output x P)) := by
  have hgr : 0 < g * r := Nat.mul_pos hg hr
  constructor
  · intro hx
    by_cases hy : DimensionNormal r (output x P)
    · exact hy
    · exfalso
      let y := output x P
      have hle : adim r {y} ≤ 1 := adim_le_one hb hr {y}
      have hlt : adim r {y} < 1 := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact (hy h).elim
      have hne : (adaptiveSuccessParameters r ({y} : Set (ℕ → Fin b))).Nonempty :=
        ⟨2, adaptiveParameters_above_one hb hr {y} (by norm_num)⟩
      change sInf (adaptiveSuccessParameters r ({y} : Set (ℕ → Fin b))) < 1 at hlt
      obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne hlt
      obtain ⟨_, hs0, q, _, G, c, hc, hsuccess⟩ := hs
      obtain ⟨p, H, hH⟩ := hcompiler q G
      obtain ⟨u, hu0, hult, hwin⟩ := densityGale_transfer hb G H x P hP
        hH c s hc hs0 hslt (hsuccess y (by simp))
      have hp : 0 < p := by
        have h := H.start.isLt
        omega
      have hmem : u ∈ adaptiveSuccessParameters (g * r) {x} := by
        refine ⟨hgr, hu0, p, hp, H, c, hc, ?_⟩
        intro z hz
        have he : z = x := Set.mem_singleton_iff.mp hz
        rw [he]
        exact hwin
      have hbad := adim_le_of_mem hmem
      have he : adim (g * r) {x} = 1 := hx
      rw [he] at hbad
      exact (not_le_of_gt hult) hbad
  · intro hx q G hw
    obtain ⟨p, H, hH⟩ := hcompiler q G
    exact hx p H (densitySuccess_transfer G H x P hP hH hw)


/-- It suffices to compile bounded-discrepancy finite rules, rather
than observation languages with possibly infinitely many rejecting
residual classes. This reduction uses the exact capital identity,
not an assumption of either preservation conclusion. -/
theorem discrepancySelection_of_finiteReplay
    (hcompile : ∀ {g r : ℕ}, 0 < g → 0 < r →
      ∀ (A : Type) [Fintype A] (S : SelectionRule 2 (g - 1) A)
        (x : ℕ → Fin 2),
      let P := fun n => S.accepts (S.run x n).1 = true
      BoundedDiscrepancy P →
      ∀ q (H : AdaptiveMultiheadGambler (Fin 2) (Fin q) (r - 1)),
        ∃ p, ∃ J : AdaptiveMultiheadGambler (Fin 2) (Fin p) (g * r - 1),
          ∀ n, J.finiteNormalizedCapital (prefixList x n) =
            H.finiteNormalizedCapital (prefixList (output x P) (retained P n))) :
    DiscrepancySelectionStatement := by
  intro g r hg hr q G L hL x
  let P : ℕ → Prop := fun n => history G x n ∈ L
  change BoundedDiscrepancy P →
    (DimensionNormal (g * r) x → DimensionNormal r (output x P)) ∧
    (AdaptiveRandom (g * r) x → AdaptiveRandom r (output x P))
  intro hd
  obtain ⟨A, hA, S, he⟩ :=
    discrepancyFiniteLanguage (by decide : 2 ≤ (2 : ℕ)) G L hL x hd
  letI : Fintype A := hA
  have hdS : BoundedDiscrepancy (fun n => S.accepts (S.run x n).1 = true) := by
    rw [he]
    exact hd
  apply densityAdaptiveCapitalTransfer (by decide : 2 ≤ (2 : ℕ))
    hg hr x P (discrepancyDensity P hd)
  intro m H
  obtain ⟨p, J, hJ⟩ := hcompile hg hr A S x hdS m H
  refine ⟨p, J, ?_⟩
  intro n
  have h := hJ n
  rw [he] at h
  exact h

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.densityRetained_surjective
#print axioms Agafonov.Algthermo.densityRetained_positiveSlope
#print axioms Agafonov.Algthermo.densitySuccess_transfer
#print axioms Agafonov.Algthermo.densityGale_transfer
#print axioms Agafonov.Algthermo.densityAdaptiveCapitalTransfer
#print axioms Agafonov.Algthermo.discrepancySelection_of_finiteReplay
