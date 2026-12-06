module
public import Agafonov.Algthermo.Order.MaskDensityEntropy
public import Agafonov.Algthermo.Order.MaskZeroPadding
public import Agafonov.Algthermo.Order.RankPatchClock
@[expose] public section

/-!
# Non-determinism of an effective rank chart

In item 7, Theorem P, the effective charts cover all but a small upper
fraction of the selected ranks. If every chart were CD, their padded
union would approximate the full selector mask by a CD tape.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem frequency_missing_from_submask {e : ℕ → ℕ} (he : StrictMono e)
    (y : ℕ → Bool) (hy : ∀ t, y t = true → rangeIndicator e t = true)
    {δ : ℝ} (hsmall : ∀ᶠ M : ℕ in atTop, frequency (fun t => y (e t) = false) M < δ) :
    ∀ᶠ N : ℕ in atTop, frequency (fun t => rangeIndicator e t ≠ y t) N < δ := by
  have hco := rangeOneCount_tendsto_atTop e he
  filter_upwards [hco.eventually hsmall, hco.eventually (eventually_ge_atTop (1 : ℕ))]
    with N hN hm
  let M := rangeOneCount e N
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let A := (Finset.range N).filter (fun t => rangeIndicator e t ≠ y t)
  let B := (Finset.range M).filter (fun t => y (e t) = false)
  obtain ⟨hMN, hc, _⟩ := selectedRange_arbitrary_cutoff he N
  have hmask (t : ℕ) (ht : rangeIndicator e t ≠ y t) : rangeIndicator e t = true ∧ y t = false := by
    specialize hy t
    cases h₁ : rangeIndicator e t <;> cases h₂ : y t <;> simp_all
  have hcard : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (rangeOneCount e)
    · intro t ht
      obtain ⟨htN, hdiff⟩ := Finset.mem_filter.mp ht
      obtain ⟨htZ, htY⟩ := hmask t hdiff
      obtain ⟨j, hj⟩ := (rangeIndicator_eq_true_iff _ _).mp htZ
      have hjM := (hc j).mp (hj.symm ▸ Finset.mem_range.mp htN)
      rw [← hj, rangeIndicator_count_below he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjM, hj.symm ▸ htY⟩
    · intro t ht u hu heq
      obtain ⟨j, hj⟩ := (rangeIndicator_eq_true_iff _ _).mp (hmask _ (Finset.mem_filter.mp ht).2).1
      obtain ⟨k, hk⟩ := (rangeIndicator_eq_true_iff _ _).mp (hmask _ (Finset.mem_filter.mp hu).2).1
      rw [← hj, ← hk, rangeIndicator_count_below he, rangeIndicator_count_below he] at heq
      exact hj.symm.trans ((congrArg e heq).trans hk)
  apply lt_of_le_of_lt _ hN
  have hA : frequency (fun t => rangeIndicator e t ≠ y t) N = (A.card : ℝ) / N := by
    unfold frequency
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / N)
    ext t
    simp only [A, Finset.mem_filter]
  have hB : frequency (fun t => y (e t) = false) M = (B.card : ℝ) / M := by
    unfold frequency
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / M)
    ext t
    simp only [B, Finset.mem_filter]
  change frequency (fun t => rangeIndicator e t ≠ y t) N ≤ frequency (fun t => y (e t) = false) M
  rw [hA, hB]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM (by exact_mod_cast hMN))

private theorem zeroPaddedMask_at_anchor {D s n : ℕ} (hD : 0 < D) (hs : s < D) (x : ℕ → Bool) :
    zeroPaddedMask D s x (D*n+s) = x n := by
  unfold zeroPaddedMask
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, ite_eq_left rfl,
    Nat.mul_add_div hD, Nat.div_eq_of_lt hs, add_zero]

/-- If suitable charts can cover the ranks to every accuracy level,
  a non-CD selector has a suitable chart with non-CD effectivity. -/
theorem exists_nonCD_effective_patch {e : ℕ → ℕ} (he : StrictMono e) (hcd : ¬ ConditionFour e)
    {r : ℕ} (f : Fin r → AffineForm) (Good : ℕ → RankPatch r → Prop)
    (hcover : ∀ δ : ℝ, 0 < δ → ∃ (k : ℕ) (D : Fin k → ℕ) (p : Fin k → RankPatch r),
      (∀ i, 0 < D i ∧ (p i).residue < D i ∧ Good (D i) (p i)) ∧
      ∀ᶠ N : ℕ in atTop,
        frequency (fun t => ¬ ∃ i n, e t = D i * n + (p i).residue ∧ (p i).effective (D i) e f n) N < δ) :
    ∃ (D : ℕ) (p : RankPatch r), 0 < D ∧ p.residue < D ∧ Good D p ∧
      ¬ IsCompletelyDeterministic (fun n => decide (p.effective D e f n)) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_density_gap_of_not_cd (rangeIndicator e) hcd
  obtain ⟨k, D, p, hp, hsmall⟩ := hcover δ hδ
  by_contra hnone
  have hAll (D : ℕ) (p : RankPatch r) (hD : 0 < D) (hs : p.residue < D) (hG : Good D p) :
      IsCompletelyDeterministic (fun n => decide (p.effective D e f n)) := by
    by_contra hnc
    exact hnone ⟨D, p, hD, hs, hG, hnc⟩
  let z (i : Fin k) (n : ℕ) := decide ((p i).effective (D i) e f n)
  let y (t : ℕ) : Bool := decide (∃ i : Fin k, zeroPaddedMask (D i) (p i).residue (z i) t = true)
  have hz (i : Fin k) : IsCompletelyDeterministic (z i) :=
    hAll (D i) (p i) (hp i).1 (hp i).2.1 (hp i).2.2
  have hycd : IsCompletelyDeterministic y := (binary_vanishingBlockEntropy_iff _).mp
    ((VanishingBlockEntropy.fin_vector (fun i => zeroPaddedMask (D i) (p i).residue (z i))
      (fun i => (binary_vanishingBlockEntropy_iff _).mpr (cd_zeroPaddedMask (z i) (hz i) (hp i).1 _))).map
        (fun w : Fin k → Bool => decide (∃ i, w i = true)))
  have hy (t : ℕ) (ht : y t = true) : rangeIndicator e t = true := by
    obtain ⟨i, hi⟩ := of_decide_eq_true ht
    unfold zeroPaddedMask at hi
    split_ifs at hi with hm
    · have H := (of_decide_eq_true hi : (p i).effective (D i) e f (t / D i)).1
      rwa [← hm, Nat.div_add_mod] at H
  have hcover' : ∀ᶠ N : ℕ in atTop, frequency (fun t => y (e t) = false) N < δ := by
    filter_upwards [hsmall] with N hN
    apply lt_of_le_of_lt _ hN
    unfold frequency
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htN, hfalse⟩ := (@Finset.mem_filter ℕ (fun u => y (e u) = false)
      (fun u => Classical.propDecidable (y (e u) = false)) (Finset.range N) t).mp ht
    let uncovered (u : ℕ) := ¬ ∃ i n, e u = D i * n + (p i).residue ∧ (p i).effective (D i) e f n
    apply (@Finset.mem_filter ℕ uncovered (fun u => Classical.propDecidable (uncovered u))
      (Finset.range N) t).mpr
    refine ⟨htN, ?_⟩
    rintro ⟨i, n, hh, heff⟩
    have H : y (e t) = true := by
      apply decide_eq_true
      refine ⟨i, ?_⟩
      rw [hh, zeroPaddedMask_at_anchor (hp i).1 (hp i).2.1 (z i)]
      exact decide_eq_true heff
    simp [H] at hfalse
  exact hgap y hycd (frequency_missing_from_submask he y hy hcover')

end

end Agafonov.Algthermo.Order
