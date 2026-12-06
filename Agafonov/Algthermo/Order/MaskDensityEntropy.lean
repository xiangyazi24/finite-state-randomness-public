module
public import Agafonov.Algthermo.Order.ClockEntropy
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.Kamae1973.PredictorEntropy
@[expose] public section

/-!
# Complete determinism and the density of mask changes

The necessity argument of item 7, Theorem P uses the fact that a mask
with positive entropy has positive upper-density distance from the
completely deterministic masks. The difference of two binary words,
together with either word, determines the other.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem bool_sampleEntropy (z : ℕ → Bool) {N : ℕ} (hN : 0 < N) :
    sampleEntropy z N = Real.binEntropy (frequency (fun t => z t = true) N) := by
  let p (a : Bool) := frequency (fun t => z t = a) N
  have hsum : p false + p true = 1 := by
    simpa only [p, Fintype.sum_bool, add_comm] using sampleMass_sum z hN
  have hfalse : p false = 1 - p true := by linarith
  change finiteLawEntropy p = Real.binEntropy (p true)
  rw [finiteLawEntropy, Fintype.sum_bool, hfalse,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

private theorem bool_blockOneEntropy (z : ℕ → Bool) {N : ℕ} (hN : 0 < N) :
    finiteLawEntropy (empiricalLaw z N 1) =
      Real.binEntropy (frequency (fun t => z t = true) N) := by
  let pack (a : Bool) (_ : Fin 1) := a
  let read (w : Fin 1 → Bool) := w 0
  have hpack : pack ∘ z = blockSample z 1 := by
    funext t i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp only [pack, Function.comp_apply, blockSample, Fin.val_zero, add_zero]
  have hread : read ∘ blockSample z 1 = z := by
    funext t
    simp only [read, Function.comp_apply, blockSample, Fin.val_zero, add_zero]
  have hle := sampleEntropy_factor z pack hN
  have hge := sampleEntropy_factor (blockSample z 1) read hN
  rw [hpack] at hle
  rw [hread] at hge
  calc
    _ = sampleEntropy (blockSample z 1) N := (sampleEntropy_eq_blockEntropy z N 1).symm
    _ = sampleEntropy z N := le_antisymm hle hge
    _ = _ := bool_sampleEntropy z hN

private theorem entropyRatio_of_difference (x y : ℕ → Bool) (L N : ℕ) :
    0 < N → finiteLawEntropy (empiricalLaw x N L) ≤
      finiteLawEntropy (empiricalLaw y N L) +
        finiteLawEntropy (empiricalLaw (fun t => decide (x t ≠ y t)) N L) := by
  intro hN
  let e (t : ℕ) := decide (x t ≠ y t)
  let U (t : ℕ) := (blockSample y L t, blockSample e L t)
  let F (w : (Fin L → Bool) × (Fin L → Bool)) (i : Fin L) : Bool :=
    if w.2 i then !(w.1 i) else w.1 i
  have H : blockSample x L = F ∘ U := by
    funext t i
    simp only [F, U, e, blockSample, Function.comp_apply]
    have flip (a b : Bool) : a = (if decide (a ≠ b) then !b else b) := by
      cases a <;> cases b <;> decide
    exact flip _ _
  simp only [← sampleEntropy_eq_blockEntropy]
  rw [H]
  exact (sampleEntropy_factor U F hN).trans (sampleEntropy_pair _ _ hN)

/-- Every non-CD binary tape is eventually separated in upper
empirical disagreement density from every CD tape. -/
theorem exists_density_gap_of_not_cd (x : ℕ → Bool) (hx : ¬ IsCompletelyDeterministic x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℕ → Bool, IsCompletelyDeterministic y →
      ¬ (∀ᶠ N : ℕ in atTop, frequency (fun t => x t ≠ y t) N < δ) := by
  have hn : ¬ VanishingBlockEntropy x := mt (binary_vanishingBlockEntropy_iff x).mp hx
  unfold VanishingBlockEntropy at hn
  obtain ⟨ε, hε'⟩ := not_forall.mp hn
  obtain ⟨hε, hfail⟩ := Classical.not_imp.mp hε'
  have H (L : ℕ) (hL : 0 < L) : ε ≤ empiricalEntropyRatioLimsup x L :=
    le_of_not_gt (fun hlt => hfail ⟨L, hL, hlt⟩)
  obtain ⟨δ, hδ₀, hδ₁, hη⟩ := exists_binEntropy_endpoint_window (show 0 < ε / 2 by linarith)
  refine ⟨δ, hδ₀, fun y hy hclose => ?_⟩
  let z (t : ℕ) := decide (x t ≠ y t)
  have hOne : empiricalEntropyRatioLimsup z 1 ≤ ε / 4 := by
    unfold empiricalEntropyRatioLimsup
    apply limsup_le_of_le (empiricalEntropyRatio_lower z 1).isCoboundedUnder_le
    filter_upwards [hclose, eventually_ge_atTop (1 : ℕ)] with N hcl hN
    rw [Nat.cast_one, div_one, bool_blockOneEntropy z (by omega)]
    have hFreq : frequency (fun t => z t = true) N = frequency (fun t => x t ≠ y t) N := by
      simp [z]
    rw [hFreq]
    have hp := frequency_mem_unitInterval (fun t => x t ≠ y t) N
    linarith [hη _ hp.1 hp.2 (Or.inl hcl)]
  obtain ⟨L, hL, hsmall⟩ := (binary_vanishingBlockEntropy_iff y).mpr hy (ε / 3) (by linarith)
  have hz' : empiricalEntropyRatioLimsup z L ≤ ε / 4 :=
    (empiricalEntropyRatioLimsup_le_of_dvd z (by decide) hL (one_dvd L)).trans hOne
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hbd : ∀ᶠ N : ℕ in atTop, finiteLawEntropy (empiricalLaw x N L) / (L : ℝ) ≤ 2 * ε / 3 := by
    filter_upwards [eventually_lt_of_limsup_lt hsmall (empiricalEntropyRatio_upper y L),
      eventually_lt_of_limsup_lt (hz'.trans_lt (by linarith : ε / 4 < ε / 3))
        (empiricalEntropyRatio_upper z L), eventually_ge_atTop (1 : ℕ)] with N hY hZ hN
    have H' := div_le_div_of_nonneg_right (entropyRatio_of_difference x y L N (by omega)) hL'.le
    rw [add_div] at H'
    linarith
  have hlim : empiricalEntropyRatioLimsup x L ≤ 2 * ε / 3 :=
    limsup_le_of_le (empiricalEntropyRatio_lower x L).isCoboundedUnder_le hbd
  linarith [H L hL]

end

end Agafonov.Algthermo.Order
