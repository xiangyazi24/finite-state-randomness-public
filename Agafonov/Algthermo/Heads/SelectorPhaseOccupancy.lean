module
public import Agafonov.Algthermo.Heads.SelectorPhaseGrid
public import Agafonov.Algthermo.Heads.SelectorLagGridTail
@[expose] public section

/-!
# Simultaneous lag counts in the regular selector phases

At a regular grid block (§3.9.3), the copied duration uses the
same lag through its whole rank window. A stride larger than
twice that lag orders all stopped windows in its row.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The earliest retained pair at which the copied duration
estimate for a regular block is conditioned. -/
def selectorPhaseLagStart (j k : ℕ) : ℕ :=
  flagBlockStart k-2*selectorPhaseLag j

/-- The grid stride used to make the conditioning words ordered. -/
def selectorPhaseStride (j : ℕ) : ℕ := 2*selectorPhaseLag j+1

private theorem flagBlockStart_add_le (i j : ℕ) :
    flagBlockStart i+j ≤ flagBlockStart (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,Nat.add_succ]
    exact (Nat.succ_le_succ ih).trans (flagBlockStart_strictMono (Nat.lt_succ_self _))

private theorem selectorPhaseLag_order (j i k : ℕ) (h : i+selectorPhaseStride j ≤ k)
    (hi : selectorPhaseRegular j i) (hk : selectorPhaseRegular j k) :
    selectorPhaseLagStart j i+2*selectorPhaseLag j < selectorPhaseLagStart j k := by
  have h₁ := hi.1
  have h₂ := hk.1
  have h₃ := (flagBlockStart_add_le i (selectorPhaseStride j)).trans
    (flagBlockStart_strictMono.monotone h)
  unfold selectorPhaseLagStart selectorPhaseStride at *
  omega

/-- The regular block lags satisfy the simultaneous grid bounds
whenever the deterministic union of tails is summable. -/
theorem selectorPhase_ae_occupation {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (hs : s ∈ C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (B Z w : ℕ → ℕ) (t : ℕ → ℝ), (∀ j, 0 ≤ t j) →
      (∑' j, ((B j+1 : ℕ) : ℝ≥0∞)^2*((Z j+1 : ℕ) : ℝ≥0∞)*(selectorPhaseStride j : ℝ≥0∞)*
        ENNReal.ofReal ((2 : ℝ)^(-t j))) ≠ ∞ →
      let κ (j : ℕ) := (q : ℝ)*(w j : ℝ)*(D/Real.sqrt (((2*selectorPhaseLag j : ℕ) : ℝ)+1))
      ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∀ᶠ j : ℕ in atTop,
        ∀ a L b, a+L ≤ B j → b ≤ Z j →
          (((Finset.Ico a (a+L)).filter (fun i => x ∈
            selectorLagRow S s selectorCycleLag (selectorPhaseLagStart j) (selectorPhaseRegular j)
              (selectorPhaseLag j) b (w j) i)).card : ℝ) ≤
            2*κ j*(L : ℝ)+(selectorPhaseStride j : ℝ)*(t j+1) := by
  obtain ⟨D,hD,hA⟩ := selectorPairLag_band_le S C hC z hz hk hbad
  refine ⟨D,hD,?_⟩
  intro B Z w t ht hsum κ
  have hLag (j : ℕ) : 0 < selectorPhaseLag j := by unfold selectorPhaseLag; positivity
  apply selectorLagGrid_ae_uniform S s selectorCycleLag selectorPhaseLagStart selectorPhaseRegular
    selectorPhaseLag selectorPhaseStride B Z w hLag
    (fun j => by unfold selectorPhaseStride; omega) κ t (fun j => by unfold κ; positivity)
    ht selectorPhaseLag_order _ hsum
  intro j b _ i hi v hv
  have H := hA s hs selectorCycleLag (selectorPhaseLagStart j i) (selectorPhaseLag j)
    b (w j) (hLag j) v hv (selectorPhaseRegular_delay j i hi)
  have hc : (q : ℝ≥0∞)*ENNReal.ofReal (D/Real.sqrt (((2*selectorPhaseLag j : ℕ) : ℝ)+1))*
      (w j : ℝ≥0∞) = ENNReal.ofReal (κ j) := by
    unfold κ
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    ac_rfl
  change fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s selectorCycleLag) x v.length = v} ∩
    selectorPairLagBand S s selectorCycleLag (selectorPhaseLagStart j i) (selectorPhaseLag j) b (w j)) ≤ _ at H
  simpa only [← hc,mul_assoc] using H

end
end Agafonov.Algthermo.Heads
