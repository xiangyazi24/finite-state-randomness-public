module
public import Agafonov.Algthermo.Heads.CopyOutputCylinders
public import Agafonov.Algthermo.Heads.CopyOutputUpper
public import Agafonov.Algthermo.Heads.FlaggedCopyTape
public import Agafonov.Algthermo.AdaptiveGambling
@[expose] public section

/-!
# Assembling the flag-and-copy witness

For Theorem E of *Selection-based multi-head Kamae–Weiss* (§3.7),
the all-head-normal input and fair even-rank marginals must come
from the same measure. The exact rank identity then transfers the
output dimension and ordinary normality to one common tape.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead
open scoped ENNReal

/-- An all-head-normal flag-and-copy law whose even-rank letters are
fair has a witness for the frozen flagged selection statement. -/
theorem flaggedSelection_of_copyLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (flags E O filler : Ω → ℕ → Fin 2)
    (g : ℕ → ℕ) (hg : Monotone g)
    (hsparse : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, (g i : ℝ) ≤ ε*i)
    (hfair : ∀ n (v : Fin n → Fin 2), μ {ω | (fun i => E ω i.val) = v} = ((2 : ℝ≥0∞)⁻¹)^n)
    (hnormal : ∀ᵐ ω ∂μ, AllHeadNormal (flaggedCopyTape (flags ω) (rankCopyTape g (E ω) (O ω))
      (filler ω))) : FlaggedSelectionStatement := by
  have hlow := rankCopy_ae_adim_ge_half μ g E O hfair
  obtain ⟨ω,hω,hω'⟩ := (hnormal.and hlow).exists
  let y := rankCopyTape g (E ω) (O ω)
  let x := flaggedCopyTape (flags ω) y (filler ω)
  have hx : IsNormal x := selectorDimensionNormal_isNormal (by decide) (by decide : 0 < 1) x
    (hω 1 (by decide))
  have hout : output x (flaggedData x) = y := flaggedCopyTape_output _ _ _ hx
  have hup (h : ℕ) (hh : 2 ≤ h) : adim h {y} ≤ 1/2 := by
    apply rankCopy_adim_le_half y (rankCopyExceptions g) rfl (rankCopyExceptions_step g hg)
      (rankCopyTape_copied g (E ω) (O ω)) _ hh
    intro ε hε
    exact (hsparse ε hε).mono (fun i hi => (Nat.cast_le.mpr (rankCopyExceptions_le g hg i)).trans hi)
  have hd (h : ℕ) (hh : 2 ≤ h) : adim h {y} = 1/2 :=
    le_antisymm (hup h hh) (hω' h (by omega))
  have hnot : ¬ AdaptiveRandom 2 y := by
    intro hr
    have hdim := (adaptiveGambling (by decide) y).1.mpr hr
    change adim 2 {y} = 1 at hdim
    rw [hd 2 (by decide)] at hdim
    norm_num at hdim
  refine ⟨x,hω,flaggedData_density x hx,flaggedData_output_normal x hω,?_,?_⟩
  · simpa only [hout] using hd
  · simpa only [hout] using hnot

end Agafonov.Algthermo.Heads
