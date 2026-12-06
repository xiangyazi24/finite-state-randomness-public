module
public import Agafonov.Algthermo.Heads.CopyOutputLower
public import Agafonov.Algthermo.SelectorRankCopies
@[expose] public section

/-!
# Cylinder bounds for ordered copy outputs

In the flag-and-copy construction of *Selection-based multi-head
Kamae–Weiss* (§3.7), a prescribed output word fixes its even-rank
letters. The values chosen at exceptional odd ranks do not enter the
cylinder bound.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal

/-- The fair finite-dimensional law of the even ranks gives the half
dimension lower bound for the ordered rank-copy tape. -/
theorem rankCopy_ae_adim_ge_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : ℕ → ℕ) (E O : Ω → ℕ → Fin 2)
    (hE : ∀ n (v : Fin n → Fin 2),
      μ {ω | (fun i => E ω i.val) = v} = ((2 : ℝ≥0∞)⁻¹)^n) :
    ∀ᵐ ω ∂μ, ∀ h : ℕ, 0 < h → (1/2 : ℝ) ≤ adim h {rankCopyTape g (E ω) (O ω)} := by
  apply ae_adim_ge_half_of_evenPrefix_mass μ (fun ω => rankCopyTape g (E ω) (O ω))
  intro n w
  let v (i : Fin n) := w ⟨2*i.val, by omega⟩
  rw [← hE n v]
  apply measure_mono
  intro ω hw
  funext i
  have hi := congrFun hw ⟨2*i.val, by omega⟩
  exact (rankCopyTape_even g (E ω) (O ω) i.val).symm.trans hi

end Agafonov.Algthermo.Heads
