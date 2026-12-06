module
public import Agafonov.Algthermo.PushdownHalfBarrier
public import Agafonov.Algthermo.PushdownDimension
public import Agafonov.Algthermo.MirrorStageGeometry
public import Agafonov.Algthermo.CutMirrorNormality
@[expose] public section

/-! The normal-input half barrier reduces the mirror dimension
identities to normality and explicit upper success witnesses. -/

namespace Agafonov.Algthermo.Storage
open scoped ENNReal

/-- Every normal binary tape has ordinary pushdown dimension at least one half. -/
theorem normal_mirror_lower (x : Tape) (hx : IsNormal x) (τ : Timing) (bounded : Bool) :
    1/2 ≤ pdDim τ bounded false x := by
  have H := halfBarrier_holds.2 x τ bounded false
  rw [normal_fsDim_one x hx] at H
  linarith

/-- A successful admitted mass witnesses an upper bound on pushdown dimension. -/
theorem pdDim_le_of_pdMass_success (x : Tape) (τ : Timing) (bounded strong : Bool)
    (μ : Mass) (s : ℝ) (hm : μ ∈ pdMasses τ bounded) (hs : 0 ≤ s)
    (hw : succeeds strong μ s x) : pdDim τ bounded strong x ≤ s := by
  have h : extendedDim strong (pdMasses τ bounded) x ≤ ENNReal.ofReal s := by
    unfold extendedDim
    exact sInf_le ⟨s, μ, hm, hs, hw, rfl⟩
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [pdDim, dimension, ENNReal.toReal_ofReal hs] using H

/-- Ordinary mirror assembly with the explicit normality and success inputs. -/
theorem normalMirror_of_normal_and_upper (hN : IsNormal mirrorTape)
    (hU : ∀ (τ : Timing) (bounded : Bool), pdDim τ bounded false mirrorTape ≤ 1/2) :
    normalMirrorStatement := by
  exact ⟨normal_mirror_lower, hN, fun τ bounded =>
    le_antisymm (hU τ bounded) (normal_mirror_lower _ hN τ bounded)⟩

/-- For the cut mirror, normality of the source suffices for both lower bounds. -/
theorem strongNormalMirror_of_lex_and_upper (hN : IsNormal lexTape)
    (hU : ∀ (τ : Timing) (bounded strong : Bool), pdDim τ bounded strong cutMirrorTape ≤ 1/2) :
    strongNormalMirrorStatement := by
  refine ⟨cutMirrorTape_normal_of_lex hN, fun τ bounded strong => le_antisymm (hU τ bounded strong) ?_⟩
  have H := halfBarrier_holds.2 cutMirrorTape τ bounded strong
  rw [show fsDim strong cutMirrorTape = 1 from cutSourceTape_fsDim_one lexTape hN strong] at H
  linarith

end Agafonov.Algthermo.Storage

