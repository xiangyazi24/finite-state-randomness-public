module
public import Agafonov.FSD.RegularEntropy.FactorDimension
public import Agafonov.FSD.RegularEntropy.MorphicFactors
@[expose] public section

/-!
# Dimension of morphic sequences

Bourke, Hitchcock and Vinodchandran (2005), Corollary 6.9. A coding
acts letterwise and cannot increase the number of factors of any
specified length.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV

/-- Letterwise coding cannot increase factor complexity (BHV Corollary 6.9). -/
theorem factorCount_le_of_coding {S T : Sequence} (code : Bool → Bool)
    (h : ∀ i, S i = code (T i)) (l : ℕ) :
    factorCount S l ≤ factorCount T l := by
  classical
  have lift (w : WordLayer (factorLanguage S) l) :
      ∃ v : WordLayer (factorLanguage T) l, v.val.val.map code = w.val.val := by
    obtain ⟨i, hi⟩ := w.val.property
    rw [w.property] at hi
    let x := window T i l
    have hx : x.length = l := by simp [x, window]
    refine ⟨⟨⟨x, ⟨i, ?_⟩⟩, hx⟩, ?_⟩
    · rw [hx]
    · rw [← hi]
      simp only [x, window, List.map_ofFn, Function.comp_def, h]
  let f (w : WordLayer (factorLanguage S) l) := (lift w).choose
  have hf : Function.Injective f := by
    intro u v he
    exact Subtype.ext (Subtype.ext ((lift u).choose_spec.symm.trans
      ((congrArg (fun w : WordLayer (factorLanguage T) l => w.val.val.map code) he).trans
        (lift v).choose_spec)))
  simpa only [card_wordLayer, count_factorLanguage] using Fintype.card_le_of_injective f hf


end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Morphic sequences have dimension and regular entropy zero (BHV Corollary 6.9). -/
theorem morphicDimension_holds : morphicDimensionStatement := by
  rintro S ⟨T, code, hT, hcode⟩
  obtain ⟨c, hc⟩ := pureMorphicFactorBound_holds T hT
  have hp : FactorPolynomialBound S 2 :=
    ⟨c, fun l hl => (factorCount_le_of_coding code hcode l).trans (hc l hl)⟩
  exact subexponentialFactorsDimension_holds S (factorExponent_tendsto_zero_of_polynomial hp)


end Agafonov.FSD.BHV
