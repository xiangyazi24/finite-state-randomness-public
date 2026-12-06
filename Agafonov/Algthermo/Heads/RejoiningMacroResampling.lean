module
public import Agafonov.Algthermo.Heads.RejoiningWordMix
public import Mathlib.Basic.ENNReal.Operations
@[expose] public section

/-!
# Resampling rejoining branches along a free macro walk

The paired clock in *Selection-based multi-head Kamae–Weiss*
(§3.14) can choose its two equal-mass duration alternatives
from the entering state of each macro block. Their common
endpoint makes all later states independent of the branch coin.
-/

namespace Agafonov.Algthermo.Heads

open scoped ENNReal

section

/-- Along a prescribed macro history the weight of a block
may depend on the state reached by earlier blocks. -/
noncomputable def rejoiningMacroWeight {Q W : Type*} (step : Q → W → Q) (mass : Q → W → ℝ≥0∞) :
    Q → List (W × Fin 2) → ℝ≥0∞
  | _, [] => 1
  | s, p::w => mass s p.1*rejoiningMacroWeight step mass (step s p.1) w

/-- Exchange the duration branch and the independent bit in
each block, using the pair selected at its entering state. -/
def rejoiningMacroResample {Q W : Type*} [DecidableEq W] (step : Q → W → Q) (lo hi : Q → W) :
    Q → List (W × Fin 2) → List (W × Fin 2)
  | _, [] => []
  | s, p::w => rejoiningWordSwitch (lo s) (hi s) p :: rejoiningMacroResample step lo hi (step s p.1) w

theorem rejoiningMacroResample_involutive {Q W : Type*} [DecidableEq W]
    (step : Q → W → Q) (lo hi : Q → W) (hne : ∀ s, lo s ≠ hi s)
    (hstate : ∀ s, step s (lo s) = step s (hi s)) (s : Q) :
    Function.Involutive (rejoiningMacroResample step lo hi s) := by
  intro w
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    have he := rejoiningWord_exit step s (hstate s) p.1 p.2
    change step s (rejoiningWordSwitch (lo s) (hi s) p).1 = step s p.1 at he
    simp only [rejoiningMacroResample,he,ih,List.cons.injEq,and_true]
    exact (rejoiningWordPermutation (hne s)).symm_apply_apply p

/-- Branch resampling is a permutation of complete histories,
even when each tag pair is chosen from the current state. -/
def rejoiningMacroPermutation {Q W : Type*} [DecidableEq W] (step : Q → W → Q) (lo hi : Q → W)
    (hne : ∀ s, lo s ≠ hi s) (hstate : ∀ s, step s (lo s) = step s (hi s)) (s : Q) :
    List (W × Fin 2) ≃ List (W × Fin 2) := (rejoiningMacroResample_involutive step lo hi hne hstate s).toPerm _

/-- Replacing a tagged branch by the auxiliary fair bit
preserves the entire state-dependent history weight. -/
theorem rejoiningMacroResample_weight {Q W : Type*} [DecidableEq W] (step : Q → W → Q)
    (mass : Q → W → ℝ≥0∞) (lo hi : Q → W) (hstate : ∀ s, step s (lo s) = step s (hi s))
    (hmass : ∀ s, mass s (lo s) = mass s (hi s)) (s : Q) (w : List (W × Fin 2)) :
    rejoiningMacroWeight step mass s (rejoiningMacroResample step lo hi s w) =
      rejoiningMacroWeight step mass s w := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    have h₀ := rejoiningWord_exit step s (hstate s) p.1 p.2
    have h₁ : mass s (rejoiningWordSwitch (lo s) (hi s) p).1 = mass s p.1 := by
      rcases p with ⟨a,b⟩
      fin_cases b <;> by_cases hl : a = lo s <;> by_cases hh : a = hi s <;>
        simp_all [rejoiningWordSwitch]
    change step s (rejoiningWordSwitch (lo s) (hi s) p).1 = step s p.1 at h₀
    change mass s (rejoiningWordSwitch (lo s) (hi s) p).1 = mass s p.1 at h₁
    simp only [rejoiningMacroResample,rejoiningMacroWeight,h₀,h₁,ih]

/-- The endpoint walk and weight before revealing branch coins
have the same form on the resampled history. -/
theorem rejoiningMacroResample_endpoint {Q W : Type*} [DecidableEq W] (step : Q → W → Q)
    (lo hi : Q → W) (hstate : ∀ s, step s (lo s) = step s (hi s)) (s : Q) (w : List (W × Fin 2)) :
    (rejoiningMacroResample step lo hi s w).foldl (fun q p => step q p.1) s =
      w.foldl (fun q p => step q p.1) s := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    have he := rejoiningWord_exit step s (hstate s) p.1 p.2
    change step s (rejoiningWordSwitch (lo s) (hi s) p).1 = step s p.1 at he
    simp only [rejoiningMacroResample,List.foldl_cons,he,ih]

end
end Agafonov.Algthermo.Heads
