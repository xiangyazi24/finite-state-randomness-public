import Agafonov.MultiheadHierarchyBlockBets
import Agafonov.MultiheadHierarchyExpansion
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The block factor of a hierarchy block

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, proof of Theorem 5.1.
For a block `[b, n+1)` of a `BlockData`, the finite-word capital of a gambler at time `n+1`
is its capital at time `b` times the block factor, for every initial capital. This is a
product identity, so no division by a possibly zero capital occurs. When the block factor is
at most `2 ^ (η L)`, the capital at `n+1` is at most the capital at `b` times that bound.
-/

namespace Agafonov

open MultiheadHierarchyExpansion MultiheadHierarchyBlockBets

variable {h : ℕ} {T Q : Type*} [Fintype T] [Fintype Q]

/-- The block `[b, n+1)` has length `n + 1 - b`, so `b + length = n + 1`. -/
theorem MultiheadHierarchyExpansion.BlockData.b_add_length (C : BlockData h) : C.b + C.length = C.n + 1 := by
  have := C.b_le_n
  simp only [length]
  omega

/-- The capital of a gambler at time `n+1` is its capital at time `b` times the block factor,
for an arbitrary explicit initial capital `c₀`. -/
theorem finiteCapital_block_of_capital (C : BlockData h)
    (G : MultiheadGambler Bool T Q (h - 1)) (x : ℕ → Bool) (c₀ : ℝ) :
    G.finiteCapital c₀ (prefixList x (C.n + 1)) =
      G.finiteCapital c₀ (prefixList x C.b) * streamFactor G x C.b C.length := by
  rw [← C.b_add_length]
  change c₀ * G.finiteNormalizedCapital (prefixList x (C.b + C.length)) =
    (c₀ * G.finiteNormalizedCapital (prefixList x C.b)) * streamFactor G x C.b C.length
  rw [G.finiteNormalizedCapital_prefix, G.finiteNormalizedCapital_prefix,
    normalizedCapital_block, mul_assoc]

/-- If the block factor is at most `2 ^ (η L)` and the initial capital is nonnegative, the
capital at time `n+1` is at most the capital at time `b` times `2 ^ (η L)`. -/
theorem finiteCapital_block_le (C : BlockData h)
    (G : MultiheadGambler Bool T Q (h - 1)) (x : ℕ → Bool) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (η : ℝ) (hfac : streamFactor G x C.b C.length ≤ (2 : ℝ) ^ (η * (C.length : ℝ))) :
    G.finiteCapital c₀ (prefixList x (C.n + 1)) ≤
      G.finiteCapital c₀ (prefixList x C.b) * (2 : ℝ) ^ (η * (C.length : ℝ)) := by
  rw [finiteCapital_block_of_capital C G x c₀]
  have hnn : 0 ≤ G.finiteCapital c₀ (prefixList x C.b) :=
    G.finiteCapital_nonneg c₀ hc₀ _
  exact mul_le_mul_of_nonneg_left hfac hnn

end Agafonov

#print axioms Agafonov.finiteCapital_block_of_capital
#print axioms Agafonov.finiteCapital_block_le
