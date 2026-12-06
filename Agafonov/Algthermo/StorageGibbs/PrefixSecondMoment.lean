module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Finite prefix martingale second moments

The quotient stability argument in *Gibbs-generic likelihood ratios*,
§3, uses only the squared-increment identity for bounded prefix
likelihood ratios. The identities here use finite sums over a prefix
and a suffix.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Filter Topology
open scoped BigOperators

/-- The conditional-mean identity implies the finite squared-increment formula. -/
theorem prefixSecondMoment_sub {U V : Type*} [Fintype U] [Fintype V]
    (p : U → V → ℝ) (mass : U → ℝ) (A : U → ℝ) (B : U → V → ℝ)
    (hp : ∀ u, ∑ v, p u v = mass u)
    (hmean : ∀ u, ∑ v, p u v * B u v = mass u * A u) :
    (∑ u, ∑ v, p u v * (B u v-A u)^2) =
      (∑ u, ∑ v, p u v * (B u v)^2) - (∑ u, mass u * (A u)^2) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hpoint (v : V) :
      p u v * (B u v-A u)^2 =
        p u v * (B u v)^2 - (p u v * B u v) * (2*A u) + p u v * (A u)^2 := by
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hmean, hp]
  ring

/-- A finite weighted absolute moment is bounded by the square root
of the total weight times the square root of its second moment. -/
theorem prefixAbsoluteMoment_le {U V : Type*} [Fintype U] [Fintype V]
    (p B : U → V → ℝ) (hp : ∀ u v, 0 ≤ p u v) (hp₁ : ∑ u, ∑ v, p u v = 1) :
    (∑ u, ∑ v, p u v * |B u v|) ≤ Real.sqrt (∑ u, ∑ v, p u v * (B u v)^2) := by
  let a (z : U × V) := Real.sqrt (p z.1 z.2)
  let b (z : U × V) := a z * |B z.1 z.2|
  have ha (z : U × V) : a z ^ 2 = p z.1 z.2 := Real.sq_sqrt (hp _ _)
  have hb (z : U × V) : b z ^ 2 = p z.1 z.2 * (B z.1 z.2)^2 := by
    rw [show b z = a z * |B z.1 z.2| from rfl, mul_pow, ha, sq_abs]
  have hab (z : U × V) : a z * b z = p z.1 z.2 * |B z.1 z.2| := by
    rw [show b z = a z * |B z.1 z.2| from rfl, ← mul_assoc, ← pow_two, ha]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (U × V)) a b
  simp only [hab, ha, hb, Fintype.sum_prod_type, hp₁, Real.sqrt_one, one_mul] at h
  exact h

/-- Bounded increasing second moments have vanishing differences at
each fixed lag. -/
theorem prefixSecondMoment_increment_tendsto_zero (S : ℕ → ℝ) (hS : Monotone S)
    (hb : BddAbove (Set.range S)) (k : ℕ) :
    Tendsto (fun n => S (n+k)-S n) atTop (𝓝 0) := by
  have ht := tendsto_atTop_ciSup hS hb
  simpa only [Function.comp_apply, sub_self] using (ht.comp (tendsto_add_atTop_nat k)).sub ht

end Agafonov.Algthermo.StorageGibbs
