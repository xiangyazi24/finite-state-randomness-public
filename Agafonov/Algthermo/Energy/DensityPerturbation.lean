module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Density cost of a discrete perturbation

For the negative-temperature deficit count in §4 of *Partition functions
of finite-state energies and loss of normality*, planting a block yields
a linear energy gain. The squared density pays a quadratic cost in
the planting probability.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- A linear perturbation of a probability density has an exact quadratic
second moment, provided the perturbation is centered. -/
theorem perturbDensity_hasSum_sq {Ω : Type*} {D : ℝ}
    (q g : Ω → ℝ) (hQ : HasSum q 1)
    (hcenter : HasSum (fun x => q x * g x) 0)
    (hsecond : HasSum (fun x => q x * (g x)^2) D)
    (η : ℝ) :
    HasSum (fun x => q x * (1 + η * g x)^2) (1 + η^2 * D) := by
  have h := (hQ.add (hcenter.mul_left (2 * η))).add (hsecond.mul_left (η^2))
  have he : (fun x => q x * (1 + η * g x)^2) =
      (fun x => (q x + (2 * η) * (q x * g x)) + η^2 * (q x * (g x)^2)) := by
    funext x
    ring
  rw [he]
  simpa only [mul_zero, add_zero] using h

/-- The squared tilted mass of a finite event is bounded by its original
mass times the total squared density moment. -/
theorem eventSq_le_mass_mul_tsumDensitySq {Ω : Type*}
    (q ρ : Ω → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hs : Summable (fun x => q x * (ρ x)^2))
    (E : Finset Ω) :
    (∑ x ∈ E, q x * ρ x)^2 ≤
      (∑ x ∈ E, q x) * (∑' x, q x * (ρ x)^2) := by
  let a (x : Ω) := Real.sqrt (q x)
  let b (x : Ω) := Real.sqrt (q x) * ρ x
  have hab : (∑ x ∈ E, a x * b x) = ∑ x ∈ E, q x * ρ x := by
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [a, b]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hq x)]
  have ha : (∑ x ∈ E, (a x)^2) = ∑ x ∈ E, q x :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hq x)
  have hb : (∑ x ∈ E, (b x)^2) = ∑ x ∈ E, q x * (ρ x)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hq x)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E a b
  rw [hab, ha, hb] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum E (fun x _ => mul_nonneg (hq x) (sq_nonneg _)))
    (Finset.sum_nonneg fun x _ => hq x))

/-- A small positive planting probability yields a quadratic cost
below any prescribed linear exponential gain. -/
theorem exists_densityCost_lt_energyGain (D c : ℝ) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 1 + D * η^2 < (2 : ℝ)^(c * η) := by
  let L := Real.log 2 * c
  have hL : 0 < L := mul_pos (Real.log_pos (by norm_num)) hc
  let η : ℝ := min (1/2) (L / (2 * (D + 1)))
  have hden : 0 < 2 * (D + 1) := mul_pos (by norm_num) (by positivity)
  have hη : 0 < η := lt_min (by norm_num) (div_pos hL hden)
  have ht : η * (2 * (D + 1)) ≤ L :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hgap : D * η < L := by
    have hstrict : D * η < η * (2 * (D + 1)) := by
      calc
        D * η = η * D := mul_comm _ _
        _ < η * (2 * (D + 1)) := mul_lt_mul_of_pos_left (by linarith) hη
    exact hstrict.trans_le ht
  refine ⟨η, hη, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have hlin := mul_lt_mul_of_pos_right hgap hη
  calc
    _ = 1 + (D * η) * η := by ring
    _ < 1 + L * η := add_lt_add_right hlin _
    _ ≤ Real.exp (L * η) := by simpa [add_comm] using Real.add_one_le_exp (L * η)
    _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp [L]; ring

end Agafonov.Algthermo.Energy
