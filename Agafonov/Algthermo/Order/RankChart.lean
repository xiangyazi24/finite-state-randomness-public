module
public import Agafonov.Algthermo.Order.RankSpans
public import Agafonov.Algthermo.Order.AffineQueries
@[expose] public section

/-!
# Clearing denominators in affine rank patches

In the patch cover for item 7, Theorem S, finitely many rank equations
turn into integer-affine source queries on each residue of a common modulus.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The integer equation used on one rank scale, with positive coefficients. -/
structure RankEquation where
  denominator : ℕ
  numerator : ℕ
  intercept : ℤ
  denominator_pos : 0 < denominator
  numerator_pos : 0 < numerator
  deriving DecidableEq

/-- On one residue of a multiple of the denominator, the equation
describes a genuine affine source address. -/
def RankEquation.onResidue (E : RankEquation) (D s : ℕ) (hD : 0 < D)
    (hdiv : E.denominator ∣ D) (c : ℤ) : AffineForm :=
  ⟨D / E.denominator * E.numerator,
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hD hdiv) E.denominator_pos) E.numerator_pos,
    ((E.numerator : ℤ) * s + E.intercept) / (E.denominator : ℤ) + c⟩

/-- The cleared chart formula gives the shifted physical coordinate. -/
theorem rankEquation_onResidue_value (E : RankEquation) {D s n x y : ℕ}
    (hD : 0 < D) (hdiv : E.denominator ∣ D) {c : ℤ}
    (hx : x = D * n + s)
    (hy : (E.denominator : ℤ) * (y : ℤ) =
      (E.numerator : ℤ) * (x : ℤ) + E.intercept + E.denominator * c) :
    (E.onResidue D s hD hdiv c).cell n = y := by
  have H : (D / E.denominator : ℕ) * E.denominator = D := Nat.div_mul_cancel hdiv
  have H' : ((D / E.denominator : ℕ) : ℤ) * E.denominator = D := by exact_mod_cast H
  have hmul : (E.denominator : ℤ) *
      ((y : ℤ) - ((D / E.denominator * E.numerator : ℕ) : ℤ) * n - c) =
      (E.numerator : ℤ) * s + E.intercept := by
    rw [hx] at hy
    simp only [Nat.cast_add, Nat.cast_mul] at hy ⊢
    rw [← H'] at hy
    linear_combination hy
  have hd : (E.denominator : ℤ) ≠ 0 := by exact_mod_cast E.denominator_pos.ne'
  have hdivide := congrArg (fun t : ℤ => t / (E.denominator : ℤ)) hmul
  rw [Int.mul_ediv_cancel_left _ hd] at hdivide
  unfold RankEquation.onResidue AffineForm.cell
  have heq : ((D / E.denominator * E.numerator : ℕ) : ℤ) * (n : ℤ) +
      (((E.numerator : ℤ) * s + E.intercept) / (E.denominator : ℤ) + c) = y := by
    omega
  rw [heq, Int.toNat_natCast]

/-- A positive common modulus for a finite family of rank equations. -/
theorem rankEquation_common_denominator (E : Finset RankEquation) :
    ∃ D : ℕ, 0 < D ∧ ∀ v ∈ E, v.denominator ∣ D := by
  classical
  exact ⟨∏ v ∈ E, v.denominator, Finset.prod_pos (fun v _ => v.denominator_pos),
    fun v hv => Finset.dvd_prod_of_mem _ hv⟩

end Agafonov.Algthermo.Order
