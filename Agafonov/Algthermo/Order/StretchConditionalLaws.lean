module
public import Agafonov.Algthermo.VectorInformation
public import Agafonov.Algthermo.Order.SampleEntropy
@[expose] public section

/-!
# Conditional laws of stretched phases

In item 7, Theorem 4 the finite information bound is applied to each
positive-mass phase. Inactive root coordinates are fixed and carry
no entropy.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973
open scoped BigOperators Classical

noncomputable section

/-- The marginal probability of a phase. -/
def stretchPhaseMass {P U : Type*} [Fintype U] (p : P × U → ℝ) (j : P) : ℝ := ∑ a, p (j,a)

/-- The conditional joint law within a phase. -/
def stretchPhaseLaw {P U : Type*} [Fintype U] (p : P × U → ℝ) (j : P) (u : U) : ℝ :=
  p (j,u) / stretchPhaseMass p j

/-- Conditioning a nonnegative law leaves a nonnegative law. -/
theorem stretchPhaseLaw_nonneg {P U : Type*} [Fintype U] (p : P × U → ℝ)
    (hp : ∀ a, 0 ≤ p a) (j : P) (u : U) : 0 ≤ stretchPhaseLaw p j u :=
  div_nonneg (hp _) (Finset.sum_nonneg (fun w _ => hp (j,w)))

/-- Conditioning at a positive-mass phase normalizes the law. -/
theorem stretchPhaseLaw_sum {P U : Type*} [Fintype U] {p : P × U → ℝ} {j : P}
    (hj : 0 < stretchPhaseMass p j) : ∑ u, stretchPhaseLaw p j u = 1 := by
  simp only [stretchPhaseLaw, ← Finset.sum_div]
  exact div_self hj.ne'

/-- The joint mass is the conditional mass times its phase probability. -/
theorem stretchPhaseLaw_mul_mass {P U : Type*} [Fintype U] (p : P × U → ℝ)
    (hp : ∀ a, 0 ≤ p a) (j : P) (u : U) :
    stretchPhaseMass p j * stretchPhaseLaw p j u = p (j,u) := by
  rcases eq_or_ne (stretchPhaseMass p j) 0 with h | h
  · rw [h, zero_mul]
    have H : p (j,u) ≤ stretchPhaseMass p j :=
      Finset.single_le_sum (fun w _ => hp (j,w)) (Finset.mem_univ u)
    rw [h] at H
    exact (le_antisymm H (hp _)).symm
  · rw [stretchPhaseLaw, ← mul_div_assoc, mul_div_cancel_left₀ _ h]

/-- A source marginal proportional to the uniform probability inside a
phase becomes uniform under conditioning. -/
theorem stretchPhaseLaw_first_uniform {P X Y : Type*} [Fintype X] [Fintype Y]
    (p : P × (X × Y) → ℝ) (j : P) {q : ℝ} (hj : 0 < stretchPhaseMass p j)
    (hsource : ∀ a, (∑ y, p (j,(a,y))) = stretchPhaseMass p j * q) :
    ∀ a, projected_law (stretchPhaseLaw p j) Prod.fst a = q := by
  classical
  intro a
  rw [projected_law_fst]
  simp only [stretchPhaseLaw, ← Finset.sum_div]
  rw [hsource, mul_div_cancel_left₀ _ hj.ne']

/-- If all coordinates outside a finite set are fixed to zero, binary
entropy is at most the number of free coordinates times log 2. -/
theorem stretch_root_entropy_le {Z : Type*} [Fintype Z] (p : (Z → Fin 2) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hP : ∑ w, p w = 1) (S : Finset (Z))
    (hs : ∀ w, p w ≠ 0 → ∀ i ∉ S, w i = 0) :
    logarithmic_entropy p ≤ (S.card : ℝ)*Real.log 2 := by
  let fill (w : S → Fin 2) (i : Z) : Fin 2 := if hi : i ∈ S then w ⟨i,hi⟩ else 0
  have hinj : Function.Injective fill := by
    intro w v h
    funext i
    have H := congrFun h i.val
    simpa only [fill, dite_eq_left i.property] using H
  have H (w : Z → Fin 2) (hw : p w ≠ 0) : w ∈ Set.range fill := by
    refine ⟨fun i => w i.val, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [fill, hi]
    · simp [fill, hi, hs w hw i hi]
  have hc : (Set.range fill).ncard = 2^S.card := by
    rw [Set.ncard_range_of_injective hinj]
    simp [Nat.card_eq_fintype_card]
  have h := finiteLawEntropy_le_log_ncard_of_support p (Set.range fill) (Set.toFinite _) hp hP H
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  simpa only [logarithmic_entropy_eq_sum, finiteLawEntropy, Real.negMulLog, mul_comm] using h

end

end Agafonov.Algthermo.Order
