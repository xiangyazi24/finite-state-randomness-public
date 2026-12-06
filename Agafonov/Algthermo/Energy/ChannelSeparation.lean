module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# The active-channel simplex alternative

The proof of Theorem C uses this separation of active channels.

Separating the convex hull of possible return observables from the open
negative orthant produces one probability vector that is nonnegative on
every observable. If the two sets meet, a finite convex combination
gives a strictly negative mean in every active coordinate.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators Classical

private theorem finiteFunctional_coordinates {I : Type*} [Fintype I]
    (f : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    f x = ∑ i, f (Pi.single i (1 : ℝ)) * x i := by
  classical
  have hsingle (i : I) : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
    · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_zero]
  calc
    f x = f (∑ i, Pi.single i (x i)) := congrArg f (Finset.univ_sum_single x).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsingle, map_smul, smul_eq_mul, mul_comm (x i)]

private theorem nonneg_functional_coordinates_of_negative_bound {I : Type*}
    (f : StrongDual ℝ (I → ℝ)) (c : ℝ)
    (hneg : ∀ y : I → ℝ, (∀ i, y i < 0) → f y < c) :
    ∀ i, 0 ≤ f (Pi.single i (1 : ℝ)) := by
  classical
  intro i
  by_contra hn
  let e : I → ℝ := Pi.single i 1
  let z : I → ℝ := fun _ => -1
  have hfe : f e < 0 := lt_of_not_ge hn
  let A := max (c - f z) 0 + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  let t := A / (-f e)
  have ht : 0 < t := div_pos hA (neg_pos.mpr hfe)
  have htz : t * (-f e) = A := div_mul_cancel₀ A (ne_of_gt (neg_pos.mpr hfe))
  have hz : ∀ j, (z - t • e) j < 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      change (-1 : ℝ) - t * e i < 0
      rw [show e i = 1 from Pi.single_eq_same _ _]
      linarith
    · change (-1 : ℝ) - t * e j < 0
      rw [show e j = 0 from Pi.single_eq_of_ne hj _, mul_zero, sub_zero]
      exact neg_lt_zero.mpr zero_lt_one
  have h := hneg (z - t • e) hz
  rw [map_sub, map_smul, smul_eq_mul] at h
  rw [mul_neg] at htz
  have hmax : c - f z ≤ max (c - f z) 0 := le_max_left _ _
  dsimp only [A] at htz
  linarith

private theorem exists_channelSimplex_of_separation {I Ω : Type*} [Fintype I] [Nonempty Ω]
    (F : Ω → I → ℝ) (f : StrongDual ℝ (I → ℝ)) (c : ℝ)
    (hneg : ∀ y : I → ℝ, (∀ i, y i < 0) → f y < c)
    (hF : ∀ x : Ω, c ≤ f (F x)) :
    ∃ τ : I → ℝ, (∀ i, 0 ≤ τ i) ∧ (∑ i, τ i) = 1 ∧
      ∀ x, 0 ≤ ∑ i, τ i * F x i := by
  classical
  let a (i : I) := f (Pi.single i (1 : ℝ))
  let S := ∑ i, a i
  have ha (i : I) : 0 ≤ a i := nonneg_functional_coordinates_of_negative_bound f c hneg i
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => ha i)
  have hformula (y : I → ℝ) : f y = ∑ i, a i * y i := finiteFunctional_coordinates f y
  have hone : f (fun _ => (1 : ℝ)) = S := by
    rw [hformula]
    simp only [mul_one, S]
  have hc : 0 ≤ c := by
    by_contra hc
    have hc' : c < 0 := lt_of_not_ge hc
    have hS1 : 0 < S + 1 := add_pos_of_nonneg_of_pos hS0 zero_lt_one
    let t := c / (S + 1)
    have ht : t < 0 := div_neg_of_neg_of_pos hc' hS1
    have heq : t * (S + 1) = c := div_mul_cancel₀ c hS1.ne'
    have hlt := hneg (t • (fun _ => (1 : ℝ))) (fun i => by
      change t * 1 < 0
      rwa [mul_one])
    rw [map_smul, smul_eq_mul, hone] at hlt
    rw [mul_add, mul_one] at heq
    linarith
  have hS : 0 < S := by
    by_contra h
    have hz : S = 0 := le_antisymm (le_of_not_gt h) hS0
    have hza (i : I) : a i = 0 := by
      have hle : a i ≤ S :=
        Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
      exact le_antisymm (hz ▸ hle) (ha i)
    have hzero (z : I → ℝ) : f z = 0 := by
      simp only [hformula, hza, zero_mul, Finset.sum_const_zero]
    obtain ⟨x⟩ := ‹Nonempty Ω›
    have hc0 : c ≤ 0 := by simpa only [hzero] using hF x
    have hlt := hneg (fun _ => -1) (fun _ => neg_lt_zero.mpr zero_lt_one)
    rw [hzero] at hlt
    exact (not_lt_of_ge hc0) hlt
  let τ (i : I) := a i / S
  refine ⟨τ, fun i => div_nonneg (ha i) hS.le, ?_, ?_⟩
  · change (∑ i, a i / S) = 1
    rw [← Finset.sum_div, show (∑ i, a i) = S from rfl, div_self hS.ne']
  · intro x
    have hnum : 0 ≤ ∑ i, a i * F x i := by rw [← hformula]; exact hc.trans (hF x)
    calc
      0 ≤ (∑ i, a i * F x i) / S := div_nonneg hnum hS.le
      _ = ∑ i, τ i * F x i := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        exact (div_mul_eq_mul_div₀ (a i) (F x i) S).symm

/-- Either one simplex vector gives a nonnegative combination at every
input, or finitely many inputs have a convex combination strictly negative
in each coordinate. -/
theorem channelSimplex_alternative {I Ω : Type*} [Fintype I] [Nonempty I] [Nonempty Ω]
    (F : Ω → I → ℝ) :
    (∃ τ : I → ℝ, (∀ i, 0 ≤ τ i) ∧ (∑ i, τ i) = 1 ∧
      ∀ x, 0 ≤ ∑ i, τ i * F x i) ∨
    ∃ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → Ω),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ i, (∑ j, w j * F (x j) i) < 0 := by
  classical
  let N : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Iio (0 : ℝ))
  let H := convexHull ℝ (Set.range F)
  have hN (z : I → ℝ) : z ∈ N ↔ ∀ i, z i < 0 := by
    simp only [N, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iio]
  by_cases hinter : ∃ z ∈ H, z ∈ N
  · right
    obtain ⟨z, hzH, hzN⟩ := hinter
    obtain ⟨κ, hκ, w, g, hw, hsum, hrange, hz⟩ :=
      mem_convexHull_iff_exists_fintype.mp hzH
    let : Fintype κ := hκ
    have hex (j : κ) : ∃ x, F x = g j := hrange j
    choose x hx using hex
    have hcoord (i : I) : (∑ j, w j * F (x j) i) < 0 := by
      have hz' : (∑ j, w j * F (x j) i) = z i := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hx] using
          congrFun hz i
      exact hz'.trans_lt ((hN z).1 hzN i)
    let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    exact ⟨Fintype.card κ, fun j => w (e j), fun j => x (e j), fun j => hw (e j),
      (e.sum_comp w).trans hsum, fun i =>
        (e.sum_comp (fun j => w j * F (x j) i)).trans_lt (hcoord i)⟩
  · left
    have hconv : Convex ℝ N := convex_pi (fun _ _ => convex_Iio (0 : ℝ))
    have hopen : IsOpen N := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
    have hd : Disjoint N H :=
      Set.disjoint_left.mpr (fun {z} hzN hzH => hinter ⟨z, hzH, hzN⟩)
    obtain ⟨f, c, hleft, hright⟩ :=
      geometric_hahn_banach_open hconv hopen (convex_convexHull ℝ (Set.range F)) hd
    refine exists_channelSimplex_of_separation F f c (fun y hy => hleft y ((hN y).2 hy)) ?_
    intro x
    exact hright (F x) (subset_convexHull ℝ (Set.range F) (Set.mem_range_self x))

end Agafonov.Algthermo.Energy
