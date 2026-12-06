module
public import Agafonov.Algthermo.StorageGibbs.GibbsPrepend
public import Agafonov.Algthermo.StorageGibbs.TransferEigenfunction
@[expose] public section

/-!
# The Gibbs transfer operator and its normalized weights

The reverse conditional construction in *Gibbs-generic likelihood
ratios*, §2, uses the positive fixed function of the normalized
prepend operator.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators

noncomputable section

private theorem prependTape_cons {b : ℕ} (a : Fin b) (u : List (Fin b)) (x : ℕ → Fin b) :
    prependTape (a::u) x = prependTape [a] (prependTape u x) := by
  funext i
  cases i with
  | zero => simp [prependTape]
  | succ i => simp [prependTape]

private theorem prependWeight_cons {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p : ℝ)
    (a : Fin b) (u : List (Fin b)) (x : ℕ → Fin b) :
    prependWeight φ p (a::u) x =
      prependWeight φ p [a] (prependTape u x) * prependWeight φ p u x := by
  have hr : tapeShift 1 (prependTape (a::u) x) = prependTape u x := by
    rw [prependTape_cons]
    exact tapeShift_prependTape [a] _
  have hshift (i : ℕ) :
      tapeShift (i+1) (prependTape (a::u) x) = tapeShift i (prependTape u x) := by
    rw [← hr]
    funext j
    simp [tapeShift, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  unfold prependWeight
  rw [← Real.exp_add]
  congr 1
  simp only [List.length_cons, Finset.sum_range_succ', List.length_nil, Nat.cast_add,
    Nat.cast_one, hshift, Finset.range_zero, Finset.sum_empty]
  rw [prependTape_cons a u x]
  ring

/-- Sum over a single prepended letter, with natural exponential units. -/
def gibbsTransfer {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p : ℝ) :
    ((ℕ → Fin b) → ℝ) →ₗ[ℝ] ((ℕ → Fin b) → ℝ) where
  toFun f := fun x => ∑ a, prependWeight φ p [a] x * f (prependTape [a] x)
  map_add' f g := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- Each output coordinate depends continuously on finitely many input coordinates. -/
theorem gibbsTransfer_continuous {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p : ℝ) :
    Continuous (gibbsTransfer φ p) := by
  apply continuous_pi
  intro x
  change Continuous (fun f : (ℕ → Fin b) → ℝ =>
    ∑ a, prependWeight φ p [a] x * f (prependTape [a] x))
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_apply (prependTape [a] x)))

/-- Iterating the transfer operator sums normalized weights over all prepended words. -/
theorem gibbsTransfer_iterate {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p : ℝ)
    (f : (ℕ → Fin b) → ℝ) (n : ℕ) (x : ℕ → Fin b) :
    ((gibbsTransfer φ p)^[n] f) x =
      ∑ w : Fin n → Fin b, prependWeight φ p (List.ofFn w) x * f (prependTape (List.ofFn w) x) := by
  induction n generalizing f with
  | zero =>
      have hnil : prependTape ([] : List (Fin b)) x = x := by funext i; simp [prependTape]
      simp [prependWeight, List.ofFn_zero, hnil]
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin b)
      rw [← Fintype.sum_equiv e
        (fun z => prependWeight φ p (List.ofFn (e z)) x * f (prependTape (List.ofFn (e z)) x))
        (fun z => prependWeight φ p (List.ofFn z) x * f (prependTape (List.ofFn z) x))
        (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      change prependWeight φ p (List.ofFn w) x *
        (∑ a, prependWeight φ p [a] (prependTape (List.ofFn w) x) *
          f (prependTape [a] (prependTape (List.ofFn w) x))) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _ =
        prependWeight φ p (List.ofFn (Fin.cons a w)) x *
          f (prependTape (List.ofFn (Fin.cons a w)) x)
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [prependWeight_cons φ p a (List.ofFn w) x, prependTape_cons a (List.ofFn w) x]
      ring

/-- The pressure-normalized operator has a positive fixed function with
geometric prefix distortion. -/
theorem gibbsTransfer_exists_eigenfunction {b : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hx : CylinderGeneric μ x) (φ : (ℕ → Fin b) → ℝ) (p C θ K : ℝ)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hθ₁ : θ < 1) (hK : 1 ≤ K)
    (hvar : ∀ n : ℕ, 0 < n → ∀ x y : ℕ → Fin b, prefixList x n = prefixList y n →
      |φ x - φ y| ≤ C * θ^n)
    (hG : GibbsCylinderBound μ φ p K) :
    ∃ h : (ℕ → Fin b) → ℝ, gibbsTransfer φ p h = h ∧ (∀ y, 1/K ≤ h y ∧ h y ≤ K) ∧
      ∀ m y z, prefixList y m = prefixList z m →
        h y ≤ Real.exp (C * (θ^m / (1-θ))) * h z := by
  obtain ⟨h, hh, hbound, hcomp⟩ := transfer_eigenfunction_of_bounded_iterates
    (gibbsTransfer φ p) (gibbsTransfer_continuous φ p) (1/K) K
    (fun n y => by simpa only [gibbsTransfer_iterate, Pi.one_apply, mul_one] using
      prependWeight_sum_bounds hx φ p K hK hG n y)
  refine ⟨h, hh, hbound, fun m y z hyz => hcomp y z _ (fun n => ?_)⟩
  simp only [gibbsTransfer_iterate, Pi.one_apply, mul_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  let u := List.ofFn w
  have hlog := (abs_le.mp (prependWeight_log_variation φ p C θ hC hθ hθ₁ hvar u m hyz)).2
  have hExp := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hlog)
  rw [Real.exp_add, Real.exp_log (show 0 < prependWeight φ p u y from Real.exp_pos _),
    Real.exp_log (show 0 < prependWeight φ p u z from Real.exp_pos _)] at hExp
  exact hExp

end

end Agafonov.Algthermo.StorageGibbs
