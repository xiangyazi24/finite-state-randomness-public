import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Mul

/-!
# Linear consistency and field extensions for Theorem 36

The stationary-row alternative in Theorem 36 of Bienvenu, Cifuentes,
and Gimbert leads to a finite linear system. Its consistency is unchanged
by embedding its coefficient field in a larger field.

The descent uses a linear retraction of the field embedding. It avoids
rank calculations and also preserves homogeneous equations together
with a unit-mass normalization.
-/

open scoped BigOperators

namespace Agafonov

/-- An injective algebra map between fields has a linear left inverse.
This is the linear-retraction fact used for Theorem 36. -/
private theorem linearBaseChange_leftInverse
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : Function.Injective (algebraMap K L)) :
    ∃ g : L →ₗ[K] K, ∀ a : K, g (algebraMap K L a) = a := by
  have hlin : Function.Injective (Algebra.linearMap K L) := by
    intro a b hab
    apply h
    simpa only [Algebra.linearMap_apply] using hab
  obtain ⟨g, hg⟩ :=
    (Algebra.linearMap K L).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hlin)
  refine ⟨g, ?_⟩
  intro a
  simpa only [LinearMap.comp_apply, LinearMap.id_apply,
    Algebra.linearMap_apply] using LinearMap.congr_fun hg a

/-- Applying a linear retraction coordinatewise commutes with a matrix
whose coefficients lie in the base field. -/
private theorem linearBaseChange_mulVec
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r c : ℕ} (A : Matrix (Fin r) (Fin c) K)
    (g : L →ₗ[K] K) (y : Fin c → L) :
    A.mulVec (g ∘ y) =
      g ∘ ((A.map (algebraMap K L)).mulVec y) := by
  funext i
  calc
    (A.mulVec (g ∘ y)) i = ∑ j : Fin c, A i j • g (y j) := by
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, smul_eq_mul]
    _ = ∑ j : Fin c, g (A i j • y j) := by
      simp only [map_smul]
    _ = g (∑ j : Fin c, A i j • y j) := by
      rw [map_sum]
    _ = (g ∘ ((A.map (algebraMap K L)).mulVec y)) i := by
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Algebra.smul_def]

/-- Theorem 36 linear-system consistency is invariant under an injective
field homomorphism. The reverse implication applies a base-field linear
retraction to any solution over the larger field. -/
theorem linear_consistent_map_iff
    {K L : Type*} [Field K] [Field L] {r c : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ)
    (A : Matrix (Fin r) (Fin c) K) (b : Fin r → K) :
    (∃ x : Fin c → K, A.mulVec x = b) ↔
      ∃ y : Fin c → L, (A.map φ).mulVec y = φ ∘ b := by
  letI : Algebra K L := φ.toAlgebra
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨φ ∘ x, ?_⟩
    funext i
    calc
      ((A.map φ).mulVec (φ ∘ x)) i =
          φ ((A.mulVec x) i) :=
        (RingHom.map_mulVec φ A x i).symm
      _ = (φ ∘ b) i := congrArg φ (congrFun hx i)
  · rintro ⟨y, hy⟩
    have h : Function.Injective (algebraMap K L) := by
      change Function.Injective (φ : K → L)
      exact hφ
    obtain ⟨g, hg⟩ := linearBaseChange_leftInverse h
    refine ⟨g ∘ y, ?_⟩
    calc
      A.mulVec (g ∘ y) =
          g ∘ ((A.map (algebraMap K L)).mulVec y) :=
        linearBaseChange_mulVec A g y
      _ = g ∘ ((A.map φ).mulVec y) := rfl
      _ = g ∘ (φ ∘ b) :=
        congrArg (fun z : Fin r → L => g ∘ z) hy
      _ = b := by
        funext i
        exact hg (b i)

/-- Theorem 36 homogeneous stationarity and defect equations, together
with unit-mass normalization, are solvable over the base field exactly
when they are solvable over an extension field. No square-matrix
hypothesis is required. -/
theorem linear_homogeneous_normalized_map_iff
    {K L : Type*} [Field K] [Field L] {r c : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ)
    (A : Matrix (Fin r) (Fin c) K) :
    (∃ x : Fin c → K,
      (∀ i : Fin r, (A.mulVec x) i = 0) ∧
        (∑ j : Fin c, x j) = 1) ↔
      ∃ y : Fin c → L,
        (∀ i : Fin r, ((A.map φ).mulVec y) i = 0) ∧
          (∑ j : Fin c, y j) = 1 := by
  letI : Algebra K L := φ.toAlgebra
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨φ ∘ x, ?_, ?_⟩
    · intro i
      calc
        ((A.map φ).mulVec (φ ∘ x)) i =
            φ ((A.mulVec x) i) :=
          (RingHom.map_mulVec φ A x i).symm
        _ = φ 0 := congrArg φ (hx i)
        _ = 0 := map_zero φ
    · calc
        (∑ j : Fin c, (φ ∘ x) j) = φ (∑ j : Fin c, x j) := by
          simp only [Function.comp_apply, map_sum]
        _ = φ (1 : K) := congrArg φ hs
        _ = 1 := map_one φ
  · rintro ⟨y, hy, hs⟩
    have h : Function.Injective (algebraMap K L) := by
      change Function.Injective (φ : K → L)
      exact hφ
    obtain ⟨g, hg⟩ := linearBaseChange_leftInverse h
    refine ⟨g ∘ y, ?_, ?_⟩
    · intro i
      calc
        (A.mulVec (g ∘ y)) i =
            g (((A.map (algebraMap K L)).mulVec y) i) :=
          congrFun (linearBaseChange_mulVec A g y) i
        _ = g (((A.map φ).mulVec y) i) := rfl
        _ = g (0 : L) := congrArg g (hy i)
        _ = 0 := map_zero g
    · calc
        (∑ j : Fin c, (g ∘ y) j) = g (∑ j : Fin c, y j) := by
          simp only [Function.comp_apply, map_sum]
        _ = g (1 : L) := congrArg g hs
        _ = 1 := by
          simpa only [map_one] using hg (1 : K)

/-- Theorem 36 linear-system consistency is invariant along a tower of
injective field homomorphisms, by composing the embeddings. -/
theorem linear_consistent_tower_iff
    {K M L : Type*} [Field K] [Field M] [Field L] {r c : ℕ}
    (φ : K →+* M) (ψ : M →+* L)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (A : Matrix (Fin r) (Fin c) K) (b : Fin r → K) :
    (∃ x : Fin c → K, A.mulVec x = b) ↔
      ∃ z : Fin c → L,
        (A.map (ψ.comp φ)).mulVec z = (ψ.comp φ) ∘ b := by
  exact linear_consistent_map_iff (ψ.comp φ) (hψ.comp hφ) A b

end Agafonov

#print axioms Agafonov.linear_consistent_map_iff
#print axioms Agafonov.linear_homogeneous_normalized_map_iff
#print axioms Agafonov.linear_consistent_tower_iff
