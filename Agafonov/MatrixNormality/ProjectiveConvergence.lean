module
public import Agafonov.Closing.Umbrella.ProjectiveFixedDirection
@[expose] public section

/-!
# Geometric convergence of pseudo-mixing matrix products

This is the nonempty-support, positive-iterate form of Proposition 27 of
Bienvenu–Cifuentes–Gimbert, *Characterizing normality via automata and
random matrix products* (arXiv:2604.12457v1).  The proof constructs the
limiting positive direction through the normalized matrix iteration.
-/

namespace Agafonov
open scoped BigOperators

/-- Every positive-support row keeps the same positive support under
every power of a pseudo-mixing matrix. -/
private theorem pmPowerSupport {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u)
    (n : ℕ) :
    HasPosSupport E (Matrix.vecMul u (W ^ n)) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact pseudoMixes_vecMul_support W hW E hmix _ ih

/-- Repeated pseudo-mixing contracts distance to a positive eigen-direction.
Scaling invariance eliminates the eigenvalue from the distance. -/
private theorem pmPowerRate {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (τ : ℝ) (hτpos : 0 < τ)
    (hcontr : ∀ u v : Fin m → ℝ,
      HasPosSupport E u → HasPosSupport E v →
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
          τ * HilbertDist E u v)
    (u x : Fin m → ℝ)
    (hu : HasPosSupport E u) (hx : HasPosSupport E x)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hEigen : Matrix.vecMul x W = fun j => ρ * x j)
    (n : ℕ) :
    HilbertDist E (Matrix.vecMul u (W ^ (n + 1))) x ≤
      τ ^ n * HilbertDist E (Matrix.vecMul u W) x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hy := pmPowerSupport W hW E hmix u hu (n + 1)
      have hyW := pseudoMixes_vecMul_support W hW E hmix _ hy
      have heqPower :
          Matrix.vecMul u (W ^ ((n + 1) + 1)) =
            Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W := by
        rw [pow_succ, ← Matrix.vecMul_vecMul]
      have heqDist :
          HilbertDist E (Matrix.vecMul u (W ^ ((n + 1) + 1))) x =
          HilbertDist E
            (Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W)
            (Matrix.vecMul x W) := by
        rw [heqPower, hEigen]
        simpa only [one_mul] using
          (hilbert_scale E
            (Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W)
            x hyW hx 1 ρ (by norm_num) hρ).symm
      calc
        HilbertDist E (Matrix.vecMul u (W ^ ((n + 1) + 1))) x =
            HilbertDist E
              (Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W)
              (Matrix.vecMul x W) := heqDist
        _ ≤ τ * HilbertDist E (Matrix.vecMul u (W ^ (n + 1))) x :=
          hcontr _ x hy hx
        _ ≤ τ * (τ ^ n * HilbertDist E (Matrix.vecMul u W) x) :=
          mul_le_mul_of_nonneg_left ih hτpos.le
        _ = τ ^ (n + 1) * HilbertDist E (Matrix.vecMul u W) x := by
          rw [pow_succ]
          ring

/-- Repaired Proposition 27 of Bienvenu–Cifuentes–Gimbert
(arXiv:2604.12457v1, pp. 21–22): the nonempty pseudo-mixed
support admits a normalized positive left eigenvector, and every
positive starting direction converges to it uniformly at a geometric
rate from the first application onward. -/
theorem pseudoMixes_geometric_convergence {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    ∃ x : Fin m → ℝ, HasPosSupport E x ∧ (∑ i, x i) = 1 ∧
      (∃ ρ : ℝ, 0 < ρ ∧ Matrix.vecMul x W = fun j => ρ * x j) ∧
      ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ τ < 1 ∧
        ∀ u : Fin m → ℝ, HasPosSupport E u → ∀ k : ℕ, 1 ≤ k →
          HilbertDist E (Matrix.vecMul u (W ^ k)) x ≤ c * τ ^ k := by
  classical
  obtain ⟨D, hD, hdiam⟩ := pmImageDiameter W hW E hE hmix
  obtain ⟨τ, hτpos, hτlt, hcontr⟩ :=
    pseudoMixes_contraction W hW E hE hmix
  obtain ⟨x, hx, hxUnit, ρ, hρ, hEigen⟩ :=
    pmFixedDirection W hW E hE hmix D τ
      hD hτpos hτlt hcontr hdiam
  let c : ℝ := (D + 1) / τ
  have hc : 0 < c := div_pos (by linarith) hτpos
  refine ⟨x, hx, hxUnit, ⟨ρ, hρ, hEigen⟩, c, τ, hc, hτpos, hτlt, ?_⟩
  intro u hu k hk
  have huW := pseudoMixes_vecMul_support W hW E hmix u hu
  have hfirstEq :
      HilbertDist E (Matrix.vecMul u W) x =
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul x W) := by
    rw [hEigen]
    simpa only [one_mul] using
      (hilbert_scale E (Matrix.vecMul u W) x huW hx
        1 ρ (by norm_num) hρ).symm
  have hfirst :
      HilbertDist E (Matrix.vecMul u W) x ≤ D := by
    rw [hfirstEq]
    exact hdiam u x hu hx
  cases k with
  | zero => omega
  | succ n =>
      have hpow :
          0 ≤ τ ^ n := pow_nonneg hτpos.le n
      calc
        HilbertDist E (Matrix.vecMul u (W ^ (n + 1))) x ≤
            τ ^ n * HilbertDist E (Matrix.vecMul u W) x :=
          pmPowerRate W hW E hmix τ hτpos hcontr
            u x hu hx ρ hρ hEigen n
        _ ≤ τ ^ n * D :=
          mul_le_mul_of_nonneg_left hfirst hpow
        _ ≤ c * τ ^ (n + 1) := by
          calc
            τ ^ n * D ≤ τ ^ n * (D + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hpow
            _ = c * τ ^ (n + 1) := by
              dsimp [c]
              rw [pow_succ]
              field_simp [hτpos.ne']

end Agafonov
