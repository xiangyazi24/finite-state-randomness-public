import Agafonov.MatrixNormality.PositiveEigenvalueModulus
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Strict peripheral eigenvalue bound for positive matrices

This module proves the strict part of clause (1) of Lemma 35 of
Bienvenu, Cifuentes, and Gimbert, *Characterizing normality via
automata and random matrix products*, arXiv:2604.12457v1, p. 32.

For a strictly positive matrix, every complex eigenvalue has modulus at
most the eigenvalue of a positive left eigenrow. Equality forces the
complex eigenvalue itself to be that positive real eigenvalue.
-/

namespace Agafonov

open scoped BigOperators ComplexConjugate

private theorem positiveEigenvalue_weighted_average_eq
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (hpSum : ∑ i, p i = 1)
    (f : Fin m → ℂ) (t : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ i, ‖f i‖ ≤ R) (ht : ‖t‖ = R)
    (havg : ∑ i, (p i : ℂ) * f i = t) :
    ∀ i, f i = t := by
  have hcomplex :
      ∑ i : Fin m, (p i : ℂ) * (conj t * f i) = conj t * t := by
    calc
      _ = conj t * (∑ i : Fin m, (p i : ℂ) * f i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = conj t * t := by rw [havg]
  have hrealMap :
      (∑ i : Fin m, (p i : ℂ) * (conj t * f i)).re =
        ∑ i : Fin m, p i * (conj t * f i).re := by
    change Complex.reAddGroupHom
      (∑ i : Fin m, (p i : ℂ) * (conj t * f i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    simp [Complex.reAddGroupHom]
  have hreal :
      ∑ i : Fin m, p i * (conj t * f i).re = R ^ 2 := by
    calc
      _ = (∑ i : Fin m, (p i : ℂ) * (conj t * f i)).re :=
        hrealMap.symm
      _ = (conj t * t).re := congrArg Complex.re hcomplex
      _ = Complex.normSq t := by
        rw [← Complex.normSq_eq_conj_mul_self]
        simp
      _ = R ^ 2 := by rw [Complex.normSq_eq_norm_sq, ht]
  have hg (i : Fin m) : (conj t * f i).re ≤ R ^ 2 := by
    calc
      (conj t * f i).re ≤ ‖conj t * f i‖ := Complex.re_le_norm _
      _ = ‖t‖ * ‖f i‖ := by rw [Complex.norm_mul, Complex.norm_conj]
      _ ≤ R * R := by
        rw [ht]
        exact mul_le_mul_of_nonneg_left (hf i) hR.le
      _ = R ^ 2 := by ring
  have hdef :
      ∑ i : Fin m, p i * (R ^ 2 - (conj t * f i).re) = 0 := by
    calc
      _ = (∑ i : Fin m, p i * R ^ 2) -
          ∑ i : Fin m, p i * (conj t * f i).re := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = (∑ i : Fin m, p i) * R ^ 2 -
          ∑ i : Fin m, p i * (conj t * f i).re := by
        rw [← Finset.sum_mul]
      _ = 0 := by rw [hpSum, hreal]; ring
  intro k
  have htermNonneg (i : Fin m) :
      0 ≤ p i * (R ^ 2 - (conj t * f i).re) :=
    mul_nonneg (hp i).le (sub_nonneg.mpr (hg i))
  have htermLe :
      p k * (R ^ 2 - (conj t * f k).re) ≤ 0 := by
    calc
      p k * (R ^ 2 - (conj t * f k).re) ≤
          ∑ i : Fin m, p i * (R ^ 2 - (conj t * f i).re) :=
        Finset.single_le_sum (fun i _hi => htermNonneg i) (Finset.mem_univ k)
      _ = 0 := hdef
  have htermZero :
      p k * (R ^ 2 - (conj t * f k).re) = 0 :=
    le_antisymm htermLe (htermNonneg k)
  have hgap : R ^ 2 - (conj t * f k).re = 0 :=
    (mul_eq_zero.mp htermZero).resolve_left (ne_of_gt (hp k))
  have hgEq : (conj t * f k).re = R ^ 2 :=
    (sub_eq_zero.mp hgap).symm
  have hnormA : ‖conj t * f k‖ = R ^ 2 := by
    apply le_antisymm
    · calc
        ‖conj t * f k‖ = ‖t‖ * ‖f k‖ := by
          rw [Complex.norm_mul, Complex.norm_conj]
        _ ≤ R * R := by
          rw [ht]
          exact mul_le_mul_of_nonneg_left (hf k) hR.le
        _ = R ^ 2 := by ring
    · calc
        R ^ 2 = (conj t * f k).re := hgEq.symm
        _ ≤ ‖conj t * f k‖ := Complex.re_le_norm _
  have him : (conj t * f k).im = 0 :=
    (Complex.abs_re_eq_norm).mp (by
      calc
        |(conj t * f k).re| = R ^ 2 := by
          rw [hgEq, abs_of_nonneg (sq_nonneg R)]
        _ = ‖conj t * f k‖ := hnormA.symm)
  have ha : conj t * f k = (R ^ 2 : ℂ) := by
    apply Complex.ext
    · simpa [sq] using hgEq
    · simpa [sq] using him
  have htt : conj t * t = (R ^ 2 : ℂ) := by
    calc
      conj t * t = (Complex.normSq t : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
      _ = (‖t‖ ^ 2 : ℂ) := by
        exact_mod_cast (Complex.normSq_eq_norm_sq t)
      _ = (R ^ 2 : ℂ) := by rw [ht]
  have hconj : conj t ≠ 0 := by
    intro h
    have hzero : ‖t‖ = 0 := by
      rw [← Complex.norm_conj t, h]
      simp
    exact (ne_of_gt hR) (by rw [ht] at hzero; exact hzero)
  exact mul_left_cancel₀ hconj (ha.trans htt.symm)

private theorem positiveStochastic_peripheral_eigenvalue
    {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP : ∀ j i, 0 < P j i)
    (hPsum : ∀ j, ∑ i, P j i = 1)
    (f : Fin m → ℂ) (ev : ℂ)
    (hEigen : ∀ j, ∑ i, (P j i : ℂ) * f i = ev * f j)
    (hf : f ≠ 0) (hevNorm : ‖ev‖ = 1) :
    ev = 1 := by
  have hexists : ∃ i, f i ≠ 0 := by
    by_contra h
    apply hf
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hexists
  have hnormNe : ‖f i₀‖ ≠ 0 := by
    intro hzero
    exact hi₀ (Complex.norm_eq_zero_iff.mp hzero)
  have hnormPos : 0 < ‖f i₀‖ :=
    lt_of_le_of_ne (Complex.norm_nonneg _) (Ne.symm hnormNe)
  obtain ⟨j, _hj, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun i => ‖f i‖) ⟨i₀, Finset.mem_univ _⟩
  have hRpos : 0 < ‖f j‖ :=
    lt_of_lt_of_le hnormPos (hmax i₀ (Finset.mem_univ _))
  have hmax' (i : Fin m) : ‖f i‖ ≤ ‖f j‖ :=
    hmax i (Finset.mem_univ i)
  have hconst : ∀ i, f i = ev * f j :=
    positiveEigenvalue_weighted_average_eq
      (fun i => P j i) (fun i => hP j i) (hPsum j)
      f (ev * f j) (‖f j‖) hRpos hmax'
      (by rw [Complex.norm_mul, hevNorm, one_mul]) (hEigen j)
  have hfj : f j ≠ 0 := by
    intro hzero
    have hzero' : ‖f j‖ = 0 := by simp [hzero]
    exact (ne_of_gt hRpos) hzero'
  have hmul : ev * f j = 1 * f j := by
    simpa using (hconst j).symm
  have hevOne : ev = 1 := by
    apply mul_left_cancel₀ hfj
    simpa [mul_comm] using hmul
  exact hevOne

/-- If a complex eigenvalue has the maximal possible modulus for a
strictly positive matrix, it is the positive real eigenvalue.

This is the equality case of clause (1) of Lemma 35 of Bienvenu,
Cifuentes, and Gimbert, arXiv:2604.12457v1, p. 32. -/
theorem positiveMatrix_eigenvalue_norm_eq
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i)
    (hxA : Matrix.vecMul x A = fun i => c * x i)
    (μ : ℂ) (z : Fin m → ℂ) (hz : z ≠ 0)
    (hzA : Matrix.vecMul z
      (A.map (fun a : ℝ => (a : ℂ))) = fun i => μ * z i)
    (hNorm : ‖μ‖ = c) :
    μ = (c : ℂ) := by
  have hc : 0 < c :=
    positiveMatrix_positive_eigenvalue hm A hA x hx c hxA
  let P : Fin m → Fin m → ℝ :=
    fun j i => (x i * A i j) / (c * x j)
  let f : Fin m → ℂ := fun i => z i / (x i : ℂ)
  let ev : ℂ := μ / (c : ℂ)
  have hcC : (c : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hc)
  have hxiC (i : Fin m) : (x i : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (hx i))
  have hPpos : ∀ j i, 0 < P j i := by
    intro j i
    dsimp [P]
    exact div_pos (mul_pos (hx i) (hA i j)) (mul_pos hc (hx j))
  have hrow (j : Fin m) :
      (∑ i : Fin m, x i * A i j) = c * x j := by
    have h := congrFun hxA j
    change (∑ i : Fin m, x i * A i j) = c * x j at h
    exact h
  have hPsum (j : Fin m) : ∑ i : Fin m, P j i = 1 := by
    dsimp [P]
    calc
      ∑ i : Fin m, (x i * A i j) / (c * x j) =
          (∑ i : Fin m, x i * A i j) * (c * x j)⁻¹ := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      _ = (c * x j) * (c * x j)⁻¹ := by rw [hrow j]
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (mul_pos hc (hx j)))
  have hevNormBound : ‖ev‖ = 1 := by
    dsimp [ev]
    rw [Complex.norm_div, hNorm, Complex.norm_of_nonneg hc.le]
    exact div_self (ne_of_gt hc)
  have hEigen (j : Fin m) :
      ∑ i : Fin m, (P j i : ℂ) * f i = ev * f j := by
    have hcoord := congrFun hzA j
    change (∑ i : Fin m, z i * (A i j : ℂ)) = μ * z j at hcoord
    have hterm (i : Fin m) :
        (P j i : ℂ) * f i =
          (z i * (A i j : ℂ)) / ((c * x j : ℝ) : ℂ) := by
      dsimp [P, f]
      simp only [Complex.ofReal_div, Complex.ofReal_mul]
      field_simp [hxiC i, hcC, hxiC j]
    calc
      ∑ i : Fin m, (P j i : ℂ) * f i =
          ∑ i : Fin m, (z i * (A i j : ℂ)) / ((c * x j : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact hterm i
      _ = (∑ i : Fin m, z i * (A i j : ℂ)) /
          ((c * x j : ℝ) : ℂ) := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      _ = (μ * z j) / ((c * x j : ℝ) : ℂ) := by rw [hcoord]
      _ = ev * f j := by
        dsimp [ev, f]
        rw [Complex.ofReal_mul]
        field_simp [hcC, hxiC j]
  have hfne : f ≠ 0 := by
    intro hzero
    apply hz
    funext i
    have hfi : z i / (x i : ℂ) = 0 := by
      simpa [f] using congrFun hzero i
    have hmul : z i * (x i : ℂ)⁻¹ = 0 := by
      simpa only [div_eq_mul_inv] using hfi
    exact (mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (hxiC i))
  have hevOne :=
    positiveStochastic_peripheral_eigenvalue P hPpos hPsum f ev hEigen hfne hevNormBound
  have hdiv : μ / (c : ℂ) = 1 := by
    simpa [ev] using hevOne
  have hμ : μ = (c : ℂ) := by
    have h := hdiv
    field_simp [hcC] at h
    exact h
  exact hμ

/-- Every complex eigenvalue other than the positive real eigenvalue
has strictly smaller modulus. This is the strict uniqueness assertion
in clause (1) of Lemma 35 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, p. 32. -/
theorem positiveMatrix_eigenvalue_norm_lt
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i)
    (hxA : Matrix.vecMul x A = fun i => c * x i)
    (μ : ℂ) (z : Fin m → ℂ) (hz : z ≠ 0)
    (hzA : Matrix.vecMul z
      (A.map (fun a : ℝ => (a : ℂ))) = fun i => μ * z i)
    (hμ : μ ≠ (c : ℂ)) :
    ‖μ‖ < c := by
  have hle :=
    positiveMatrix_eigenvalue_norm_le hm A hA x c hx hxA μ z hz hzA
  by_contra hnot
  have hge : c ≤ ‖μ‖ := le_of_not_gt hnot
  have hNorm : ‖μ‖ = c := le_antisymm hle hge
  exact hμ (positiveMatrix_eigenvalue_norm_eq
    hm A hA x c hx hxA μ z hz hzA hNorm)

#print axioms Agafonov.positiveMatrix_eigenvalue_norm_eq
#print axioms Agafonov.positiveMatrix_eigenvalue_norm_lt

end Agafonov
