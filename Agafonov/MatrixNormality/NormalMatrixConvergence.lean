import Agafonov.MatrixNormality.NormalLiveDecay
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential convergence of matrix capital mass

This module converts exponential decay of live capital into exponential
convergence of total capital. The one-letter mass increment is controlled
on both sides by live capital, and a geometric tail estimate gives a
finite nonnegative limit. Bienvenu–Cifuentes–Gimbert (2026), Theorem 7.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

private theorem tSeven_geometric_sum_mul (r : ℝ) (d : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range d, r ^ j) = 1 - r ^ d := by
  induction d with
  | zero =>
      simp
  | succ d ih =>
      rw [Finset.sum_range_succ]
      calc
        (1 - r) * ((∑ j ∈ Finset.range d, r ^ j) + r ^ d) =
            (1 - r) * (∑ j ∈ Finset.range d, r ^ j) +
              (1 - r) * r ^ d := by ring
        _ = (1 - r ^ d) + (1 - r) * r ^ d := by rw [ih]
        _ = 1 - r ^ (d + 1) := by rw [pow_succ]; ring

private theorem tSeven_geometric_sum_bound
    (α : ℝ) (hα : 0 < α) (d : ℕ) :
    (∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) ≤
      (1 - Real.exp (-α))⁻¹ := by
  have hr : 0 < Real.exp (-α) := Real.exp_pos _
  have hrone : Real.exp (-α) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-α) := sub_pos.mpr hrone
  have hsum := tSeven_geometric_sum_mul (Real.exp (-α)) d
  rw [← one_div, le_div_iff₀ hden]
  calc
    (∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) *
        (1 - Real.exp (-α)) =
        (1 - Real.exp (-α)) *
          (∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) := by ring
    _ = 1 - (Real.exp (-α)) ^ d := hsum
    _ ≤ 1 := by nlinarith [pow_nonneg hr.le d]

private theorem tSeven_exp_shift (α : ℝ) (n d : ℕ) :
    Real.exp (-α * ((n + d : ℕ) : ℝ)) =
      Real.exp (-α * (n : ℝ)) * (Real.exp (-α)) ^ d := by
  have hgeom : Real.exp (-α * (d : ℝ)) = (Real.exp (-α)) ^ d := by
    rw [show -α * (d : ℝ) = (d : ℝ) * (-α) by ring, Real.exp_nat_mul]
  rw [Nat.cast_add, mul_add, Real.exp_add, hgeom]

private theorem tSeven_increment_range_bound
    (f : ℕ → ℝ) (α D : ℝ) (_hα : 0 < α)
    (hinc : ∀ n : ℕ,
      |f (n + 1) - f n| ≤ D * Real.exp (-α * (n : ℝ)))
    (n d : ℕ) :
    |f (n + d) - f n| ≤
      D * Real.exp (-α * (n : ℝ)) *
        (∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) := by
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hidx : n + (d + 1) = (n + d) + 1 := by omega
      rw [hidx]
      calc
        |f ((n + d) + 1) - f n| =
            |(f ((n + d) + 1) - f (n + d)) +
              (f (n + d) - f n)| := by congr 1; ring
        _ ≤ |f ((n + d) + 1) - f (n + d)| +
              |f (n + d) - f n| := abs_add_le _ _
        _ ≤ D * Real.exp (-α * ((n + d : ℕ) : ℝ)) +
              D * Real.exp (-α * (n : ℝ)) *
                (∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) :=
          add_le_add (hinc (n + d)) ih
        _ = D * Real.exp (-α * (n : ℝ)) *
              ((Real.exp (-α)) ^ d +
                ∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) := by
          rw [tSeven_exp_shift]
          ring
        _ = D * Real.exp (-α * (n : ℝ)) *
              (∑ j ∈ Finset.range (d + 1), (Real.exp (-α)) ^ j) := by
          rw [Finset.sum_range_succ]
          ring

private theorem tSeven_increment_tail_bound
    (f : ℕ → ℝ) (α D : ℝ) (hα : 0 < α) (hD : 0 ≤ D)
    (hinc : ∀ n : ℕ,
      |f (n + 1) - f n| ≤ D * Real.exp (-α * (n : ℝ)))
    (n m : ℕ) (hnm : n ≤ m) :
    |f m - f n| ≤
      (D / (1 - Real.exp (-α))) * Real.exp (-α * (n : ℝ)) := by
  let d : ℕ := m - n
  have hm : n + d = m := Nat.add_sub_of_le hnm
  rw [← hm]
  calc
    |f (n + d) - f n| ≤
        D * Real.exp (-α * (n : ℝ)) *
          (∑ j ∈ Finset.range d, (Real.exp (-α)) ^ j) :=
      tSeven_increment_range_bound f α D hα hinc n d
    _ ≤ D * Real.exp (-α * (n : ℝ)) *
          (1 - Real.exp (-α))⁻¹ :=
      mul_le_mul_of_nonneg_left
        (tSeven_geometric_sum_bound α hα d)
        (mul_nonneg hD (Real.exp_nonneg _))
    _ = (D / (1 - Real.exp (-α))) *
          Real.exp (-α * (n : ℝ)) := by
      rw [div_eq_mul_inv]
      ring

/-- The absolute change in total capital over one letter is at most
the alphabet size times the current live capital.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 32(e), and Theorem 7. -/
theorem tSeven_prefix_abs_mass_increment {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (hv : NonnegRow v)
    (n : ℕ) :
    |RowMass (Matrix.vecMul v
        (wordMatrixList M (prefixList X (n + 1)))) -
      RowMass (Matrix.vecMul v
        (wordMatrixList M (prefixList X n)))| ≤
      (q : ℝ) * rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
  let u : Fin m → ℝ :=
    Matrix.vecMul v (wordMatrixList M (prefixList X n))
  have hu : NonnegRow u :=
    tSeven_prefix_nonneg M hM X v hv n
  have hprefixOne :
      prefixList (fun i => X (n + i)) 1 = [X n] := by
    simp [prefixList]
  have hword :
      wordMatrixList M (prefixList (fun i => X (n + i)) 1) =
        M (X n) := by
    rw [hprefixOne]
    simp [wordMatrixList]
  have hrow :
      Matrix.vecMul v (wordMatrixList M (prefixList X (n + 1))) =
        Matrix.vecMul u (M (X n)) := by
    rw [tSeven_prefix_action M X v n 1, hword]
  have hdelta :
      RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X (n + 1)))) -
          RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) =
        RowMass (Matrix.vecMul u (M (X n))) - RowMass u := by
    rw [hrow]
  have hletter := rowLive_letter_increment M hM hsf u hu (X n)
  have hlive : 0 ≤ rowLive M u := rowLive_nonneg M u hu
  have hqNat : 1 ≤ q := Nat.succ_le_iff.mpr hq
  have hqReal : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqNat
  have hlow :
      -((q : ℝ) * rowLive M u) ≤
        RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X (n + 1)))) -
          RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
    calc
      -((q : ℝ) * rowLive M u) ≤ -rowLive M u := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hqReal) hlive]
      _ ≤ RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X (n + 1)))) -
            RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
        rw [hdelta]
        exact hletter.1
  have hhigh :
      RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X (n + 1)))) -
          RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) ≤
        (q : ℝ) * rowLive M u := by
    rw [hdelta]
    calc
      RowMass (Matrix.vecMul u (M (X n))) - RowMass u ≤
          ((q : ℝ) - 1) * rowLive M u := hletter.2
      _ ≤ (q : ℝ) * rowLive M u :=
        mul_le_mul_of_nonneg_right (by linarith) hlive
  exact abs_le.mpr ⟨hlow, hhigh⟩

/-- An exponentially summable bound on successive absolute increments
gives a finite limit and the corresponding geometric tail estimate.
The finite geometric-sum identity supplies the tail bound.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7, scalar convergence step. -/
theorem tSeven_geometric_increment_limit
    (f : ℕ → ℝ) (α D : ℝ) (hα : 0 < α) (hD : 0 ≤ D)
    (hinc : ∀ n : ℕ,
      |f (n + 1) - f n| ≤ D * Real.exp (-α * (n : ℝ))) :
    ∃ ℓ : ℝ, Tendsto f atTop (𝓝 ℓ) ∧
      ∀ n : ℕ,
        |f n - ℓ| ≤
          (D / (1 - Real.exp (-α))) *
            Real.exp (-α * (n : ℝ)) := by
  have hlin : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hα
  have hExp : Tendsto (fun n : ℕ => Real.exp (-α * (n : ℝ)))
      atTop (𝓝 0) := by
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr
      (fun n => by simp only [Function.comp_apply, neg_mul])
  let B : ℝ := D / (1 - Real.exp (-α))
  let b : ℕ → ℝ := fun n => B * Real.exp (-α * (n : ℝ))
  have hb : Tendsto b atTop (𝓝 0) := by
    dsimp [b, B]
    have hmul :=
      (tendsto_const_nhds (x := D / (1 - Real.exp (-α)))).mul hExp
    rwa [mul_zero] at hmul
  have hdist (n m : ℕ) (hnm : n ≤ m) :
      dist (f n) (f m) ≤ b n := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm, b, B] using
      (tSeven_increment_tail_bound f α D hα hD hinc n m hnm)
  have hcauchy : CauchySeq f :=
    cauchySeq_of_le_tendsto_0' b hdist hb
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htail (n : ℕ) : |f n - ℓ| ≤ b n := by
    have hlimAbs :
        Tendsto (fun m : ℕ => |f m - f n|) atTop (𝓝 |ℓ - f n|) :=
      (continuous_abs.tendsto (ℓ - f n)).comp (hℓ.sub_const (f n))
    have hevent : ∀ᶠ m : ℕ in atTop, |f m - f n| ≤ b n := by
      filter_upwards [eventually_ge_atTop n] with m hm
      simpa [b, B] using
        (tSeven_increment_tail_bound f α D hα hD hinc n m hm)
    have hle : |ℓ - f n| ≤ b n := le_of_tendsto hlimAbs hevent
    simpa only [abs_sub_comm] using hle
  refine ⟨ℓ, hℓ, ?_⟩
  intro n
  simpa only [b, B] using htail n

/-- Exponential live-capital decay implies exponentially fast
convergence of total mass. The limiting mass is nonnegative because
every finite-prefix row is nonnegative.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. -/
theorem tSeven_mass_convergence_of_live_bound {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (hv : NonnegRow v)
    (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (hdecay : ∀ n : ℕ,
      rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X n))) ≤
          C * Real.exp (-α * (n : ℝ))) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      Tendsto
        (fun n : ℕ => RowMass
          (Matrix.vecMul v (wordMatrixList M (prefixList X n))))
        atTop (𝓝 ℓ) ∧
      ∀ n : ℕ,
        |RowMass (Matrix.vecMul v
            (wordMatrixList M (prefixList X n))) - ℓ| ≤
          ((q : ℝ) * C / (1 - Real.exp (-α))) *
            Real.exp (-α * (n : ℝ)) := by
  let f : ℕ → ℝ := fun n =>
    RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n)))
  have hqReal : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hinc (n : ℕ) :
      |f (n + 1) - f n| ≤ ((q : ℝ) * C) * Real.exp (-α * (n : ℝ)) := by
    have hstep :=
      tSeven_prefix_abs_mass_increment hq M hM hsf X v hv n
    calc
      |f (n + 1) - f n| ≤
          (q : ℝ) * rowLive M
            (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
        simpa only [f] using hstep
      _ ≤ (q : ℝ) * (C * Real.exp (-α * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hdecay n) hqReal
      _ = ((q : ℝ) * C) * Real.exp (-α * (n : ℝ)) := by ring
  obtain ⟨ℓ, hℓ, hbound⟩ :=
    tSeven_geometric_increment_limit f α ((q : ℝ) * C) hα
      (mul_nonneg hqReal hC) hinc
  have hnonneg (n : ℕ) : 0 ≤ f n := by
    change 0 ≤ ∑ i : Fin m,
      (Matrix.vecMul v (wordMatrixList M (prefixList X n))) i
    exact Finset.sum_nonneg
      (fun i _ => (tSeven_prefix_nonneg M hM X v hv n) i)
  have hℓnn : 0 ≤ ℓ :=
    ge_of_tendsto hℓ (Filter.Eventually.of_forall hnonneg)
  refine ⟨ℓ, hℓnn, ?_, ?_⟩
  · simpa only [f] using hℓ
  · intro n
    simpa only [f] using hbound n

/-- Bienvenu–Cifuentes–Gimbert (2026), Theorem 7: along every normal
input stream, total capital converges exponentially fast, with a
matrix-family exponent independent of the stream and initial row. -/
theorem normalMatrix_mass_exponential_convergence {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (X : ℕ → Fin q), IsNormal X →
      ∀ (v : Fin m → ℝ), NonnegRow v →
        ∃ ℓ C : ℝ, 0 ≤ ℓ ∧ 0 ≤ C ∧
          Tendsto
            (fun n : ℕ =>
              RowMass (Matrix.vecMul v
                (wordMatrixList M (prefixList X n))))
            atTop (𝓝 ℓ) ∧
          ∀ n : ℕ,
            |RowMass (Matrix.vecMul v
                (wordMatrixList M (prefixList X n))) - ℓ| ≤
              C * Real.exp (-α * (n : ℝ)) := by
  obtain ⟨β, hβ, hLive⟩ := tSeven_live_exponential hq M hM hsf
  refine ⟨β / 2, by linarith, ?_⟩
  intro X hX v hv
  obtain ⟨C₀, hC₀, hdecay⟩ := hLive X hX v hv
  obtain ⟨ℓ, hℓ, hT, hbound⟩ :=
    tSeven_mass_convergence_of_live_bound hq M hM hsf X v hv
      (β / 2) C₀ (by linarith) hC₀ hdecay
  have hqReal : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hexp : Real.exp (-(β / 2)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-(β / 2)) := sub_pos.mpr hexp
  let C : ℝ := (q : ℝ) * C₀ / (1 - Real.exp (-(β / 2)))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (mul_nonneg hqReal hC₀) hden.le
  refine ⟨ℓ, C, hℓ, hC, hT, ?_⟩
  intro n
  simpa only [C] using hbound n

#print axioms tSeven_prefix_abs_mass_increment
#print axioms tSeven_geometric_increment_limit
#print axioms tSeven_mass_convergence_of_live_bound
#print axioms normalMatrix_mass_exponential_convergence

end Agafonov
