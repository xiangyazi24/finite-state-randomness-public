import Agafonov.MultiheadGales
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward partition and exponential gale decay

For Huang, Li, Lutz, and Lutz, Multi-Head Finite-State
Dimension (arXiv:2509.22912v2), Theorem 5.1, this is
the deterministic chaining step of Lemma 5.8.

The backward endpoint is floor(gamma*n)+1. Multiplication by
2^(-eta*N) makes the backward recurrence monotone, so its
maximum occurs among the finitely many base indices. The base
includes both zero and one, because the n=0 recurrence does
not decrease its index. No capital denominator is used.

An entropy-margin hypothesis then makes the rescaled capital
converge to zero. The result applies to nonnegative capital
without assuming the earlier block-probability estimates.
-/

namespace Agafonov.MultiheadHierarchyChaining

open Filter Topology

private theorem backwardBase_nonempty (n0 : ℕ) :
    (Finset.range (max 1 n0 + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Maximum normalized capital over the entire finite base interval. -/
noncomputable def backwardPartitionConstant
    (D : ℕ → ℝ) (η : ℝ) (n0 : ℕ) : ℝ :=
  (Finset.range (max 1 n0 + 1)).sup'
    (backwardBase_nonempty n0)
    (fun j => D j * (2 : ℝ) ^ (-η * (j : ℝ)))

private theorem backwardBase_le (D : ℕ → ℝ) (η : ℝ)
    (n0 N : ℕ) (hN : N ≤ max 1 n0) :
    D N * (2 : ℝ) ^ (-η * (N : ℝ)) ≤
      backwardPartitionConstant D η n0 := by
  unfold backwardPartitionConstant
  exact Finset.le_sup'
    (fun j : ℕ => D j * (2 : ℝ) ^ (-η * (j : ℝ)))
    (Finset.mem_range.mpr (by omega))

/-- The finite maximum is nonnegative for nonnegative capital. -/
theorem backwardPartitionConstant_nonneg
    (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (η : ℝ) (n0 : ℕ) :
    0 ≤ backwardPartitionConstant D η n0 := by
  have hzero :
      0 ≤ D 0 * (2 : ℝ) ^ (-η * (0 : ℝ)) :=
    mul_nonneg (hD 0) (by positivity)
  have hb := backwardBase_le D η n0 0 (by omega)
  rw [Nat.cast_zero] at hb
  exact hzero.trans hb

private theorem backwardFloor_lt
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 0 < n) :
    ⌊γ * (n : ℝ)⌋₊ + 1 < n + 1 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsmall : γ * (n : ℝ) < (n : ℝ) := by
    calc
      γ * (n : ℝ) < 1 * (n : ℝ) :=
        mul_lt_mul_of_pos_right hγ1 hnr
      _ = (n : ℝ) := one_mul _
  have hnonneg : 0 ≤ γ * (n : ℝ) :=
    mul_nonneg hγ0 (Nat.cast_nonneg n)
  have hfloor : ⌊γ * (n : ℝ)⌋₊ < n :=
    (Nat.floor_lt hnonneg).mpr hsmall
  omega

private theorem backwardNormalizedStep
    (γ η : ℝ) (n0 : ℕ) (D : ℕ → ℝ)
    (hrec : ∀ n, n0 ≤ n →
      D (n + 1) ≤ D (⌊γ * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (η * ((n : ℝ) - (⌊γ * (n : ℝ)⌋₊ : ℝ))))
    (n : ℕ) (hn0 : n0 ≤ n) :
    D (n + 1) * (2 : ℝ) ^ (-η * ((n + 1 : ℕ) : ℝ)) ≤
      D (⌊γ * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (-η * ((⌊γ * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ)) := by
  let k : ℕ := ⌊γ * (n : ℝ)⌋₊
  change D (n + 1) * (2 : ℝ) ^ (-η * ((n + 1 : ℕ) : ℝ)) ≤
    D (k + 1) * (2 : ℝ) ^ (-η * ((k + 1 : ℕ) : ℝ))
  have hrec' :
      D (n + 1) ≤
        D (k + 1) * (2 : ℝ) ^ (η * ((n : ℝ) - (k : ℝ))) :=
    hrec n hn0
  have hexp :
      η * ((n : ℝ) - (k : ℝ)) +
          (-η * ((n + 1 : ℕ) : ℝ)) =
        -η * ((k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  calc
    D (n + 1) * (2 : ℝ) ^ (-η * ((n + 1 : ℕ) : ℝ)) ≤
        (D (k + 1) *
          (2 : ℝ) ^ (η * ((n : ℝ) - (k : ℝ)))) *
          (2 : ℝ) ^ (-η * ((n + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hrec'
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    _ = D (k + 1) * (2 : ℝ) ^ (-η * ((k + 1 : ℕ) : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp]

/-- Sharp backward partition: the exponent is eta*N, without
a multiplicative factor depending on 1-gamma. -/
theorem backwardPartitionBound
    (γ η : ℝ) (n0 : ℕ) (D : ℕ → ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrec : ∀ n, n0 ≤ n →
      D (n + 1) ≤ D (⌊γ * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (η * ((n : ℝ) - (⌊γ * (n : ℝ)⌋₊ : ℝ)))) :
    ∀ N : ℕ,
      D N ≤ backwardPartitionConstant D η n0 *
        (2 : ℝ) ^ (η * (N : ℝ)) := by
  have hnormalized :
      ∀ N : ℕ,
        D N * (2 : ℝ) ^ (-η * (N : ℝ)) ≤
          backwardPartitionConstant D η n0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
        by_cases hbase : N ≤ max 1 n0
        · exact backwardBase_le D η n0 N hbase
        · cases N with
          | zero => omega
          | succ n =>
              have hn : 0 < n := by omega
              have hn0 : n0 ≤ n := by omega
              have hk : ⌊γ * (n : ℝ)⌋₊ + 1 < n + 1 :=
                backwardFloor_lt γ hγ0 hγ1 hn
              exact
                (backwardNormalizedStep γ η n0 D hrec n hn0).trans
                  (ih _ hk)
  intro N
  have hcancel :
      (2 : ℝ) ^ (-η * (N : ℝ)) *
          (2 : ℝ) ^ (η * (N : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hz : -η * (N : ℝ) + η * (N : ℝ) = 0 := by ring
    rw [hz, Real.rpow_zero]
  calc
    D N = (D N * (2 : ℝ) ^ (-η * (N : ℝ))) *
        (2 : ℝ) ^ (η * (N : ℝ)) := by
          rw [mul_assoc, hcancel, mul_one]
    _ ≤ backwardPartitionConstant D η n0 *
        (2 : ℝ) ^ (η * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (hnormalized N)
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))

/-- Nonnegative version, including the sign of the explicit C. -/
theorem backwardPartitionBound_nonneg
    (γ η : ℝ) (n0 : ℕ) (D : ℕ → ℝ)
    (hD : ∀ n, 0 ≤ D n)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrec : ∀ n, n0 ≤ n →
      D (n + 1) ≤ D (⌊γ * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (η * ((n : ℝ) - (⌊γ * (n : ℝ)⌋₊ : ℝ)))) :
    0 ≤ backwardPartitionConstant D η n0 ∧
      ∀ N : ℕ, D N ≤ backwardPartitionConstant D η n0 *
        (2 : ℝ) ^ (η * (N : ℝ)) :=
  ⟨backwardPartitionConstant_nonneg D hD η n0,
    backwardPartitionBound γ η n0 D hγ0 hγ1 hrec⟩

private theorem rescaledRatio_lt_one
    (A : ℕ) (hA : 2 ≤ A) (s η : ℝ)
    (hs : s < 1) (hηpos : 0 < η)
    (hη : η < (1 - s) * Real.logb (2 : ℝ) (A : ℝ)) :
    0 ≤ (A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η ∧
      (A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η < 1 := by
  have hAone : (1 : ℝ) < (A : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < (2 : ℕ)) hA)
  have hApos : (0 : ℝ) < (A : ℝ) := zero_lt_one.trans hAone
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hlogtwo : 0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos hAone
  have hηlog : 0 < η * Real.log (2 : ℝ) := mul_pos hηpos hlogtwo
  have hslog : 0 < (1 - s) * Real.log (A : ℝ) :=
    mul_pos (sub_pos.mpr hs) hlogA
  have hineq := mul_lt_mul_of_pos_right hη hlogtwo
  rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hlogtwo.ne'] at hineq
  have hexp :
      (s - 1) * Real.log (A : ℝ) +
        η * Real.log (2 : ℝ) < 0 := by
    linarith [hineq, hηlog, hslog]
  have hratio :
      (A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η =
        Real.exp ((s - 1) * Real.log (A : ℝ) +
          η * Real.log (2 : ℝ)) := by
    calc
      (A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η =
          Real.exp (Real.log (A : ℝ) * (s - 1)) *
            Real.exp (Real.log (2 : ℝ) * η) := by
              rw [Real.rpow_def_of_pos hApos,
                Real.rpow_def_of_pos htwo]
      _ = Real.exp ((s - 1) * Real.log (A : ℝ) +
          η * Real.log (2 : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
  constructor
  · exact (mul_pos
      (Real.rpow_pos_of_pos hApos _)
      (Real.rpow_pos_of_pos htwo _)).le
  · calc
      (A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η =
          Real.exp ((s - 1) * Real.log (A : ℝ) +
            η * Real.log (2 : ℝ)) := hratio
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp
      _ = 1 := Real.exp_zero

/-- A normalized bound C*2^(eta*N) forces s-gale decay whenever
eta lies strictly below (1-s) log base two of the alphabet size. -/
theorem rescaledCapitalTendsToZero
    (A : ℕ) (hA : 2 ≤ A) (s η C : ℝ)
    (hs : s < 1) (hηpos : 0 < η)
    (hη : η < (1 - s) * Real.logb (2 : ℝ) (A : ℝ))
    (hC : 0 ≤ C) (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hbound : ∀ N, D N ≤ C * (2 : ℝ) ^ (η * (N : ℝ))) :
    Tendsto (fun N : ℕ =>
      (A : ℝ) ^ ((s - 1) * (N : ℝ)) * D N)
      atTop (𝓝 0) := by
  have hApos : (0 : ℝ) < (A : ℝ) := by
    have ha : 0 < A := by omega
    exact_mod_cast ha
  let r : ℝ := (A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η
  have hr : 0 ≤ r ∧ r < 1 := rescaledRatio_lt_one A hA s η hs hηpos hη
  have hpow (N : ℕ) :
      (A : ℝ) ^ ((s - 1) * (N : ℝ)) *
        (2 : ℝ) ^ (η * (N : ℝ)) = r ^ N := by
    change _ = ((A : ℝ) ^ (s - 1) * (2 : ℝ) ^ η) ^ N
    rw [Real.rpow_mul_natCast hApos.le (s - 1) N,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) η N,
      mul_pow]
  have hlow (N : ℕ) :
      0 ≤ (A : ℝ) ^ ((s - 1) * (N : ℝ)) * D N :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hApos _)) (hD N)
  have hupper (N : ℕ) :
      0 ≤ C * r ^ N ∧
        (A : ℝ) ^ ((s - 1) * (N : ℝ)) * D N ≤ C * r ^ N := by
    refine ⟨mul_nonneg hC (pow_nonneg hr.1 N), ?_⟩
    calc
      (A : ℝ) ^ ((s - 1) * (N : ℝ)) * D N ≤
          (A : ℝ) ^ ((s - 1) * (N : ℝ)) *
            (C * (2 : ℝ) ^ (η * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbound N)
          (le_of_lt (Real.rpow_pos_of_pos hApos _))
      _ = C * ((A : ℝ) ^ ((s - 1) * (N : ℝ)) *
          (2 : ℝ) ^ (η * (N : ℝ))) := by ring
      _ = C * r ^ N := by rw [hpow N]
  have hgeom :
      Tendsto (fun N : ℕ => C * r ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).const_mul C
  exact squeeze_zero hlow (fun N => (hupper N).2) hgeom

/-- A real prefix sequence tending to zero is not unbounded above. -/
theorem tendstoZero_notSuccess {α : Type*}
    (d : List α → ℝ) (x : ℕ → α)
    (hzero : Tendsto (fun n => d (prefixList x n)) atTop (𝓝 0)) :
    ¬ Multihead.Success d x := by
  intro hsuccess
  have hsmall :
      ∀ᶠ n : ℕ in atTop, d (prefixList x n) < (1 : ℝ) :=
    hzero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨n, hn, hlarge⟩ :=
    (Multihead.success_iff_limsupInfinite d x).mp hsuccess 1 N
  exact (not_lt_of_ge hlarge) (hN n hn)

/-- The same zero limit precludes both ordinary and strong success. -/
theorem tendstoZero_noSuccess {α : Type*}
    (d : List α → ℝ) (x : ℕ → α)
    (hzero : Tendsto (fun n => d (prefixList x n)) atTop (𝓝 0)) :
    ¬ Multihead.Success d x ∧ ¬ Multihead.StrongSuccess d x := by
  refine ⟨tendstoZero_notSuccess d x hzero, ?_⟩
  intro hstrong
  exact (tendstoZero_notSuccess d x hzero)
    (Multihead.strongSuccess_implies_success d x hstrong)

/-- Length-rescaled word values tend to zero on every stream. -/
theorem wordRescaledCapitalTendsToZero {α : Type*}
    (A : ℕ) (hA : 2 ≤ A) (s η C : ℝ)
    (hs : s < 1) (hηpos : 0 < η)
    (hη : η < (1 - s) * Real.logb (2 : ℝ) (A : ℝ))
    (hC : 0 ≤ C) (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hbound : ∀ N, D N ≤ C * (2 : ℝ) ^ (η * (N : ℝ)))
    (d : List α → ℝ)
    (hd : ∀ w, d w =
      (A : ℝ) ^ ((s - 1) * (w.length : ℝ)) * D w.length)
    (x : ℕ → α) :
    Tendsto (fun n => d (prefixList x n)) atTop (𝓝 0) := by
  have hvalues :
      (fun n : ℕ => d (prefixList x n)) =
        (fun n : ℕ =>
          (A : ℝ) ^ ((s - 1) * (n : ℝ)) * D n) := by
    funext n
    rw [hd, prefix_length]
  rw [hvalues]
  exact rescaledCapitalTendsToZero A hA s η C hs hηpos hη
    hC D hD hbound

/-- Both success notions fail for every stream on length-rescaled values. -/
theorem wordRescaledCapital_noSuccess {α : Type*}
    (A : ℕ) (hA : 2 ≤ A) (s η C : ℝ)
    (hs : s < 1) (hηpos : 0 < η)
    (hη : η < (1 - s) * Real.logb (2 : ℝ) (A : ℝ))
    (hC : 0 ≤ C) (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hbound : ∀ N, D N ≤ C * (2 : ℝ) ^ (η * (N : ℝ)))
    (d : List α → ℝ)
    (hd : ∀ w, d w =
      (A : ℝ) ^ ((s - 1) * (w.length : ℝ)) * D w.length)
    (x : ℕ → α) :
    ¬ Multihead.Success d x ∧ ¬ Multihead.StrongSuccess d x :=
  tendstoZero_noSuccess d x
    (wordRescaledCapitalTendsToZero A hA s η C hs hηpos hη
      hC D hD hbound d hd x)

/-- Binary specialization: log base two of the alphabet size is one. -/
theorem binaryRescaledCapitalTendsToZero
    (s η C : ℝ) (hs : s < 1) (hηpos : 0 < η)
    (hη : η < 1 - s) (hC : 0 ≤ C)
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hbound : ∀ N, D N ≤ C * (2 : ℝ) ^ (η * (N : ℝ))) :
    Tendsto (fun N : ℕ =>
      (2 : ℝ) ^ ((s - 1) * (N : ℝ)) * D N)
      atTop (𝓝 0) := by
  have hlog :
      η < (1 - s) * Real.logb (2 : ℝ) (2 : ℝ) := by
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hη
  exact rescaledCapitalTendsToZero 2 (by decide) s η C
    hs hηpos hlog hC D hD hbound

/-- Binary length-rescaled values fail ordinary and strong success. -/
theorem binaryWordRescaledCapital_noSuccess {α : Type*}
    (s η C : ℝ) (hs : s < 1) (hηpos : 0 < η)
    (hη : η < 1 - s) (hC : 0 ≤ C)
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hbound : ∀ N, D N ≤ C * (2 : ℝ) ^ (η * (N : ℝ)))
    (d : List α → ℝ)
    (hd : ∀ w, d w =
      (2 : ℝ) ^ ((s - 1) * (w.length : ℝ)) * D w.length)
    (x : ℕ → α) :
    ¬ Multihead.Success d x ∧ ¬ Multihead.StrongSuccess d x := by
  have hvalues :
      (fun n : ℕ => d (prefixList x n)) =
        (fun n : ℕ =>
          (2 : ℝ) ^ ((s - 1) * (n : ℝ)) * D n) := by
    funext n
    rw [hd, prefix_length]
  have hzero :
      Tendsto (fun n => d (prefixList x n)) atTop (𝓝 0) := by
    rw [hvalues]
    exact binaryRescaledCapitalTendsToZero s η C hs hηpos hη hC D hD hbound
  exact tendstoZero_noSuccess d x hzero

/-- Full chain from the backward recurrence to failure of both
success notions, with the explicit finite-maximum constant. -/
theorem backwardWordRescaled_noSuccess {α : Type*}
    (A : ℕ) (hA : 2 ≤ A) (γ η s : ℝ) (n0 : ℕ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hs : s < 1) (hηpos : 0 < η)
    (hη : η < (1 - s) * Real.logb (2 : ℝ) (A : ℝ))
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hrec : ∀ n, n0 ≤ n →
      D (n + 1) ≤ D (⌊γ * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (η * ((n : ℝ) - (⌊γ * (n : ℝ)⌋₊ : ℝ))))
    (d : List α → ℝ)
    (hd : ∀ w, d w =
      (A : ℝ) ^ ((s - 1) * (w.length : ℝ)) * D w.length)
    (x : ℕ → α) :
    ¬ Multihead.Success d x ∧ ¬ Multihead.StrongSuccess d x :=
  wordRescaledCapital_noSuccess A hA s η
    (backwardPartitionConstant D η n0)
    hs hηpos hη
    (backwardPartitionConstant_nonneg D hD η n0)
    D hD (backwardPartitionBound γ η n0 D hγ0 hγ1 hrec)
    d hd x

/-- The backward-chain failure of both success notions for A=2. -/
theorem binaryBackwardWordRescaled_noSuccess {α : Type*}
    (γ η s : ℝ) (n0 : ℕ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hs : s < 1) (hηpos : 0 < η) (hη : η < 1 - s)
    (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N)
    (hrec : ∀ n, n0 ≤ n →
      D (n + 1) ≤ D (⌊γ * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (η * ((n : ℝ) - (⌊γ * (n : ℝ)⌋₊ : ℝ))))
    (d : List α → ℝ)
    (hd : ∀ w, d w =
      (2 : ℝ) ^ ((s - 1) * (w.length : ℝ)) * D w.length)
    (x : ℕ → α) :
    ¬ Multihead.Success d x ∧ ¬ Multihead.StrongSuccess d x := by
  have hlog :
      η < (1 - s) * Real.logb (2 : ℝ) (2 : ℝ) := by
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hη
  exact backwardWordRescaled_noSuccess 2 (by decide)
    γ η s n0 hγ0 hγ1 hs hηpos hlog D hD hrec d hd x

end Agafonov.MultiheadHierarchyChaining

#print axioms Agafonov.MultiheadHierarchyChaining.backwardPartitionConstant_nonneg
#print axioms Agafonov.MultiheadHierarchyChaining.backwardPartitionBound
#print axioms Agafonov.MultiheadHierarchyChaining.backwardPartitionBound_nonneg
#print axioms Agafonov.MultiheadHierarchyChaining.rescaledCapitalTendsToZero
#print axioms Agafonov.MultiheadHierarchyChaining.tendstoZero_notSuccess
#print axioms Agafonov.MultiheadHierarchyChaining.tendstoZero_noSuccess
#print axioms Agafonov.MultiheadHierarchyChaining.wordRescaledCapitalTendsToZero
#print axioms Agafonov.MultiheadHierarchyChaining.wordRescaledCapital_noSuccess
#print axioms Agafonov.MultiheadHierarchyChaining.binaryRescaledCapitalTendsToZero
#print axioms Agafonov.MultiheadHierarchyChaining.binaryWordRescaledCapital_noSuccess
#print axioms Agafonov.MultiheadHierarchyChaining.backwardWordRescaled_noSuccess
#print axioms Agafonov.MultiheadHierarchyChaining.binaryBackwardWordRescaled_noSuccess
