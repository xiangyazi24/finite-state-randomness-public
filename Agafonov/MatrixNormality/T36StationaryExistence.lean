module
public import Agafonov.MatrixNormality.T36StationaryRow
public import Agafonov.MatrixNormality.WordRiskCompensation
public import Agafonov.FiniteStationary
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Stationary mass-stable rows for Theorem 36, Case 2

A stable nonnegative unit row has a stationary representative for
the uniform average of the letter matrices. Cesaro averages remain
stable, nonnegative, and of unit mass. Compactness supplies a
convergent subsequence; telescoping makes its limit stationary.

This is the stationary-existence step of the Case 2 linear criterion
for Bienvenu--Cifuentes--Gimbert, Theorem 36
(arXiv:2604.12457v1, pp. 33--35). Neither superfairness nor the
star condition is required for this existence implication.
-/

namespace Agafonov

open scoped BigOperators
open Filter Topology

private theorem t36_stationary_mass_smul {m : ℕ}
    (c : ℝ) (s : Fin m → ℝ) :
    RowMass (c • s) = c * RowMass s := by
  simp only [RowMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem t36_stationary_mass_sum {m : ℕ} {ι : Type*}
    (K : Finset ι) (f : ι → Fin m → ℝ) :
    RowMass (∑ i ∈ K, f i) = ∑ i ∈ K, RowMass (f i) := by
  simp only [RowMass, Finset.sum_apply]
  exact Finset.sum_comm

private theorem t36_stationary_vecMul_matrix_sum {q m : ℕ}
    (s : Fin m → ℝ)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    Matrix.vecMul s (∑ a : Fin q, M a) =
      ∑ a : Fin q, Matrix.vecMul s (M a) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.sum_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem t36_stationary_vecMul_row_sum {m : ℕ}
    (K : Finset ℕ) (f : ℕ → Fin m → ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.vecMul (∑ k ∈ K, f k) P =
      ∑ k ∈ K, Matrix.vecMul (f k) P := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem t36_stationary_average_vecMul {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) :
    Matrix.vecMul s (t36AverageMatrix M) =
      (q : ℝ)⁻¹ • (∑ a : Fin q, Matrix.vecMul s (M a)) := by
  change Matrix.vecMul s
    ((q : ℝ)⁻¹ • (∑ a : Fin q, M a)) = _
  rw [Matrix.vecMul_smul, t36_stationary_vecMul_matrix_sum]

private theorem t36_stationary_stable_sum {q m : ℕ} {ι : Type*}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (K : Finset ι) (f : ι → Fin m → ℝ)
    (hf : ∀ i, StableRow M (f i)) :
    StableRow M (∑ i ∈ K, f i) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact stableRow_zero M
  | @insert a K ha ih =>
      rw [Finset.sum_insert ha]
      exact stableRow_add M (f a) (∑ i ∈ K, f i) (hf a) ih

/-- Prefixing one letter multiplies the corresponding matrix on the left. -/
private theorem t36_stationary_word_prefix {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (a : Fin q) (z : Fin N → Fin q) :
    wordMatrix M (Fin.cons a z) = M a * wordMatrix M z := by
  simp [wordMatrix, List.ofFn_succ]

private theorem t36_stationary_word_single {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (a : Fin q) :
    wordMatrix M (fun _ : Fin 1 => a) = M a := by
  simp [wordMatrix, List.ofFn_succ]

private theorem t36_stationary_stable_letter {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (a : Fin q) :
    StableRow M (Matrix.vecMul s (M a)) := by
  refine ⟨?_, ?_⟩
  · intro j
    change 0 ≤ ∑ i : Fin m, s i * M a i j
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hs.1 i) (hM a i j))
  · intro N z
    have hOne : RowMass (Matrix.vecMul s (M a)) = RowMass s := by
      simpa only [t36_stationary_word_single M a]
        using hs.2 1 (fun _ : Fin 1 => a)
    have hPrefix := hs.2 (N + 1) (Fin.cons a z)
    rw [t36_stationary_word_prefix M a z, ← Matrix.vecMul_vecMul] at hPrefix
    exact hPrefix.trans hOne.symm

/-- The average map preserves stable rows and their total mass. -/
private theorem t36_stationary_average_preserves {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (s : Fin m → ℝ) (hs : StableRow M s) :
    StableRow M (Matrix.vecMul s (t36AverageMatrix M)) ∧
      RowMass (Matrix.vecMul s (t36AverageMatrix M)) = RowMass s := by
  have hqReal : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hLetter (a : Fin q) :
      StableRow M (Matrix.vecMul s (M a)) :=
    t36_stationary_stable_letter M hM s hs a
  have hStableSum :
      StableRow M (∑ a : Fin q, Matrix.vecMul s (M a)) :=
    t36_stationary_stable_sum M Finset.univ
      (fun a => Matrix.vecMul s (M a)) hLetter
  have hLetterMass (a : Fin q) :
      RowMass (Matrix.vecMul s (M a)) = RowMass s := by
    simpa only [t36_stationary_word_single M a]
      using hs.2 1 (fun _ : Fin 1 => a)
  have hMassSum :
      RowMass (∑ a : Fin q, Matrix.vecMul s (M a)) =
        (q : ℝ) * RowMass s := by
    calc
      _ = ∑ a : Fin q, RowMass (Matrix.vecMul s (M a)) :=
        t36_stationary_mass_sum Finset.univ _
      _ = ∑ _a : Fin q, RowMass s := by
        apply Finset.sum_congr rfl
        intro a _
        exact hLetterMass a
      _ = (q : ℝ) * RowMass s := by simp [nsmul_eq_mul]
  constructor
  · rw [t36_stationary_average_vecMul]
    exact stableRow_smul M (q : ℝ)⁻¹
      (inv_nonneg.mpr hqReal.le) _ hStableSum
  · rw [t36_stationary_average_vecMul, t36_stationary_mass_smul,
        hMassSum, ← mul_assoc, inv_mul_cancel₀ hqReal.ne', one_mul]

/-- The orbit of a stable unit row under the average matrix
stays in the stable unit simplex. -/
private theorem t36_stationary_iterate_stable {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : StableRow M x)
    (hm : RowMass x = 1) (k : ℕ) :
    StableRow M (Matrix.vecMul x ((t36AverageMatrix M) ^ k)) ∧
      RowMass (Matrix.vecMul x ((t36AverageMatrix M) ^ k)) = 1 := by
  induction k with
  | zero =>
      simpa using And.intro hx hm
  | succ k ih =>
      have hStep := t36_stationary_average_preserves hq M hM
        (Matrix.vecMul x ((t36AverageMatrix M) ^ k)) ih.1
      have hPow :
          Matrix.vecMul x ((t36AverageMatrix M) ^ (k + 1)) =
            Matrix.vecMul
              (Matrix.vecMul x ((t36AverageMatrix M) ^ k))
              (t36AverageMatrix M) := by
        rw [pow_succ, ← Matrix.vecMul_vecMul]
      rw [hPow]
      exact ⟨hStep.1, hStep.2.trans ih.2⟩

/-- The Cesaro average has a nonzero denominator for every index. -/
private noncomputable def t36_stationary_cesaro {m : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (n : ℕ) : Fin m → ℝ :=
  (n + 1 : ℝ)⁻¹ •
    (∑ k ∈ Finset.range (n + 1), Matrix.vecMul x (P ^ k))

private theorem t36_stationary_cesaro_stable {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : StableRow M x)
    (hm : RowMass x = 1) (n : ℕ) :
    StableRow M (t36_stationary_cesaro (t36AverageMatrix M) x n) ∧
      RowMass (t36_stationary_cesaro (t36AverageMatrix M) x n) = 1 := by
  have hStableSum :
      StableRow M
        (∑ k ∈ Finset.range (n + 1),
          Matrix.vecMul x ((t36AverageMatrix M) ^ k)) :=
    t36_stationary_stable_sum M (Finset.range (n + 1))
      (fun k => Matrix.vecMul x ((t36AverageMatrix M) ^ k))
      (fun k => (t36_stationary_iterate_stable hq M hM x hx hm k).1)
  have hMassSum :
      RowMass
        (∑ k ∈ Finset.range (n + 1),
          Matrix.vecMul x ((t36AverageMatrix M) ^ k)) = (n + 1 : ℝ) := by
    calc
      _ = ∑ k ∈ Finset.range (n + 1),
          RowMass (Matrix.vecMul x ((t36AverageMatrix M) ^ k)) :=
        t36_stationary_mass_sum (Finset.range (n + 1)) _
      _ = ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (t36_stationary_iterate_stable hq M hM x hx hm k).2
      _ = (n + 1 : ℝ) := by simp
  constructor
  · dsimp only [t36_stationary_cesaro]
    exact stableRow_smul M (n + 1 : ℝ)⁻¹ (by positivity)
      _ hStableSum
  · dsimp only [t36_stationary_cesaro]
    rw [t36_stationary_mass_smul, hMassSum]
    exact inv_mul_cancel₀ (by positivity)

/-- Telescoping the finite sums gives the Cesaro stationarity defect. -/
private theorem t36_stationary_cesaro_boundary {m : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (n : ℕ) :
    Matrix.vecMul (t36_stationary_cesaro P x n) P -
      t36_stationary_cesaro P x n =
        (n + 1 : ℝ)⁻¹ •
          (Matrix.vecMul x (P ^ (n + 1)) - x) := by
  have hSum :
      Matrix.vecMul
          (∑ k ∈ Finset.range (n + 1), Matrix.vecMul x (P ^ k)) P -
        (∑ k ∈ Finset.range (n + 1), Matrix.vecMul x (P ^ k)) =
          Matrix.vecMul x (P ^ (n + 1)) - x := by
    rw [t36_stationary_vecMul_row_sum]
    have hNext (k : ℕ) :
        Matrix.vecMul (Matrix.vecMul x (P ^ k)) P =
          Matrix.vecMul x (P ^ (k + 1)) := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]
    simp_rw [hNext]
    funext i
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k => Matrix.vecMul x (P ^ k) i) (n + 1)]
    simp
  dsimp only [t36_stationary_cesaro]
  rw [Matrix.smul_vecMul, ← smul_sub, hSum]

/-- A unit nonnegative row has each coordinate at most one. -/
private theorem t36_stationary_coordinate_le_mass {m : ℕ}
    (s : Fin m → ℝ) (hs : NonnegRow s) (i : Fin m) :
    s i ≤ RowMass s := by
  change s i ≤ ∑ j : Fin m, s j
  exact Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)

/-- For a bounded probability orbit, the Cesaro stationarity
defect tends coordinatewise to zero. -/
private theorem t36_stationary_cesaro_defect_tendsto {m : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ)
    (hOrbit : ∀ k : ℕ,
      NonnegRow (Matrix.vecMul x (P ^ k)) ∧
      RowMass (Matrix.vecMul x (P ^ k)) = 1)
    (i : Fin m) :
    Tendsto
      (fun n => (Matrix.vecMul (t36_stationary_cesaro P x n) P) i -
        t36_stationary_cesaro P x n i) atTop (𝓝 0) := by
  have hzero :
      Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 1)
  apply squeeze_zero_norm' (Filter.Eventually.of_forall fun n => ?_) hzero
  have hxNonneg : NonnegRow x := by
    intro j
    simpa using (hOrbit 0).1 j
  have hxMass : RowMass x = 1 := by
    simpa using (hOrbit 0).2
  have hxLower : 0 ≤ x i := hxNonneg i
  have hxUpper : x i ≤ 1 := by
    calc
      x i ≤ RowMass x := t36_stationary_coordinate_le_mass x hxNonneg i
      _ = 1 := hxMass
  have hnLower : 0 ≤ Matrix.vecMul x (P ^ (n + 1)) i :=
    (hOrbit (n + 1)).1 i
  have hnUpper : Matrix.vecMul x (P ^ (n + 1)) i ≤ 1 := by
    calc
      _ ≤ RowMass (Matrix.vecMul x (P ^ (n + 1))) :=
        t36_stationary_coordinate_le_mass _
          (hOrbit (n + 1)).1 i
      _ = 1 := (hOrbit (n + 1)).2
  have hAbs :
      |Matrix.vecMul x (P ^ (n + 1)) i - x i| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hPoint :
      (Matrix.vecMul (t36_stationary_cesaro P x n) P) i -
          t36_stationary_cesaro P x n i =
        (n + 1 : ℝ)⁻¹ *
          (Matrix.vecMul x (P ^ (n + 1)) i - x i) := by
    have h := congrFun (t36_stationary_cesaro_boundary P x n) i
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [hPoint, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  calc
    (n + 1 : ℝ)⁻¹ *
        |Matrix.vecMul x (P ^ (n + 1)) i - x i| ≤
          (n + 1 : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hAbs (inv_nonneg.mpr (by positivity))
    _ = (1 : ℝ) / (n + 1) := by simp [div_eq_mul_inv]

private theorem t36_stationary_continuous_mass {m : ℕ} :
    Continuous (fun s : Fin m → ℝ => RowMass s) := by
  change Continuous (fun s : Fin m → ℝ => ∑ i : Fin m, s i)
  exact continuous_finsetSum Finset.univ
    (fun i _ => continuous_apply i)

private theorem t36_stationary_continuous_mass_vecMul {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun s : Fin m → ℝ =>
      RowMass (Matrix.vecMul s W)) := by
  change Continuous
    (fun s : Fin m → ℝ =>
      ∑ j : Fin m, ∑ i : Fin m, s i * W i j)
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).mul continuous_const

private theorem t36_stationary_closed_stable {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    IsClosed {s : Fin m → ℝ | StableRow M s} := by
  have hMass :
      IsClosed {s : Fin m → ℝ |
        ∀ (N : ℕ) (z : Fin N → Fin q),
          RowMass (Matrix.vecMul s (wordMatrix M z)) = RowMass s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun N =>
      isClosed_iInter fun z =>
        isClosed_eq (t36_stationary_continuous_mass_vecMul (wordMatrix M z))
          t36_stationary_continuous_mass
  have hNonneg :
      IsClosed {s : Fin m → ℝ | NonnegRow s} := by
    simp only [NonnegRow, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)
  change IsClosed
    ({s : Fin m → ℝ | NonnegRow s} ∩
      {s : Fin m → ℝ |
        ∀ (N : ℕ) (z : Fin N → Fin q),
          RowMass (Matrix.vecMul s (wordMatrix M z)) = RowMass s})
  exact hNonneg.inter hMass

private theorem t36_stationary_closed_stable_unit {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    IsClosed {s : Fin m → ℝ | StableRow M s ∧ RowMass s = 1} := by
  change IsClosed
    ({s : Fin m → ℝ | StableRow M s} ∩
      {s : Fin m → ℝ | RowMass s = 1})
  exact (t36_stationary_closed_stable M).inter
    (isClosed_eq t36_stationary_continuous_mass continuous_const)

/-- A stable unit row has a stable unit stationary representative
for the average matrix. Theorem 36, Case 2, stationary existence. -/
theorem t36_exists_stationary_of_stable {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : StableRow M x)
    (hm : RowMass x = 1) :
    ∃ π : Fin m → ℝ,
      StableRow M π ∧ RowMass π = 1 ∧
        Matrix.vecMul π (t36AverageMatrix M) = π := by
  let P := t36AverageMatrix M
  let K : Set (Fin m → ℝ) :=
    {s | StableRow M s ∧ RowMass s = 1}
  have hClosed : IsClosed K := by
    change IsClosed {s : Fin m → ℝ | StableRow M s ∧ RowMass s = 1}
    exact t36_stationary_closed_stable_unit M
  have hSubset : K ⊆ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin m) := by
    intro s hs
    change StableRow M s ∧ RowMass s = 1 at hs
    exact ⟨hs.1.1, hs.2⟩
  have hCompact : IsCompact K :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex (Fin m)).of_isClosed_subset hClosed hSubset
  have hCesaro (n : ℕ) : t36_stationary_cesaro P x n ∈ K := by
    change StableRow M (t36_stationary_cesaro P x n) ∧
      RowMass (t36_stationary_cesaro P x n) = 1
    exact t36_stationary_cesaro_stable hq M hM x hx hm n
  obtain ⟨π, hπ, f, hf, hLimit⟩ := hCompact.tendsto_subseq hCesaro
  change StableRow M π ∧ RowMass π = 1 at hπ
  have hOrbit (k : ℕ) :
      NonnegRow (Matrix.vecMul x (P ^ k)) ∧
        RowMass (Matrix.vecMul x (P ^ k)) = 1 := by
    have h := t36_stationary_iterate_stable hq M hM x hx hm k
    exact ⟨h.1.1, h.2⟩
  refine ⟨π, hπ.1, hπ.2, ?_⟩
  funext i
  have hVec :
      Tendsto
        (fun n => (Matrix.vecMul (t36_stationary_cesaro P x (f n)) P) i)
        atTop (𝓝 ((Matrix.vecMul π P) i)) := by
    change Tendsto
      (fun n => ∑ j : Fin m,
        t36_stationary_cesaro P x (f n) j * P j i)
      atTop (𝓝 (∑ j : Fin m, π j * P j i))
    exact tendsto_finsetSum _
      (fun j _ => (hLimit.apply_nhds j).mul_const (P j i))
  have hDiff := hVec.sub (hLimit.apply_nhds i)
  have hZero :=
    (t36_stationary_cesaro_defect_tendsto P x hOrbit i).comp
      hf.tendsto_atTop
  exact sub_eq_zero.mp (tendsto_nhds_unique hDiff hZero)

end Agafonov
