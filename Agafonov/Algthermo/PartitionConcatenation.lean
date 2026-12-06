module
public import Agafonov.Algthermo.EnergyPressure
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-!
# Concatenation bounds for word partition functions

The finite-sum inequality in Proposition basic(a) of *Partition functions of
finite-state energies and loss of normality*, §2, before taking any limits.
-/

namespace Agafonov.Algthermo

/-- Reversing the sign of the inverse temperature reverses the product bound.
The two zero-temperature bounds agree. -/
def PartitionProductStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ A : List (Fin b) → ℝ, IsWordEnergy A →
    ∀ (β : ℝ) (n m : ℕ),
      (0 ≤ β → wordPartition A β (n + m) ≤ wordPartition A β n * wordPartition A β m) ∧
      (β ≤ 0 → wordPartition A β n * wordPartition A β m ≤ wordPartition A β (n + m))

open scoped BigOperators

/-- Reindex the fixed-length partition sum by the unique pair of concatenated words,
as in Proposition basic(a) of *Partition functions of finite-state energies and
loss of normality*. -/
private theorem wordPartition_append_sum
    {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ) (n m : ℕ) :
    wordPartition A β (n + m) =
      ∑ p : (Fin n → Fin b) × (Fin m → Fin b),
        (2 : ℝ) ^ (β * A (List.ofFn (Fin.append p.1 p.2))) := by
  classical
  unfold wordPartition
  exact
    (Fintype.sum_equiv (Fin.appendEquiv (α := Fin b) n m)
      (fun p : (Fin n → Fin b) × (Fin m → Fin b) =>
        (2 : ℝ) ^ (β * A (List.ofFn (Fin.append p.1 p.2))))
      (fun w : Fin (n + m) → Fin b =>
        (2 : ℝ) ^ (β * A (List.ofFn w)))
      (by intro p; rfl)).symm

/-- The sum of products over independent words factors into the two partition sums;
this is the finite distributivity step in Proposition basic(a) of
*Partition functions of finite-state energies and loss of normality*. -/
private theorem separatedWordSum_eq
    {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ) (n m : ℕ) :
    (∑ p : (Fin n → Fin b) × (Fin m → Fin b),
      (2 : ℝ) ^ (β * A (List.ofFn p.1)) *
        (2 : ℝ) ^ (β * A (List.ofFn p.2))) =
      wordPartition A β n * wordPartition A β m := by
  classical
  rw [Fintype.sum_prod_type]
  change
    (∑ u : Fin n → Fin b, ∑ v : Fin m → Fin b,
      (2 : ℝ) ^ (β * A (List.ofFn u)) *
        (2 : ℝ) ^ (β * A (List.ofFn v))) =
      (∑ u : Fin n → Fin b, (2 : ℝ) ^ (β * A (List.ofFn u))) *
        (∑ v : Fin m → Fin b, (2 : ℝ) ^ (β * A (List.ofFn v)))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]

/-- Proposition basic(a) of *Partition functions of finite-state energies and loss
of normality*: concatenating words gives the product bounds, with the inequality
reversed at nonpositive inverse temperature. -/
theorem partitionProduct : PartitionProductStatement := by
  classical
  intro b _hb A hA β n m
  constructor
  · intro hβ
    have hpoint (u : Fin n → Fin b) (v : Fin m → Fin b) :
        (2 : ℝ) ^ (β * A (List.ofFn (Fin.append u v))) ≤
          (2 : ℝ) ^ (β * A (List.ofFn u)) *
            (2 : ℝ) ^ (β * A (List.ofFn v)) := by
      have hsub :
          A (List.ofFn (Fin.append u v)) ≤
            A (List.ofFn u) + A (List.ofFn v) := by
        simpa only [List.ofFn_fin_append] using
          hA.2.1 (List.ofFn u) (List.ofFn v)
      have hexp :
          β * A (List.ofFn (Fin.append u v)) ≤
            β * A (List.ofFn u) + β * A (List.ofFn v) := by
        calc
          β * A (List.ofFn (Fin.append u v)) ≤
              β * (A (List.ofFn u) + A (List.ofFn v)) :=
            mul_le_mul_of_nonneg_left hsub hβ
          _ = β * A (List.ofFn u) + β * A (List.ofFn v) := by ring
      calc
        (2 : ℝ) ^ (β * A (List.ofFn (Fin.append u v))) ≤
            (2 : ℝ) ^ (β * A (List.ofFn u) + β * A (List.ofFn v)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (β * A (List.ofFn u)) *
              (2 : ℝ) ^ (β * A (List.ofFn v)) := by
          rw [Real.rpow_add (by norm_num)]
    calc
      wordPartition A β (n + m) =
          ∑ p : (Fin n → Fin b) × (Fin m → Fin b),
            (2 : ℝ) ^ (β * A (List.ofFn (Fin.append p.1 p.2))) :=
        wordPartition_append_sum A β n m
      _ ≤ ∑ p : (Fin n → Fin b) × (Fin m → Fin b),
            (2 : ℝ) ^ (β * A (List.ofFn p.1)) *
              (2 : ℝ) ^ (β * A (List.ofFn p.2)) := by
        apply Finset.sum_le_sum
        intro p _
        exact hpoint p.1 p.2
      _ = wordPartition A β n * wordPartition A β m :=
        separatedWordSum_eq A β n m
  · intro hβ
    have hpoint (u : Fin n → Fin b) (v : Fin m → Fin b) :
        (2 : ℝ) ^ (β * A (List.ofFn u)) *
            (2 : ℝ) ^ (β * A (List.ofFn v)) ≤
          (2 : ℝ) ^ (β * A (List.ofFn (Fin.append u v))) := by
      have hsub :
          A (List.ofFn (Fin.append u v)) ≤
            A (List.ofFn u) + A (List.ofFn v) := by
        simpa only [List.ofFn_fin_append] using
          hA.2.1 (List.ofFn u) (List.ofFn v)
      have hexp :
          β * A (List.ofFn u) + β * A (List.ofFn v) ≤
            β * A (List.ofFn (Fin.append u v)) := by
        calc
          β * A (List.ofFn u) + β * A (List.ofFn v) =
              β * (A (List.ofFn u) + A (List.ofFn v)) := by ring
          _ ≤ β * A (List.ofFn (Fin.append u v)) :=
            mul_le_mul_of_nonpos_left hsub hβ
      calc
        (2 : ℝ) ^ (β * A (List.ofFn u)) *
            (2 : ℝ) ^ (β * A (List.ofFn v)) =
              (2 : ℝ) ^ (β * A (List.ofFn u) +
                β * A (List.ofFn v)) := by
          rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (β * A (List.ofFn (Fin.append u v))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    calc
      wordPartition A β n * wordPartition A β m =
          ∑ p : (Fin n → Fin b) × (Fin m → Fin b),
            (2 : ℝ) ^ (β * A (List.ofFn p.1)) *
              (2 : ℝ) ^ (β * A (List.ofFn p.2)) :=
        (separatedWordSum_eq A β n m).symm
      _ ≤ ∑ p : (Fin n → Fin b) × (Fin m → Fin b),
            (2 : ℝ) ^ (β * A (List.ofFn (Fin.append p.1 p.2))) := by
        apply Finset.sum_le_sum
        intro p _
        exact hpoint p.1 p.2
      _ = wordPartition A β (n + m) :=
        (wordPartition_append_sum A β n m).symm

end Agafonov.Algthermo
