module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Expected energy under iid planting

The block perturbation for §4 of *Partition functions of finite-state energies
and loss of normality*.
Keep the length of the open baseline stretch in the induction. A baseline
choice extends it. A planted choice closes the stretch, contributes its
single-block mean, and starts the next stretch.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- The planting estimate from subadditivity across cuts and affinity in one
slot. The estimate holds with an arbitrary initial stretch of baseline slots. -/
theorem plantingExpectation_with_initial_stretch {P : Type*}
    (E : List P → ℝ) (Q R ν : P) (η K a z : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hcut : ∀ s t : List P, E (s ++ t) ≤ E s + E t)
    (hmix : ∀ s t : List P, E (s ++ ν :: t) =
      (1 - η) * E (s ++ Q :: t) + η * E (s ++ R :: t))
    (hbase : ∀ k : ℕ, E (List.replicate k Q) ≤ K + (k : ℝ) * a)
    (hplant : E [R] ≤ z) (n k : ℕ) :
    E (List.replicate k Q ++ List.replicate n ν) ≤
      K + (k : ℝ) * a + (n : ℝ) * ((1 - η) * a + η * (K + z)) := by
  let d := (1 - η) * a + η * (K + z)
  change E (List.replicate k Q ++ List.replicate n ν) ≤ K + (k : ℝ) * a + (n : ℝ) * d
  induction n generalizing k with
  | zero =>
      simpa only [List.replicate_zero, List.append_nil, Nat.cast_zero, zero_mul, add_zero]
        using hbase k
  | succ n ih =>
      have hQ : E (List.replicate k Q ++ Q :: List.replicate n ν) ≤
          K + ((k + 1 : ℕ) : ℝ) * a + (n : ℝ) * d := by
        have h := ih (k + 1)
        rw [List.replicate_succ', List.append_assoc] at h
        exact h
      have hrestart : E (List.replicate n ν) ≤ K + (n : ℝ) * d := by
        simpa only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_mul, add_zero]
          using ih 0
      have hR : E (List.replicate k Q ++ R :: List.replicate n ν) ≤
          K + (k : ℝ) * a + z + (K + (n : ℝ) * d) := by
        calc
          _ ≤ E (List.replicate k Q) + E (R :: List.replicate n ν) :=
            hcut (List.replicate k Q) _
          _ ≤ E (List.replicate k Q) + (E [R] + E (List.replicate n ν)) :=
            add_le_add_right (hcut [R] (List.replicate n ν)) _
          _ ≤ _ := by linarith [hbase k]
      rw [List.replicate_succ, hmix]
      calc
        _ ≤ (1 - η) * (K + ((k + 1 : ℕ) : ℝ) * a + (n : ℝ) * d) +
            η * (K + (k : ℝ) * a + z + (K + (n : ℝ) * d)) :=
          add_le_add (mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hη1))
            (mul_le_mul_of_nonneg_left hR hη0)
        _ = _ := by simp only [Nat.cast_succ]; dsimp [d]; ring

/-- The planting estimate with no initial baseline slots. -/
theorem plantingExpectation_le {P : Type*}
    (E : List P → ℝ) (Q R ν : P) (η K a z : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hcut : ∀ s t : List P, E (s ++ t) ≤ E s + E t)
    (hmix : ∀ s t : List P, E (s ++ ν :: t) =
      (1 - η) * E (s ++ Q :: t) + η * E (s ++ R :: t))
    (hbase : ∀ k : ℕ, E (List.replicate k Q) ≤ K + (k : ℝ) * a)
    (hplant : E [R] ≤ z) (n : ℕ) :
    E (List.replicate n ν) ≤ K + (n : ℝ) * ((1 - η) * a + η * (K + z)) := by
  simpa only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_mul, add_zero] using
    plantingExpectation_with_initial_stretch E Q R ν η K a z hη0 hη1 hcut hmix hbase hplant n 0

end Agafonov.Algthermo.Energy
