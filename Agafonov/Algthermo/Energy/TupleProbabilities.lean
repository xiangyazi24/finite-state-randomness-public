module
public import Agafonov.Algthermo.Energy.WeightedTupleExpectation
@[expose] public section

/-!
# Probabilities on finite horizons of return blocks

The rate and counting arguments in §4 of *Partition functions of finite-state
energies and loss of normality* use finite tuples of iid blocks. Events on
these tuples have the corresponding sums of the product weights.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators Classical

/-- Product-law probability of an event on a finite tuple. -/
noncomputable def tupleProbability {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (n : ℕ) (P : (Fin n → Ω) → Prop) : ℝ :=
  ∑' y, if P y then plantingTupleWeight p y else 0

/-- Restricting a normalized product weight to an event is summable. -/
theorem tupleProbability_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (n : ℕ) (P : (Fin n → Ω) → Prop) :
    Summable (fun y => if P y then plantingTupleWeight p y else 0) := by
  apply (plantingIIDTupleLaw p hℓ n).total.summable.of_nonneg_of_le
  · intro y
    split_ifs <;> first | exact plantingTupleWeight_nonneg p y | exact le_rfl
  · intro y
    change (if P y then plantingTupleWeight p y else 0) ≤ plantingTupleWeight p y
    split_ifs <;> first | exact plantingTupleWeight_nonneg p y | exact le_rfl

/-- Inclusion of predicates implies an inequality for their probabilities. -/
theorem tupleProbability_mono {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ)
    {P Q : (Fin n → Ω) → Prop} (h : ∀ y, P y → Q y) :
    tupleProbability p n P ≤ tupleProbability p n Q := by
  apply (tupleProbability_summable p hℓ n P).tsum_le_tsum _
    (tupleProbability_summable p hℓ n Q)
  intro y
  by_cases hP : P y
  · rw [ite_eq_left hP, ite_eq_left (h y hP)]
  · rw [ite_eq_right hP]
    split_ifs <;> first | exact plantingTupleWeight_nonneg p y | exact le_rfl

/-- An event and its complement split the full probability. -/
theorem tupleProbability_complement {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (n : ℕ) (P : (Fin n → Ω) → Prop) :
    tupleProbability p n (fun y => ¬P y) = 1 - tupleProbability p n P := by
  apply eq_sub_of_add_eq
  unfold tupleProbability
  rw [← (tupleProbability_summable p hℓ n (fun y => ¬P y)).tsum_add
    (tupleProbability_summable p hℓ n P)]
  calc
    _ = ∑' y : Fin n → Ω, plantingTupleWeight p y := by
      apply tsum_congr
      intro y
      by_cases hy : P y <;> simp [hy]
    _ = 1 := (plantingIIDTupleLaw p hℓ n).total.tsum_eq

/-- A finite union has probability at most the sum of the
probabilities of its member events. -/
theorem tupleProbability_union_le {Ω I : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (n : ℕ) (S : Finset I) (P : I → (Fin n → Ω) → Prop) :
    tupleProbability p n (fun y => ∃ i ∈ S, P i y) ≤
      ∑ i ∈ S, tupleProbability p n (P i) := by
  unfold tupleProbability
  rw [← Summable.tsum_finsetSum (fun i _ => tupleProbability_summable p hℓ n (P i))]
  apply (tupleProbability_summable p hℓ n (fun y => ∃ i ∈ S, P i y)).tsum_le_tsum _
    ((hasSum_sum (s := S) (fun i _ => (tupleProbability_summable p hℓ n (P i)).hasSum)).summable)
  intro y
  have h0 (i : I) : 0 ≤ (if P i y then plantingTupleWeight p y else 0) := by
    split_ifs <;> first | exact plantingTupleWeight_nonneg p y | exact le_rfl
  split_ifs with h
  · obtain ⟨i, hi, hiy⟩ := h
    simpa only [ite_eq_left hiy] using Finset.single_le_sum (fun j _ => h0 j) hi
  · exact Finset.sum_nonneg (fun i _ => h0 i)

end Agafonov.Algthermo.Energy
