module
public import Agafonov.Algthermo.Energy.TupleProbabilities
public import Agafonov.Algthermo.Energy.ReturnWindowCovariance
@[expose] public section

/-!
# Coarse-cell marginal laws

The coarse cells of §4 of *Partition functions of finite-state energies
and loss of normality* each have the product law of their slots.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators Classical

private theorem coarseSlot_prod_cond {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (j : I) : (∏ i, if i = j then a i else 1) = a j := by
  rw [Finset.prod_eq_single j]
  · exact ite_eq_left rfl
  · intro i _ hi
    exact ite_eq_right hi
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- A specified coordinate of an iid tuple has the original law. -/
theorem tupleProbability_slot {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) {n : ℕ} (j : Fin n) (P : Ω → Prop) :
    tupleProbability p n (fun Y => P (Y j)) = ∑' x, if P x then p.mass x else 0 := by
  classical
  let a : ℝ := ∑' x, if P x then p.mass x else 0
  let f (i : Fin n) (x : Ω) := p.mass x * (if i = j then returnWindowIndicator P x else 1)
  have h0 (i : Fin n) (x : Ω) : 0 ≤ f i x := by
    dsimp only [f]
    apply mul_nonneg (p.nonneg x)
    by_cases hi : i = j
    · rw [ite_eq_left hi]
      unfold returnWindowIndicator
      split_ifs <;> norm_num
    · rw [ite_eq_right hi]
      exact zero_le_one
  have hsum (i : Fin n) : HasSum (f i) (if i = j then a else 1) := by
    by_cases hi : i = j
    · rw [ite_eq_left hi]
      have he (x : Ω) : f i x = if P x then p.mass x else 0 := by
        by_cases h : P x <;> simp [f, hi, returnWindowIndicator, h]
      have hs : Summable (fun x => if P x then p.mass x else 0) := by
        apply p.total.summable.of_nonneg_of_le
        · intro x
          split_ifs <;> first | exact p.nonneg x | exact le_rfl
        · intro x
          split_ifs <;> first | exact p.nonneg x | exact le_rfl
      rw [show f i = fun x => if P x then p.mass x else 0 from funext he]
      exact hs.hasSum
    · simp only [f, ite_eq_right hi, mul_one]
      exact p.total
  have h := returnWindow_product_hasSum n f (fun i => if i = j then a else 1) h0 hsum
  have he (Y : Fin n → Ω) : (∏ i, f i (Y i)) =
      if P (Y j) then plantingTupleWeight p Y else 0 := by
    rw [show (∏ i, f i (Y i)) =
      plantingTupleWeight p Y * returnWindowIndicator P (Y j) by
        simp only [f, plantingTupleWeight, Finset.prod_mul_distrib, coarseSlot_prod_cond]]
    by_cases hY : P (Y j) <;> simp [returnWindowIndicator, hY]
  simpa only [tupleProbability, he, coarseSlot_prod_cond, a] using h.tsum_eq

/-- The probability of a failure in some grid cell is at most the number
of cells times the one-cell failure probability. -/
theorem tupleProbability_anySlot_le {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ) (P : Ω → Prop) :
    tupleProbability p n (fun Y => ∃ j, P (Y j)) ≤
      (n : ℝ) * (∑' x, if P x then p.mass x else 0) := by
  classical
  have h := tupleProbability_union_le p hℓ n (Finset.univ : Finset (Fin n))
    (fun j Y => P (Y j))
  simpa only [Finset.mem_univ, true_and, tupleProbability_slot, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Removing the first slot leaves the product law at the shorter horizon. -/
theorem tupleProbability_tail {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ)
    (P : (Fin n → Ω) → Prop) :
    tupleProbability p (n + 1) (fun X => P (fun i => X i.succ)) = tupleProbability p n P := by
  classical
  let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => Ω)
  let g (Y : Fin n → Ω) := if P Y then plantingTupleWeight p Y else 0
  have hg0 (Y) : 0 ≤ g Y := by
    dsimp only [g]
    split_ifs <;> first | exact plantingTupleWeight_nonneg p Y | exact le_rfl
  have hg : HasSum g (tupleProbability p n P) :=
    (tupleProbability_summable p hℓ n P).hasSum
  have h := returnWindow_product_two_hasSum p.nonneg hg0 p.total hg
  have he (x : Ω × (Fin n → Ω)) :
      p.mass x.1 * g x.2 =
        if P (fun i => (e x) i.succ) then plantingTupleWeight p (e x) else 0 := by
    rcases x with ⟨a, Y⟩
    by_cases hP : P Y <;>
      simp [g, e, Fin.consEquiv, plantingTupleWeight, Fin.prod_univ_succ, hP]
  have hsum : HasSum (fun X : Fin (n + 1) → Ω =>
      if P (fun i => X i.succ) then plantingTupleWeight p X else 0)
      (tupleProbability p n P) := by
    apply e.hasSum_iff.mp
    simpa only [Function.comp_def, ← he, one_mul] using h
  exact hsum.tsum_eq


end Agafonov.Algthermo.Energy
