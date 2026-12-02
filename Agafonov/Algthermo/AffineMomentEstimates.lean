import Agafonov.Algthermo.EmpiricalFiberVariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

namespace Agafonov.Algthermo

open scoped BigOperators Classical

noncomputable section

/-- The sum of consecutive drops in a finite sequence telescopes. -/
private theorem consecutiveDrop_sum (V : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (V j - V (j + 1))) = V 0 - V m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Some adjacent drop is no greater than the total drop divided
by the number of transitions. -/
theorem exists_adjacent_variance_drop (V : ℕ → ℝ) (m : ℕ)
    (hm : 0 < m) (ε : ℝ) (hV : V 0 - V m ≤ (m : ℝ) * ε) :
    ∃ j < m, V j - V (j + 1) ≤ ε := by
  by_cases h : ∃ j < m, V j - V (j + 1) ≤ ε
  · exact h
  · exfalso
    have hstrict : ∀ j ∈ Finset.range m, ε < V j - V (j + 1) := by
      intro j hj
      exact lt_of_not_ge (fun hle => h ⟨j, Finset.mem_range.mp hj, hle⟩)
    have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
    have hs : (∑ _j ∈ Finset.range m, ε) <
        ∑ j ∈ Finset.range m, (V j - V (j + 1)) :=
      Finset.sum_lt_sum_of_nonempty hne hstrict
    rw [consecutiveDrop_sum] at hs
    have hsum : (∑ _j ∈ Finset.range m, ε) = (m : ℝ) * ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum] at hs
    exact (not_lt_of_ge hV) hs

/-- A chain of binary empirical variances has an adjacent drop of
at most one quarter of the sample size divided by the chain length. -/
theorem exists_empiricalVariance_drop {D : Type*} (I : Finset ℕ)
    (P : ℕ → Prop) (c : ℕ → ℕ → D) (m : ℕ) (hm : 0 < m) :
    ∃ j < m,
      empiricalFiberSquaredError I (fun t => if P t then 1 else 0) (c j) -
        empiricalFiberSquaredError I (fun t => if P t then 1 else 0) (c (j + 1)) ≤
        (I.card : ℝ) / (4 * (m : ℝ)) := by
  let v : ℕ → ℝ := fun t => if P t then 1 else 0
  let V : ℕ → ℝ := fun j => empiricalFiberSquaredError I v (c j)
  have htop : V 0 ≤ (I.card : ℝ) / 4 :=
    empiricalFiberSquaredError_binary_le I P (c 0)
  have hbot : 0 ≤ V m := empiricalFiberSquaredError_nonneg I v (c m)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hcost : (I.card : ℝ) / 4 =
      (m : ℝ) * ((I.card : ℝ) / (4 * (m : ℝ))) := by
    field_simp [hmR]
  have hV : V 0 - V m ≤ (m : ℝ) * ((I.card : ℝ) / (4 * (m : ℝ))) := by
    calc
      V 0 - V m ≤ V 0 := sub_le_self _ hbot
      _ ≤ (I.card : ℝ) / 4 := htop
      _ = _ := hcost
  exact exists_adjacent_variance_drop V m hm _ hV

/-- A centered unit-interval observable is bounded in absolute value
by one, with no assumption on the size of its context fibers. -/
theorem empiricalCentered_abs_le {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D)
    (hv : ∀ t ∈ I, 0 ≤ v t ∧ v t ≤ 1) (t : ℕ) (ht : t ∈ I) :
    |v t - empiricalFiberMean I v c (c t)| ≤ 1 := by
  have hmean := empiricalFiberMean_unit I v c hv (c t)
  apply abs_le.mpr
  constructor
  · calc
      -1 = (0 : ℝ) - 1 := by ring
      _ ≤ _ := sub_le_sub (hv t ht).1 hmean.2
  · calc
      _ ≤ (1 : ℝ) - 0 := sub_le_sub (hv t ht).2 hmean.1
      _ = _ := sub_zero _

/-- A weighted mean of the difference of two conditional means is
controlled by the squared-error drop. This is the Cauchy-Schwarz
term of the finite affine-moment estimate. -/
theorem empiricalMean_refinement_test_bound {C D : Type*}
    (I : Finset ℕ) (v : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D)
    (f : D → C) (hf : ∀ t ∈ I, f (d t) = c t)
    (u : ℕ → ℝ) (hu : ∀ t ∈ I, |u t| ≤ 1) :
    |∑ t ∈ I,
      (empiricalFiberMean I v d (d t) - empiricalFiberMean I v c (c t)) * u t| ≤
      Real.sqrt ((I.card : ℝ) *
        (empiricalFiberSquaredError I v c - empiricalFiberSquaredError I v d)) := by
  let a : ℕ → ℝ := fun t =>
    empiricalFiberMean I v d (d t) - empiricalFiberMean I v c (c t)
  have hdrop : empiricalFiberSquaredError I v c -
      empiricalFiberSquaredError I v d = ∑ t ∈ I, (a t) ^ 2 := by
    rw [empiricalFiberSquaredError_refinement I v c d f hf, add_sub_cancel_left]
  have hcard : (∑ t ∈ I, (u t) ^ 2) ≤ (I.card : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ I, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        have h := (sq_le_sq₀ (abs_nonneg (u t)) zero_le_one).mpr (hu t ht)
        simpa only [sq_abs, one_pow] using h
      _ = _ := by simp
  change |∑ t ∈ I, a t * u t| ≤ Real.sqrt _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, hdrop]
  calc
    _ ≤ (∑ t ∈ I, (a t) ^ 2) * ∑ t ∈ I, (u t) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq I a u
    _ ≤ (∑ t ∈ I, (a t) ^ 2) * (I.card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := mul_comm _ _

/-- A coarse centered test with weights measurable in the refined
context, up to an exceptional set, has a controlled sum.
Each exceptional position costs at most one when the weight changes
by at most one. The variance term is exact before taking its square root. -/
theorem empiricalCentered_refinement_test_bound {C D : Type*}
    (I : Finset ℕ) (v : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D)
    (f : D → C) (hf : ∀ t ∈ I, f (d t) = c t)
    (hv : ∀ t ∈ I, 0 ≤ v t ∧ v t ≤ 1)
    (u : ℕ → ℝ) (g : D → ℝ) (E : Finset ℕ) (hE : E ⊆ I)
    (hu : ∀ t ∈ I, |u t| ≤ 1)
    (hclose : ∀ t ∈ I, |u t - g (d t)| ≤ if t ∈ E then 1 else 0) :
    |∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * u t| ≤
      (E.card : ℝ) + Real.sqrt ((I.card : ℝ) *
        (empiricalFiberSquaredError I v c - empiricalFiberSquaredError I v d)) := by
  let a := fun t => v t - empiricalFiberMean I v d (d t)
  let b := fun t => empiricalFiberMean I v d (d t) - empiricalFiberMean I v c (c t)
  have hzero : (∑ t ∈ I, a t * g (d t)) = 0 :=
    empiricalCentered_weighted_sum I v d g
  have hsplit :
      (∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * u t) =
        (∑ t ∈ I, a t * (u t - g (d t))) + (∑ t ∈ I, b t * u t) := by
    calc
      _ = ∑ t ∈ I, ((a t * (u t - g (d t)) + b t * u t) +
          a t * g (d t)) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [a, b]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero, add_zero]
  have hset : I.filter (fun t => t ∈ E) = E := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  have hcount : (∑ t ∈ I, if t ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
    calc
      _ = ∑ _t ∈ I.filter (fun t => t ∈ E), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [hset]; simp
  have herr : |∑ t ∈ I, a t * (u t - g (d t))| ≤ (E.card : ℝ) := by
    calc
      _ ≤ ∑ t ∈ I, |a t * (u t - g (d t))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ I, if t ∈ E then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        rw [abs_mul]
        calc
          _ ≤ 1 * |u t - g (d t)| :=
            mul_le_mul_of_nonneg_right (empiricalCentered_abs_le I v d hv t ht)
              (abs_nonneg _)
          _ = |u t - g (d t)| := one_mul _
          _ ≤ _ := hclose t ht
      _ = _ := hcount
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add herr
    (empiricalMean_refinement_test_bound I v c d f hf u hu))

/-- Restricting a sample to a union of complete context fibers does
not change the conditional mean on a retained fiber. -/
theorem empiricalFiberMean_filter_context {D : Type*}
    (I : Finset ℕ) (v : ℕ → ℝ) (c : ℕ → D) (P : D → Prop)
    (a : D) (ha : P a) :
    empiricalFiberMean (I.filter (fun t => P (c t))) v c a =
      empiricalFiberMean I v c a := by
  have hset : (I.filter (fun t => P (c t))).filter (fun t => c t = a) =
      I.filter (fun t => c t = a) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht, _⟩, he⟩
      exact ⟨ht, he⟩
    · rintro ⟨ht, he⟩
      exact ⟨⟨ht, he.symm ▸ ha⟩, he⟩
  unfold empiricalFiberMean
  rw [hset]

/-- A correlation summed over complete context fibers equals
the squared prediction error of the restricted sample. -/
theorem empiricalCentered_correlation_filter_context {D : Type*}
    (I : Finset ℕ) (v : ℕ → ℝ) (c : ℕ → D) (P : D → Prop) :
    (∑ t ∈ I.filter (fun t => P (c t)),
      (v t - empiricalFiberMean I v c (c t)) * v t) =
      empiricalFiberSquaredError (I.filter (fun t => P (c t))) v c := by
  let J := I.filter (fun t => P (c t))
  change (∑ t ∈ J, (v t - empiricalFiberMean I v c (c t)) * v t) = _
  calc
    _ = ∑ t ∈ J, (v t - empiricalFiberMean J v c (c t)) * v t := by
      apply Finset.sum_congr rfl
      intro t ht
      have hp : P (c t) := (Finset.mem_filter.mp ht).2
      rw [empiricalFiberMean_filter_context I v c P (c t) hp]
    _ = _ := empiricalCentered_self_correlation J v c

/-- For a binary observable, discarding a union of complete early
context fibers costs at most one quarter of the discarded sample size.
In particular the remaining correlation is at least the full variance
minus this cost. -/
theorem empiricalCentered_late_correlation {D : Type*}
    (I : Finset ℕ) (Q : ℕ → Prop) (c : ℕ → D) (P : D → Prop) :
    empiricalFiberSquaredError I (fun t => if Q t then 1 else 0) c -
      ((I.filter (fun t => P (c t))).card : ℝ) / 4 ≤
    ∑ t ∈ I.filter (fun t => ¬ P (c t)),
      ((if Q t then (1 : ℝ) else 0) -
        empiricalFiberMean I (fun s => if Q s then 1 else 0) c (c t)) *
          (if Q t then 1 else 0) := by
  let v : ℕ → ℝ := fun t => if Q t then 1 else 0
  let a : ℕ → ℝ := fun t => (v t - empiricalFiberMean I v c (c t)) * v t
  let J := I.filter (fun t => P (c t))
  let K := I.filter (fun t => ¬ P (c t))
  have hsplit : (∑ t ∈ J, a t) + ∑ t ∈ K, a t = ∑ t ∈ I, a t := by
    change (∑ t ∈ I.filter (fun t => P (c t)), a t) +
      (∑ t ∈ I.filter (fun t => ¬ P (c t)), a t) = _
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : P (c t) <;> simp [ht]
  have hearly : (∑ t ∈ J, a t) ≤ (J.card : ℝ) / 4 := by
    calc
      _ = empiricalFiberSquaredError J v c :=
        empiricalCentered_correlation_filter_context I v c P
      _ ≤ _ := empiricalFiberSquaredError_binary_le J Q c
  have htotal : (∑ t ∈ I, a t) = empiricalFiberSquaredError I v c :=
    empiricalCentered_self_correlation I v c
  change empiricalFiberSquaredError I v c - (J.card : ℝ) / 4 ≤ ∑ t ∈ K, a t
  calc
    _ ≤ empiricalFiberSquaredError I v c - ∑ t ∈ J, a t :=
      sub_le_sub_left hearly _
    _ = _ := by rw [← htotal, ← hsplit, add_sub_cancel_left]

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.exists_adjacent_variance_drop
#print axioms Agafonov.Algthermo.exists_empiricalVariance_drop
#print axioms Agafonov.Algthermo.empiricalCentered_abs_le
#print axioms Agafonov.Algthermo.empiricalMean_refinement_test_bound
#print axioms Agafonov.Algthermo.empiricalCentered_refinement_test_bound
#print axioms Agafonov.Algthermo.empiricalFiberMean_filter_context
#print axioms Agafonov.Algthermo.empiricalCentered_correlation_filter_context
#print axioms Agafonov.Algthermo.empiricalCentered_late_correlation
