import Agafonov.Algthermo.PastContextRefinement
import Mathlib.Algebra.Order.Ring.Abs

namespace Agafonov.Algthermo

open scoped BigOperators Classical

noncomputable section

/-- The empirical average of a real observable on one context fiber.
An unobserved context is assigned the value zero. -/
def empiricalFiberMean {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) (d : D) : ℝ :=
  (∑ t ∈ I.filter (fun t => c t = d), v t) /
    ((I.filter (fun t => c t = d)).card : ℝ)

/-- The centered observable sums to zero on each complete fiber,
including an empty fiber. -/
theorem empiricalFiberMean_centered {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) (d : D) :
    (∑ t ∈ I.filter (fun t => c t = d),
      (v t - empiricalFiberMean I v c d)) = 0 := by
  let J := I.filter (fun t => c t = d)
  change (∑ t ∈ J, (v t - empiricalFiberMean I v c d)) = 0
  by_cases h : J.card = 0
  · have he : J = ∅ := Finset.card_eq_zero.mp h
    rw [he, Finset.sum_empty]
  · have hn : (J.card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (∑ t ∈ J, v t) -
      (J.card : ℝ) * ((∑ t ∈ J, v t) / (J.card : ℝ)) = 0
    rw [mul_comm (J.card : ℝ), div_mul_cancel₀ _ hn, sub_self]

/-- An empirical conditional mean of a unit-interval observable
again belongs to the unit interval, even on an empty fiber. -/
theorem empiricalFiberMean_unit {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D)
    (hv : ∀ t ∈ I, 0 ≤ v t ∧ v t ≤ 1) (d : D) :
    0 ≤ empiricalFiberMean I v c d ∧
      empiricalFiberMean I v c d ≤ 1 := by
  let J := I.filter (fun t => c t = d)
  change 0 ≤ (∑ t ∈ J, v t) / (J.card : ℝ) ∧
    (∑ t ∈ J, v t) / (J.card : ℝ) ≤ 1
  by_cases h : J.card = 0
  · have he : J = ∅ := Finset.card_eq_zero.mp h
    simp [he]
  · have hn : (0 : ℝ) < J.card :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    refine ⟨div_nonneg ?_ hn.le, (div_le_one hn).mpr ?_⟩
    · exact Finset.sum_nonneg (fun t ht => (hv t (Finset.mem_filter.mp ht).1).1)
    · calc
        (∑ t ∈ J, v t) ≤ ∑ t ∈ J, (1 : ℝ) :=
          Finset.sum_le_sum (fun t ht => (hv t (Finset.mem_filter.mp ht).1).2)
        _ = (J.card : ℝ) := by simp

/-- Multiplication by any context-measurable weight preserves the
zero sum of the centered observable. No finite ambient context
alphabet is needed: only the finitely many observed fibers matter. -/
theorem empiricalCentered_weighted_sum {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) (g : D → ℝ) :
    (∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * g (c t)) = 0 := by
  have hgroup :
      (∑ d ∈ I.image c, ∑ t ∈ I.filter (fun t => c t = d),
        (v t - empiricalFiberMean I v c (c t)) * g (c t)) =
        ∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * g (c t) :=
    Finset.sum_fiberwise_of_maps_to
      (s := I) (t := I.image c)
      (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩) _
  rw [← hgroup]
  apply Finset.sum_eq_zero
  intro d _
  calc
    _ = ∑ t ∈ I.filter (fun t => c t = d),
        (v t - empiricalFiberMean I v c d) * g d := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ = ((∑ t ∈ I.filter (fun t => c t = d),
          (v t - empiricalFiberMean I v c d))) * g d := by
      rw [Finset.sum_mul]
    _ = 0 := by rw [empiricalFiberMean_centered, zero_mul]

/-- Unnormalized empirical conditional variance. Dividing by the
sample cardinality gives the mean square prediction error. -/
def empiricalFiberSquaredError {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) : ℝ :=
  ∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) ^ 2

theorem empiricalFiberSquaredError_nonneg {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) :
    0 ≤ empiricalFiberSquaredError I v c :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Finite conditional expectation satisfies the exact least-squares
identity, by cancellation of its cross term. -/
theorem empiricalFiberSquaredError_decomposition {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) (g : D → ℝ) :
    (∑ t ∈ I, (v t - g (c t)) ^ 2) =
      empiricalFiberSquaredError I v c +
        ∑ t ∈ I, (empiricalFiberMean I v c (c t) - g (c t)) ^ 2 := by
  let m := empiricalFiberMean I v c
  have hcross :
      (∑ t ∈ I, (v t - m (c t)) * (m (c t) - g (c t))) = 0 :=
    empiricalCentered_weighted_sum I v c (fun d => m d - g d)
  change (∑ t ∈ I, (v t - g (c t)) ^ 2) =
    (∑ t ∈ I, (v t - m (c t)) ^ 2) +
      ∑ t ∈ I, (m (c t) - g (c t)) ^ 2
  calc
    _ = ∑ t ∈ I,
        ((v t - m (c t)) ^ 2 + (m (c t) - g (c t)) ^ 2 +
          2 * ((v t - m (c t)) * (m (c t) - g (c t)))) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hcross, mul_zero, add_zero]

/-- Conditional means minimize the squared error among predictors
measurable with respect to the same finite observation. -/
theorem empiricalFiberSquaredError_le_predictor {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) (g : D → ℝ) :
    empiricalFiberSquaredError I v c ≤
      ∑ t ∈ I, (v t - g (c t)) ^ 2 := by
  rw [empiricalFiberSquaredError_decomposition I v c g]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The variance drop under a refinement is exactly the squared
distance between the two conditional means. The factor relation
only needs to hold on the finite sample. -/
theorem empiricalFiberSquaredError_refinement {C D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D) (f : D → C)
    (hf : ∀ t ∈ I, f (d t) = c t) :
    empiricalFiberSquaredError I v c =
      empiricalFiberSquaredError I v d +
        ∑ t ∈ I, (empiricalFiberMean I v d (d t) -
          empiricalFiberMean I v c (c t)) ^ 2 := by
  let g := fun a => empiricalFiberMean I v c (f a)
  calc
    empiricalFiberSquaredError I v c =
        ∑ t ∈ I, (v t - g (d t)) ^ 2 := by
      unfold empiricalFiberSquaredError
      apply Finset.sum_congr rfl
      intro t ht
      change (v t - empiricalFiberMean I v c (c t)) ^ 2 =
        (v t - empiricalFiberMean I v c (f (d t))) ^ 2
      rw [hf t ht]
    _ = empiricalFiberSquaredError I v d +
        ∑ t ∈ I, (empiricalFiberMean I v d (d t) - g (d t)) ^ 2 :=
      empiricalFiberSquaredError_decomposition I v d g
    _ = _ := by
      apply congrArg (fun a : ℝ => empiricalFiberSquaredError I v d + a)
      apply Finset.sum_congr rfl
      intro t ht
      change (empiricalFiberMean I v d (d t) -
        empiricalFiberMean I v c (f (d t))) ^ 2 = _
      rw [hf t ht]

/-- Refinement can only decrease the empirical squared error. -/
theorem empiricalFiberSquaredError_refinement_le {C D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D) (f : D → C)
    (hf : ∀ t ∈ I, f (d t) = c t) :
    empiricalFiberSquaredError I v d ≤ empiricalFiberSquaredError I v c := by
  rw [empiricalFiberSquaredError_refinement I v c d f hf]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The centered observable's correlation with itself before
centering equals its empirical conditional squared error. -/
theorem empiricalCentered_self_correlation {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → D) :
    (∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * v t) =
      empiricalFiberSquaredError I v c := by
  let m := empiricalFiberMean I v c
  have hzero : (∑ t ∈ I, (v t - m (c t)) * m (c t)) = 0 :=
    empiricalCentered_weighted_sum I v c m
  change (∑ t ∈ I, (v t - m (c t)) * v t) =
    ∑ t ∈ I, (v t - m (c t)) ^ 2
  calc
    _ = ∑ t ∈ I, ((v t - m (c t)) ^ 2 + (v t - m (c t)) * m (c t)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hzero, add_zero]

/-- For a binary observable the total squared error is bounded
by one quarter of the sample size. -/
theorem empiricalFiberSquaredError_binary_le {D : Type*} (I : Finset ℕ)
    (P : ℕ → Prop) (c : ℕ → D) :
    empiricalFiberSquaredError I (fun t => if P t then 1 else 0) c ≤
      (I.card : ℝ) / 4 := by
  calc
    _ ≤ ∑ t ∈ I, ((if P t then (1 : ℝ) else 0) - 1 / 2) ^ 2 :=
      empiricalFiberSquaredError_le_predictor I _ c (fun _ => 1 / 2)
    _ = ∑ _t ∈ I, (1 / 4 : ℝ) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : P t
      · norm_num [ht]
      · norm_num [ht]
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

private theorem unit_sub_square_le_one {a b : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (a - b) ^ 2 ≤ 1 := by
  have hlo : -1 ≤ a - b := by
    calc
      -1 = (0 : ℝ) - 1 := by ring
      _ ≤ a - b := sub_le_sub ha.1 hb.2
  have hhi : a - b ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) - 0 := sub_le_sub ha.2 hb.1
      _ = 1 := sub_zero _
  have hab : |a - b| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
  have H : |a - b| ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hab
  simpa only [sq_abs, one_pow] using H

/-- Replacing the observation by another observation in the same
alphabet costs at most the number of disagreement positions.
This is the unnormalized one-sided variance perturbation bound. -/
theorem empiricalFiberSquaredError_perturbation_le {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c d : ℕ → D)
    (hv : ∀ t ∈ I, 0 ≤ v t ∧ v t ≤ 1) :
    empiricalFiberSquaredError I v c ≤
      empiricalFiberSquaredError I v d +
        ((I.filter (fun t => c t ≠ d t)).card : ℝ) := by
  let m := empiricalFiberMean I v d
  have hpoint (t : ℕ) (ht : t ∈ I) :
      (v t - m (c t)) ^ 2 ≤
        (v t - m (d t)) ^ 2 + if c t ≠ d t then 1 else 0 := by
    by_cases he : c t = d t
    · simp [he]
    · rw [if_pos he]
      calc
        _ ≤ 1 := unit_sub_square_le_one (hv t ht)
          (empiricalFiberMean_unit I v d hv (c t))
        _ = 0 + 1 := (zero_add (1 : ℝ)).symm
        _ ≤ _ := add_le_add (sq_nonneg _) le_rfl
  have hcount :
      (∑ t ∈ I, (if c t ≠ d t then (1 : ℝ) else 0)) =
        ((I.filter (fun t => c t ≠ d t)).card : ℝ) := by
    calc
      _ = ∑ _t ∈ I.filter (fun t => c t ≠ d t), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp
  calc
    empiricalFiberSquaredError I v c ≤
        ∑ t ∈ I, (v t - m (c t)) ^ 2 :=
      empiricalFiberSquaredError_le_predictor I v c m
    _ ≤ ∑ t ∈ I, ((v t - m (d t)) ^ 2 +
        if c t ≠ d t then 1 else 0) :=
      Finset.sum_le_sum hpoint
    _ = _ := by
      change (∑ t ∈ I, ((v t - m (d t)) ^ 2 +
        if c t ≠ d t then 1 else 0)) =
        (∑ t ∈ I, (v t - m (d t)) ^ 2) +
          ((I.filter (fun t => c t ≠ d t)).card : ℝ)
      rw [Finset.sum_add_distrib, hcount]

/-- Symmetric exceptional-set perturbation for the conditional
variance, with the exact coefficient one. -/
theorem empiricalFiberSquaredError_perturbation {D : Type*} (I : Finset ℕ)
    (v : ℕ → ℝ) (c d : ℕ → D)
    (hv : ∀ t ∈ I, 0 ≤ v t ∧ v t ≤ 1) :
    |empiricalFiberSquaredError I v c - empiricalFiberSquaredError I v d| ≤
      ((I.filter (fun t => c t ≠ d t)).card : ℝ) := by
  let E := ((I.filter (fun t => c t ≠ d t)).card : ℝ)
  have hcd := empiricalFiberSquaredError_perturbation_le I v c d hv
  have hdc := empiricalFiberSquaredError_perturbation_le I v d c hv
  have hset : I.filter (fun t => d t ≠ c t) =
      I.filter (fun t => c t ≠ d t) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, hn⟩
      exact ⟨ht, fun he => hn he.symm⟩
    · rintro ⟨ht, hn⟩
      exact ⟨ht, fun he => hn he.symm⟩
  rw [hset] at hdc
  have hupper : empiricalFiberSquaredError I v c -
      empiricalFiberSquaredError I v d ≤ E := by
    calc
      _ ≤ (empiricalFiberSquaredError I v d + E) -
          empiricalFiberSquaredError I v d :=
        sub_le_sub_right hcd _
      _ = E := by ring
  have hlower : empiricalFiberSquaredError I v d -
      empiricalFiberSquaredError I v c ≤ E := by
    calc
      _ ≤ (empiricalFiberSquaredError I v c + E) -
          empiricalFiberSquaredError I v c :=
        sub_le_sub_right hdc _
      _ = E := by ring
  exact abs_le.mpr ⟨by simpa only [neg_sub] using neg_le_neg hlower, hupper⟩

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.empiricalFiberMean_centered
#print axioms Agafonov.Algthermo.empiricalFiberMean_unit
#print axioms Agafonov.Algthermo.empiricalCentered_weighted_sum
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_nonneg
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_decomposition
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_le_predictor
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_refinement
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_refinement_le
#print axioms Agafonov.Algthermo.empiricalCentered_self_correlation
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_binary_le
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_perturbation_le
#print axioms Agafonov.Algthermo.empiricalFiberSquaredError_perturbation
