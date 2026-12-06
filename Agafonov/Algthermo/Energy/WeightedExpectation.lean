module
public import Agafonov.Algthermo.Energy.PlantingExpectation
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
@[expose] public section

/-!
# Planting for countable laws with finite length moment

The countable evaluator supports the planting step of Theorem C.

Item 5 of `docs/closing/Energy-PLAN.md`. The evaluator uses iterated real
sums. A pointwise length bound gives absolute summability at every slot,
including after conditioning on earlier draws.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- A discrete probability law with a summable weighted length. -/
structure PlantingLaw (Ω : Type*) (ℓ : Ω → ℝ) where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : HasSum mass 1
  moment_summable : Summable fun x => mass x * ℓ x

/-- Mean length of one draw. -/
noncomputable def PlantingLaw.meanLength {Ω : Type*} {ℓ : Ω → ℝ} (p : PlantingLaw Ω ℓ) : ℝ :=
  ∑' x, p.mass x * ℓ x

/-- Mixing two laws preserves normalization and summability of weighted length. -/
noncomputable def PlantingLaw.mix {Ω : Type*} {ℓ : Ω → ℝ}
    (Q R : PlantingLaw Ω ℓ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    PlantingLaw Ω ℓ where
  mass x := (1 - η) * Q.mass x + η * R.mass x
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr hη1) (Q.nonneg x))
    (mul_nonneg hη0 (R.nonneg x))
  total := by
    have h := (Q.total.mul_left (1 - η)).add (R.total.mul_left η)
    simpa only [mul_one, sub_add_cancel] using h
  moment_summable := by
    have h := (Q.moment_summable.mul_left (1 - η)).add (R.moment_summable.mul_left η)
    refine h.congr ?_
    intro x
    ring

/-- Independent evaluation by conditioning on the next slot. -/
noncomputable def plantingWeightedExpect {Ω : Type*} {ℓ : Ω → ℝ} :
    List (PlantingLaw Ω ℓ) → (List Ω → ℝ) → ℝ
  | [], F => F []
  | p :: ps, F => ∑' x, p.mass x * plantingWeightedExpect ps (fun xs => F (x :: xs))

/-- The observable is bounded in absolute value by an affine function of
the accumulated length. The constant allows a fixed prefix to be exposed. -/
def PlantingLengthBound {Ω : Type*} (ℓ : Ω → ℝ) (F : List Ω → ℝ) : Prop :=
  ∃ C D : ℝ, ∀ xs, |F xs| ≤ C + D * (xs.map ℓ).sum

private theorem plantingLengthBound_append {Ω : Type*} {ℓ : Ω → ℝ}
    {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (xs : List Ω) :
    PlantingLengthBound ℓ (fun ys => F (xs ++ ys)) := by
  obtain ⟨C, D, h⟩ := hF
  refine ⟨C + D * (xs.map ℓ).sum, D, fun ys => (h (xs ++ ys)).trans_eq ?_⟩
  rw [List.map_append, List.sum_append]
  ring

/-- A fixed head adds a constant to the length bound. -/
theorem plantingLengthBound_cons {Ω : Type*} {ℓ : Ω → ℝ}
    {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (x : Ω) :
    PlantingLengthBound ℓ (fun xs => F (x :: xs)) :=
  plantingLengthBound_append hF [x]

private theorem plantingLengthBound_add_const {Ω : Type*} {ℓ : Ω → ℝ}
    {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (c : ℝ) :
    PlantingLengthBound ℓ (fun xs => F xs + c) := by
  obtain ⟨C, D, h⟩ := hF
  refine ⟨C + |c|, D, fun xs => (abs_add_le _ _).trans ?_⟩
  have hx := h xs
  linarith

private theorem plantingLaw_affine_hasSum {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (A D : ℝ) :
    HasSum (fun x => p.mass x * (A + D * ℓ x)) (A + D * p.meanLength) := by
  have h := (p.total.mul_right A).add (p.moment_summable.hasSum.mul_left D)
  change HasSum (fun x => p.mass x * A + D * (p.mass x * ℓ x))
    (1 * A + D * p.meanLength) at h
  rw [one_mul] at h
  convert h using 1
  funext x
  ring

private theorem plantingLaw_norm_le_affine {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) {g : Ω → ℝ} {A D : ℝ}
    (hg : ∀ x, |g x| ≤ A + D * ℓ x) (x : Ω) :
    ‖p.mass x * g x‖ ≤ p.mass x * (A + D * ℓ x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hg x) (p.nonneg x)

private theorem plantingLaw_norm_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) {g : Ω → ℝ} {A D : ℝ}
    (hg : ∀ x, |g x| ≤ A + D * ℓ x) :
    Summable fun x => ‖p.mass x * g x‖ :=
  (plantingLaw_affine_hasSum p A D).summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (plantingLaw_norm_le_affine p hg)

/-- A length bound controls the evaluator by the sum of the mean lengths. -/
theorem plantingWeightedExpect_abs_le {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F : List Ω → ℝ) {C D : ℝ}
    (hF : ∀ xs, |F xs| ≤ C + D * (xs.map ℓ).sum) :
    |plantingWeightedExpect s F| ≤ C + D * (s.map PlantingLaw.meanLength).sum := by
  induction s generalizing F C with
  | nil =>
      simpa only [plantingWeightedExpect, List.map_nil, List.sum_nil, mul_zero, add_zero]
        using hF []
  | cons p s ih =>
      let A := C + D * (s.map PlantingLaw.meanLength).sum
      let g : Ω → ℝ := fun x => plantingWeightedExpect s (fun xs => F (x :: xs))
      have hg (x : Ω) : |g x| ≤ A + D * ℓ x := by
        have ht := ih (fun xs => F (x :: xs)) (C := C + D * ℓ x) (fun xs => by
          simpa only [List.map_cons, List.sum_cons, mul_add, add_assoc] using hF (x :: xs))
        exact ht.trans_eq (by dsimp [A]; ring)
      have hn := plantingLaw_norm_summable p hg
      have hm := plantingLaw_affine_hasSum p A D
      change |∑' x, p.mass x * g x| ≤ _
      calc
        _ ≤ ∑' x, ‖p.mass x * g x‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
        _ ≤ ∑' x, p.mass x * (A + D * ℓ x) :=
          hn.tsum_le_tsum (plantingLaw_norm_le_affine p hg) hm.summable
        _ = _ := by rw [hm.tsum_eq, List.map_cons, List.sum_cons]; dsimp [A]; ring

/-- Each conditional integrand is absolutely summable. -/
theorem plantingWeightedExpect_integrand_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (s : List (PlantingLaw Ω ℓ)) {F : List Ω → ℝ}
    (hF : PlantingLengthBound ℓ F) :
    Summable fun x => ‖p.mass x * plantingWeightedExpect s (fun xs => F (x :: xs))‖ := by
  obtain ⟨C, D, h⟩ := hF
  apply plantingLaw_norm_summable p (A := C + D * (s.map PlantingLaw.meanLength).sum)
    (D := D)
  intro x
  have ht := plantingWeightedExpect_abs_le s (fun xs => F (x :: xs))
    (C := C + D * ℓ x) (fun xs => by
      simpa only [List.map_cons, List.sum_cons, mul_add, add_assoc] using h (x :: xs))
  exact ht.trans_eq (by ring)

/-- Expectation preserves a pointwise order between length-bounded observables. -/
theorem plantingWeightedExpect_mono {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) {F G : List Ω → ℝ}
    (hF : PlantingLengthBound ℓ F) (hG : PlantingLengthBound ℓ G)
    (h : ∀ xs, F xs ≤ G xs) :
    plantingWeightedExpect s F ≤ plantingWeightedExpect s G := by
  induction s generalizing F G with
  | nil => exact h []
  | cons p s ih =>
      simp only [plantingWeightedExpect]
      exact (plantingWeightedExpect_integrand_summable p s hF).of_norm.tsum_le_tsum
        (fun x => mul_le_mul_of_nonneg_left
          (ih (plantingLengthBound_cons hF x) (plantingLengthBound_cons hG x)
            (fun xs => h (x :: xs))) (p.nonneg x))
        (plantingWeightedExpect_integrand_summable p s hG).of_norm

/-- Adding a constant to the observable adds it to its expectation. -/
theorem plantingWeightedExpect_add_const {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F : List Ω → ℝ)
    (hF : PlantingLengthBound ℓ F) (c : ℝ) :
    plantingWeightedExpect s (fun xs => F xs + c) = plantingWeightedExpect s F + c := by
  induction s generalizing F with
  | nil => rfl
  | cons p s ih =>
      let f : Ω → ℝ := fun x => p.mass x * plantingWeightedExpect s (fun xs => F (x :: xs))
      have hf : Summable f := (plantingWeightedExpect_integrand_summable p s hF).of_norm
      change (∑' x, p.mass x * plantingWeightedExpect s (fun xs => F (x :: xs) + c)) = _
      calc
        _ = ∑' x, (f x + p.mass x * c) := by
          apply tsum_congr
          intro x
          rw [ih (fun xs => F (x :: xs)) (plantingLengthBound_cons hF x), mul_add]
        _ = _ := by
          rw [hf.tsum_add (p.total.summable.mul_right c), tsum_mul_right, p.total.tsum_eq, one_mul]
          rfl

/-- Negating a discrete observable negates its expectation. -/
theorem plantingWeightedExpect_neg {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F : List Ω → ℝ) :
    plantingWeightedExpect s (fun xs => -F xs) = -plantingWeightedExpect s F := by
  induction s generalizing F with
  | nil => rfl
  | cons p s ih => simp only [plantingWeightedExpect, ih, mul_neg, tsum_neg]

/-- Normalization gives the value of a constant observable. -/
theorem plantingWeightedExpect_const {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (c : ℝ) :
    plantingWeightedExpect s (fun _ => c) = c := by
  induction s with
  | nil => rfl
  | cons p s ih =>
      simp only [plantingWeightedExpect, ih, tsum_mul_right, p.total.tsum_eq, one_mul]

/-- The expected accumulated length of iid slots is the slot count
times the one-slot mean. -/
theorem plantingWeightedExpect_sum_length {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ) :
    plantingWeightedExpect (List.replicate n p) (fun xs => (xs.map ℓ).sum) =
      (n : ℝ) * p.meanLength := by
  have hF : PlantingLengthBound ℓ (fun xs => (xs.map ℓ).sum) := by
    refine ⟨0,1,fun xs => ?_⟩
    have hpos : 0 ≤ (xs.map ℓ).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact hℓ x)
    simp only [abs_of_nonneg hpos, one_mul, zero_add, le_refl]
  induction n with
  | zero => simp only [List.replicate_zero, plantingWeightedExpect, List.map_nil,
      List.sum_nil, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [List.replicate_succ, plantingWeightedExpect]
    have h (x : Ω) : plantingWeightedExpect (List.replicate n p)
        (fun xs => ((x :: xs).map ℓ).sum) = (n : ℝ) * p.meanLength + ℓ x := by
      simp only [List.map_cons, List.sum_cons, add_comm (ℓ x)]
      rw [plantingWeightedExpect_add_const _ _ hF, ih]
    simp_rw [h]
    have hs := plantingLaw_affine_hasSum p ((n : ℝ) * p.meanLength) 1
    simp only [one_mul] at hs
    rw [hs.tsum_eq, Nat.cast_succ, add_mul, one_mul]

/-- Conditioning at a cut evaluates the suffix under its own independent laws. -/
theorem plantingWeightedExpect_append {Ω : Type*} {ℓ : Ω → ℝ}
    (s t : List (PlantingLaw Ω ℓ)) (F : List Ω → ℝ) :
    plantingWeightedExpect (s ++ t) F =
      plantingWeightedExpect s (fun xs => plantingWeightedExpect t (fun ys => F (xs ++ ys))) := by
  induction s generalizing F with
  | nil => rfl
  | cons p s ih => simp only [List.cons_append, plantingWeightedExpect, ih]

/-- Expectation commutes with subtraction of two length-bounded observables. -/
theorem plantingWeightedExpect_sub {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F G : List Ω → ℝ)
    (hF : PlantingLengthBound ℓ F) (hG : PlantingLengthBound ℓ G) :
    plantingWeightedExpect s (fun xs => F xs - G xs) =
      plantingWeightedExpect s F - plantingWeightedExpect s G := by
  induction s generalizing F G with
  | nil => rfl
  | cons p s ih =>
      simp only [plantingWeightedExpect]
      calc
        _ = ∑' x : Ω, (p.mass x * plantingWeightedExpect s (fun xs => F (x :: xs)) -
            p.mass x * plantingWeightedExpect s (fun xs => G (x :: xs))) := by
          apply tsum_congr
          intro x
          rw [ih _ _ (plantingLengthBound_cons hF x) (plantingLengthBound_cons hG x), mul_sub]
        _ = _ := (plantingWeightedExpect_integrand_summable p s hF).of_norm.tsum_sub
          (plantingWeightedExpect_integrand_summable p s hG).of_norm

private theorem plantingLengthBound_add {Ω : Type*} {ℓ : Ω → ℝ}
    {F G : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (hG : PlantingLengthBound ℓ G) :
    PlantingLengthBound ℓ (fun xs => F xs + G xs) := by
  obtain ⟨C, D, hf⟩ := hF
  obtain ⟨C', D', hg⟩ := hG
  refine ⟨C + C', D + D', fun xs => ?_⟩
  exact ((abs_add_le _ _).trans (add_le_add (hf xs) (hg xs))).trans_eq (by ring)

/-- Expectations of length-bounded observables add. -/
theorem plantingWeightedExpect_add {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F G : List Ω → ℝ)
    (hF : PlantingLengthBound ℓ F) (hG : PlantingLengthBound ℓ G) :
    plantingWeightedExpect s (fun xs => F xs + G xs) =
      plantingWeightedExpect s F + plantingWeightedExpect s G := by
  have hg : PlantingLengthBound ℓ (fun xs => -G xs) := by
    obtain ⟨C, D, h⟩ := hG
    exact ⟨C, D, fun xs => by simpa only [abs_neg] using h xs⟩
  simpa only [sub_neg_eq_add, plantingWeightedExpect_neg] using
    plantingWeightedExpect_sub s F (fun xs => -G xs) hF hg

/-- A scalar multiple may be pulled outside the tuple expectation. -/
theorem plantingWeightedExpect_const_mul {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F : List Ω → ℝ) (c : ℝ) :
    plantingWeightedExpect s (fun xs => c * F xs) =
      c * plantingWeightedExpect s F := by
  induction s generalizing F with
  | nil => rfl
  | cons p s ih =>
      simp only [plantingWeightedExpect, ih, ← tsum_mul_left, mul_left_comm]

/-- Finite sums of length-bounded observables commute with expectation. -/
theorem plantingWeightedExpect_finsetSum {Ω I : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (T : Finset I) (F : I → List Ω → ℝ)
    (hF : ∀ i, PlantingLengthBound ℓ (F i)) :
    plantingWeightedExpect s (fun xs => ∑ i ∈ T, F i xs) =
      ∑ i ∈ T, plantingWeightedExpect s (F i) := by
  classical
  have hsum (S : Finset I) : PlantingLengthBound ℓ (fun xs => ∑ i ∈ S, F i xs) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | @insert i S hi ih =>
        simpa only [Finset.sum_insert hi] using plantingLengthBound_add (hF i) ih
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, plantingWeightedExpect_const]
  | @insert i S hi ih =>
      simp only [Finset.sum_insert hi, plantingWeightedExpect_add s _ _ (hF i) (hsum S), ih]

/-- Evaluating an independent suffix preserves a linear bound in the
length of the remaining prefix. -/
theorem plantingLengthBound_eval_suffix {Ω : Type*} {ℓ : Ω → ℝ}
    (t : List (PlantingLaw Ω ℓ)) {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) :
    PlantingLengthBound ℓ (fun xs => plantingWeightedExpect t (fun ys => F (xs ++ ys))) := by
  obtain ⟨C, D, h⟩ := hF
  refine ⟨C + D * (t.map PlantingLaw.meanLength).sum, D, fun xs => ?_⟩
  have ht := plantingWeightedExpect_abs_le t (fun ys => F (xs ++ ys))
    (C := C + D * (xs.map ℓ).sum) (fun ys => by
      simpa only [List.map_append, List.sum_append, mul_add, add_assoc] using h (xs ++ ys))
  exact ht.trans_eq (by ring)

/-- A subadditive observable remains subadditive across an independent cut. -/
theorem plantingWeightedExpect_cut {Ω : Type*} {ℓ : Ω → ℝ}
    (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F)
    (hsub : ∀ xs ys, F (xs ++ ys) ≤ F xs + F ys) (s t : List (PlantingLaw Ω ℓ)) :
    plantingWeightedExpect (s ++ t) F ≤ plantingWeightedExpect s F + plantingWeightedExpect t F := by
  rw [plantingWeightedExpect_append,
    ← plantingWeightedExpect_add_const s F hF (plantingWeightedExpect t F)]
  apply plantingWeightedExpect_mono s (plantingLengthBound_eval_suffix t hF)
    (plantingLengthBound_add_const hF (plantingWeightedExpect t F))
  intro xs
  rw [add_comm (F xs), ← plantingWeightedExpect_add_const t F hF (F xs)]
  exact plantingWeightedExpect_mono t (plantingLengthBound_append hF xs)
    (plantingLengthBound_add_const hF (F xs)) (fun ys => (hsub xs ys).trans_eq (add_comm _ _))


end Agafonov.Algthermo.Energy
