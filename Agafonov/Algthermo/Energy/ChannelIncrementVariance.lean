module
public import Agafonov.Algthermo.Energy.WeightedTupleExpectation
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Variance of independent-block channel increments

The channel-rate argument in item 3 of the energy closing plan centers each
increment at the cluster before reading its block. Conditioning on the first
block leaves a centered walk starting in the updated cluster. The mixed
term of the second moment vanishes.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- The accumulated increments, updating the state after each sampled block. -/
noncomputable def channelIncrementSum {I Ω : Type*} (step : I → Ω → I) (X : I → Ω → ℝ) :
    List Ω → I → ℝ
  | [], _ => 0
  | x :: xs, s => X s x + channelIncrementSum step X xs (step s x)

private theorem channelIncrementSum_shift_hasSum {A : Type*} {w f : A → ℝ}
    (hw : HasSum w 1) (hf : HasSum (fun x => w x * f x) 0) (c : ℝ) :
    HasSum (fun x => w x * (c + f x)) c := by
  have he : (fun x => w x * (c + f x)) = fun x => w x * c + w x * f x := by
    funext x
    exact mul_add _ _ _
  rw [he]
  simpa only [one_mul, add_zero] using (hw.mul_right c).add hf

private theorem channelIncrementSum_shift_sq_hasSum {A : Type*} {w f : A → ℝ} {m : ℝ}
    (hw : HasSum w 1) (hf : HasSum (fun x => w x * f x) 0)
    (hf2 : HasSum (fun x => w x * (f x) ^ 2) m) (c : ℝ) :
    HasSum (fun x => w x * (c + f x) ^ 2) (c ^ 2 + m) := by
  have he : (fun x => w x * (c + f x) ^ 2) =
      fun x => (w x * c ^ 2 + (2 * c) * (w x * f x)) + w x * (f x) ^ 2 := by
    funext x
    ring
  rw [he]
  simpa only [one_mul, mul_zero, add_zero] using
    ((hw.mul_right (c ^ 2)).add (hf.mul_left (2 * c))).add hf2

private theorem channelIncrementSum_first_summable {A : Type*} {w f : A → ℝ}
    (hw : Summable w) (hw0 : ∀ x, 0 ≤ w x)
    (hf2 : Summable (fun x => w x * (f x) ^ 2)) :
    Summable (fun x => w x * f x) := by
  apply (hw.add hf2).of_norm_bounded
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
  calc
    _ ≤ w x * (1 + (f x) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (hw0 x)
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (f x + (1 / 2 : ℝ))]
      · nlinarith [sq_nonneg (f x - (1 / 2 : ℝ))]
    _ = _ := by ring

/-- Independent blocks and a centered increment law at every starting
state give a centered path sum with second moment at most `n * V`. The
state space can be arbitrary when the one-step bound is uniform. -/
theorem channelIncrementSum_iid_moments {I Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (step : I → Ω → I) (X : I → Ω → ℝ) (V : ℝ)
    (hmean : ∀ s, HasSum (fun x => p.mass x * X s x) 0)
    (hsecond : ∀ s, Summable (fun x => p.mass x * (X s x) ^ 2))
    (hbound : ∀ s, (∑' x, p.mass x * (X s x) ^ 2) ≤ V)
    (n : ℕ) (s : I) :
    HasSum (fun y : Fin n → Ω =>
      plantingTupleWeight p y * channelIncrementSum step X (List.ofFn y) s) 0 ∧
    Summable (fun y : Fin n → Ω =>
      plantingTupleWeight p y * (channelIncrementSum step X (List.ofFn y) s) ^ 2) ∧
    (∑' y : Fin n → Ω,
      plantingTupleWeight p y * (channelIncrementSum step X (List.ofFn y) s) ^ 2) ≤ (n : ℝ) * V := by
  classical
  induction n generalizing s with
  | zero =>
      simp [List.ofFn_zero, channelIncrementSum]
  | succ n ih =>
      let w := fun y : Fin n → Ω => plantingTupleWeight p y
      let f := fun x (y : Fin n → Ω) => channelIncrementSum step X (List.ofFn y) (step s x)
      let m := fun x => ∑' y : Fin n → Ω, w y * (f x y) ^ 2
      let a := fun x => X s x
      let W : Ω × (Fin n → Ω) → ℝ := fun z => p.mass z.1 * w z.2
      let F : Ω × (Fin n → Ω) → ℝ := fun z => a z.1 + f z.1 z.2
      have hw : HasSum w 1 := (plantingIIDTupleLaw p hℓ n).total
      have hmass (z : Ω × (Fin n → Ω)) : 0 ≤ W z :=
        mul_nonneg (p.nonneg z.1) ((plantingIIDTupleLaw p hℓ n).nonneg z.2)
      have hrow1 (x : Ω) : HasSum (fun y => W (x, y) * F (x, y)) (p.mass x * a x) := by
        have h := (channelIncrementSum_shift_hasSum hw (ih (step s x)).1 (a x)).mul_left (p.mass x)
        simpa only [W, F, mul_assoc] using h
      have hrow2 (x : Ω) : HasSum (fun y => W (x, y) * (F (x, y)) ^ 2)
          (p.mass x * ((a x) ^ 2 + m x)) := by
        have h := (channelIncrementSum_shift_sq_hasSum hw (ih (step s x)).1
          (ih (step s x)).2.1.hasSum (a x)).mul_left (p.mass x)
        simpa only [W, F, m, mul_assoc] using h
      let major : Ω → ℝ := fun x => p.mass x * (a x) ^ 2 + p.mass x * ((n : ℝ) * V)
      have hmajor : Summable major :=
        (hsecond s).add (p.total.summable.mul_right ((n : ℝ) * V))
      have houter0 (x : Ω) : 0 ≤ p.mass x * ((a x) ^ 2 + m x) := by
        rw [← (hrow2 x).tsum_eq]
        exact tsum_nonneg fun y => mul_nonneg (hmass (x, y)) (sq_nonneg _)
      have houterLe (x : Ω) : p.mass x * ((a x) ^ 2 + m x) ≤ major x := by
        calc
          _ ≤ p.mass x * ((a x) ^ 2 + (n : ℝ) * V) :=
            mul_le_mul_of_nonneg_left (add_le_add_right (ih (step s x)).2.2 _) (p.nonneg x)
          _ = _ := mul_add _ _ _
      have houter : Summable (fun x => p.mass x * ((a x) ^ 2 + m x)) :=
        hmajor.of_nonneg_of_le houter0 houterLe
      have hpair2 : Summable (fun z => W z * (F z) ^ 2) := by
        apply (summable_prod_of_nonneg (fun z => mul_nonneg (hmass z) (sq_nonneg (F z)))).mpr
        refine ⟨fun x => (hrow2 x).summable, ?_⟩
        simpa only [(hrow2 _).tsum_eq] using houter
      have hpairBound : (∑' z, W z * (F z) ^ 2) ≤ ((n + 1 : ℕ) : ℝ) * V := by
        rw [hpair2.tsum_prod' (fun x => (hrow2 x).summable)]
        simp_rw [(hrow2 _).tsum_eq]
        calc
          _ ≤ ∑' x, major x := houter.tsum_le_tsum houterLe hmajor
          _ = (∑' x, p.mass x * (X s x) ^ 2) + (n : ℝ) * V := by
            unfold major a
            rw [(hsecond s).tsum_add (p.total.summable.mul_right ((n : ℝ) * V)),
              tsum_mul_right, p.total.tsum_eq, one_mul]
          _ ≤ V + (n : ℝ) * V := add_le_add_left (hbound s) _
          _ = _ := by rw [Nat.cast_succ]; ring
      let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => Ω)
      have hsplitW (z : Ω × (Fin n → Ω)) : plantingTupleWeight p (e z) = W z := by
        rcases z with ⟨x, y⟩
        simp [e, W, w, plantingTupleWeight, Fin.consEquiv, Fin.prod_univ_succ]
      have hsplitF (z : Ω × (Fin n → Ω)) :
          channelIncrementSum step X (List.ofFn (e z)) s = F z := by
        rcases z with ⟨x, y⟩
        simp [e, F, f, a, Fin.consEquiv, List.ofFn_succ, channelIncrementSum]
      let weight : (Fin (n + 1) → Ω) → ℝ := plantingTupleWeight p
      let walk : (Fin (n + 1) → Ω) → ℝ := fun y => channelIncrementSum step X (List.ofFn y) s
      have hsplitWeight (z : Ω × (Fin n → Ω)) : weight (e z) = W z := hsplitW z
      have hsplitWalk (z : Ω × (Fin n → Ω)) : walk (e z) = F z := hsplitF z
      have hfull2 : Summable (fun y => weight y * (walk y) ^ 2) := by
        apply e.summable_iff.mp
        simpa only [Function.comp_def, hsplitWeight, hsplitWalk] using hpair2
      have hwt : HasSum weight 1 := (plantingIIDTupleLaw p hℓ (n + 1)).total
      have hfull1 := channelIncrementSum_first_summable hwt.summable
        (plantingIIDTupleLaw p hℓ (n + 1)).nonneg hfull2
      have hpair1 : Summable (fun z => W z * F z) := by
        simpa only [Function.comp_def, hsplitWeight, hsplitWalk] using e.summable_iff.mpr hfull1
      have hpairsum : HasSum (fun z => W z * F z) 0 := by
        have he : (∑' z, W z * F z) = 0 := by
          rw [hpair1.tsum_prod' (fun x => (hrow1 x).summable)]
          simpa only [(hrow1 _).tsum_eq, a] using (hmean s).tsum_eq
        exact he ▸ hpair1.hasSum
      have hfullsum : HasSum (fun y => weight y * walk y) 0 := by
        apply e.hasSum_iff.mp
        simpa only [Function.comp_def, hsplitWeight, hsplitWalk] using hpairsum
      refine ⟨hfullsum, hfull2, ?_⟩
      change (∑' y, weight y * (walk y) ^ 2) ≤ _
      rw [← e.tsum_eq]
      simpa only [Function.comp_def, hsplitWeight, hsplitWalk] using hpairBound

/-- A centered one-step expectation stated as a real `tsum` suffices.
The finite second moment supplies the required first-moment summability. -/
theorem channelIncrementSum_iid_moments_of_tsum {I Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (step : I → Ω → I) (X : I → Ω → ℝ) (V : ℝ)
    (hmean : ∀ s, (∑' x, p.mass x * X s x) = 0)
    (hsecond : ∀ s, Summable (fun x => p.mass x * (X s x) ^ 2))
    (hbound : ∀ s, (∑' x, p.mass x * (X s x) ^ 2) ≤ V)
    (n : ℕ) (s : I) :
    HasSum (fun y : Fin n → Ω =>
      plantingTupleWeight p y * channelIncrementSum step X (List.ofFn y) s) 0 ∧
    Summable (fun y : Fin n → Ω =>
      plantingTupleWeight p y * (channelIncrementSum step X (List.ofFn y) s) ^ 2) ∧
    (∑' y : Fin n → Ω,
      plantingTupleWeight p y * (channelIncrementSum step X (List.ofFn y) s) ^ 2) ≤ (n : ℝ) * V := by
  apply channelIncrementSum_iid_moments p hℓ step X V _ hsecond hbound n s
  intro t
  exact hmean t ▸
    (channelIncrementSum_first_summable p.total.summable p.nonneg (hsecond t)).hasSum


end Agafonov.Algthermo.Energy
