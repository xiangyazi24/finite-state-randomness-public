module
public import Agafonov.Algthermo.Energy.WeightedTupleExpectation
@[expose] public section

/-!
# Deficit windows and countable covariance

In item 4 of the energy closing plan the count of occurrences in disjoint
windows witnesses linear variance. Pairwise independence suffices. The proof
uses the squared difference from a scalar multiple of the centered count,
with every product summed under the original discrete probability weights.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- The zero-one indicator used in the window counts. -/
noncomputable def returnWindowIndicator {Ω : Type*} (E : Ω → Prop) (x : Ω) : ℝ := by
  classical
  exact if E x then 1 else 0

private theorem returnWindowIndicator_abs_le {Ω : Type*} (E : Ω → Prop) (x : Ω) :
    |returnWindowIndicator E x| ≤ 1 := by
  classical
  unfold returnWindowIndicator
  split_ifs <;> norm_num

private theorem returnWindow_indicator_sq {Ω : Type*} (E : Ω → Prop) (x : Ω) :
    returnWindowIndicator E x * returnWindowIndicator E x = returnWindowIndicator E x := by
  classical
  unfold returnWindowIndicator
  split_ifs <;> norm_num

private theorem returnWindow_summable_abs {Ω : Type*} {q X : Ω → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hq : Summable q)
    (hX2 : Summable (fun x => q x * (X x) ^ 2)) :
    Summable (fun x => q x * |X x|) := by
  refine (hq.add hX2).of_nonneg_of_le
    (fun x => mul_nonneg (hq0 x) (abs_nonneg _)) (fun x => ?_)
  calc
    _ ≤ q x * (1 + (X x) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (hq0 x)
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (X x + (1 / 2 : ℝ))]
      · nlinarith [sq_nonneg (X x - (1 / 2 : ℝ))]
    _ = _ := by ring

private theorem returnWindow_summable_observable_indicator {Ω : Type*} {q X : Ω → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hX : Summable (fun x => q x * |X x|)) (E : Ω → Prop) :
    Summable (fun x => q x * (X x * returnWindowIndicator E x)) := by
  refine hX.of_norm_bounded ?_
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hq0 x)]
  calc
    _ ≤ q x * (|X x| * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (returnWindowIndicator_abs_le E x) (abs_nonneg _)) (hq0 x)
    _ = _ := by rw [mul_one]

private theorem returnWindow_indicator_cov_hasSum {Ω : Type*} {q U W : Ω → ℝ}
    {p m : ℝ} (hq : HasSum q 1) (hU : HasSum (fun x => q x * U x) p)
    (hW : HasSum (fun x => q x * W x) p) (hUW : HasSum (fun x => q x * (U x * W x)) m) :
    HasSum (fun x => q x * ((p - U x) * (p - W x))) (m - p ^ 2) := by
  have h := (((hq.mul_right (p ^ 2)).sub (hU.mul_left p)).sub (hW.mul_left p)).add hUW
  have he : (fun x => q x * ((p - U x) * (p - W x))) =
      fun x => ((q x * p ^ 2 - p * (q x * U x)) - p * (q x * W x)) + q x * (U x * W x) := by
    funext x
    ring
  have hm : ((1 * p ^ 2 - p * p) - p * p) + m = m - p ^ 2 := by ring
  rw [he]
  simpa only [hm] using h

/-- The count of pairwise independent, equal-mass events, centered and
given negative sign, has the Bernoulli count's second moment. -/
theorem returnWindowCount_sq_hasSum {Ω J : Type*} [Fintype J]
    (q : Ω → ℝ) (E : J → Ω → Prop) (p : ℝ) (hq : HasSum q 1)
    (hE : ∀ i, HasSum (fun x => q x * returnWindowIndicator (E i) x) p)
    (hPair : ∀ i j, i ≠ j →
      HasSum (fun x => q x * (returnWindowIndicator (E i) x * returnWindowIndicator (E j) x))
        (p ^ 2)) :
    HasSum (fun x => q x * (∑ i, (p - returnWindowIndicator (E i) x)) ^ 2)
      ((Fintype.card J : ℝ) * (p * (1 - p))) := by
  classical
  let Z : J → Ω → ℝ := fun i x => p - returnWindowIndicator (E i) x
  let M : J → J → ℝ := fun i j => if i = j then p * (1 - p) else 0
  have hM (i j : J) : HasSum (fun x => q x * (Z i x * Z j x)) (M i j) := by
    by_cases h : i = j
    · subst j
      have hprod : HasSum
          (fun x => q x * (returnWindowIndicator (E i) x * returnWindowIndicator (E i) x)) p := by
        simpa only [returnWindow_indicator_sq] using hE i
      have hc := returnWindow_indicator_cov_hasSum hq (hE i) (hE i) hprod
      have he : p - p ^ 2 = p * (1 - p) := by ring
      simpa only [Z, M, ite_eq_left rfl, he] using hc
    · have hc := returnWindow_indicator_cov_hasSum hq (hE i) (hE j) (hPair i j h)
      simpa only [Z, M, ite_eq_right h, sub_self] using hc
  have hdiag (i : J) : (∑ j, M i j) = p * (1 - p) := by
    rw [Finset.sum_eq_single i]
    · simp only [M, ite_eq_left rfl]
    · intro j _ hj
      exact ite_eq_right (Ne.symm hj)
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hSum : HasSum (fun x => ∑ i, ∑ j, q x * (Z i x * Z j x))
      (∑ i, ∑ j, M i j) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => hM i j))
  have hFun : (fun x => q x * (∑ i, Z i x) ^ 2) =
      fun x => ∑ i, ∑ j, q x * (Z i x * Z j x) := by
    funext x
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change HasSum (fun x => q x * (∑ i, Z i x) ^ 2) _
  rw [hFun]
  simpa only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hSum

/-- A weighted deficit on each event adds when tested against the centered
negative event count. Integrability of the squares supplies integrability
of all the needed mixed terms. -/
theorem returnWindowCount_cov_hasSum {Ω J : Type*} [Fintype J]
    (q X : Ω → ℝ) (E : J → Ω → Prop) (p : ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq : HasSum q 1)
    (hmean : HasSum (fun x => q x * X x) 0)
    (hX2 : Summable (fun x => q x * (X x) ^ 2)) :
    HasSum (fun x => q x * (X x * (∑ i, (p - returnWindowIndicator (E i) x))))
      (∑ i, -(∑' x, q x * (X x * returnWindowIndicator (E i) x))) := by
  let Z : J → Ω → ℝ := fun i x => p - returnWindowIndicator (E i) x
  have hAbs := returnWindow_summable_abs hq0 hq.summable hX2
  have hrow (i : J) : HasSum (fun x => q x * (X x * Z i x))
      (-(∑' x, q x * (X x * returnWindowIndicator (E i) x))) := by
    have hs := returnWindow_summable_observable_indicator hq0 hAbs (E i)
    have h := (hmean.mul_left p).sub hs.hasSum
    have he : (fun x => q x * (X x * Z i x)) =
        fun x => p * (q x * X x) - q x * (X x * returnWindowIndicator (E i) x) := by
      funext x
      dsimp [Z]
      ring
    rw [he]
    simpa only [mul_zero, zero_sub] using h
  have hFun : (fun x => q x * (X x * (∑ i, Z i x))) =
      fun x => ∑ i, q x * (X x * Z i x) := by
    funext x
    simp only [Finset.mul_sum]
  change HasSum (fun x => q x * (X x * (∑ i, Z i x))) _
  rw [hFun]
  exact hasSum_sum (fun i _ => hrow i)

/-- Disjoint windows with a common conditional deficit force a linear
lower bound on the second moment of a centered observable. The deficit
premise is written as a restricted expectation, so no division by an
event mass is needed. -/
theorem returnWindow_variance_ge {Ω J : Type*} [Fintype J]
    (q X : Ω → ℝ) (E : J → Ω → Prop) (p κ : ℝ) (hκ : 0 ≤ κ)
    (hq0 : ∀ x, 0 ≤ q x) (hq : HasSum q 1)
    (hmean : HasSum (fun x => q x * X x) 0)
    (hX2 : Summable (fun x => q x * (X x) ^ 2))
    (hE : ∀ i, HasSum (fun x => q x * returnWindowIndicator (E i) x) p)
    (hPair : ∀ i j, i ≠ j →
      HasSum (fun x => q x * (returnWindowIndicator (E i) x * returnWindowIndicator (E j) x))
        (p ^ 2))
    (hdef : ∀ i, (∑' x, q x * (X x * returnWindowIndicator (E i) x)) ≤ -(p * κ)) :
    (Fintype.card J : ℝ) * (p * κ ^ 2) ≤ ∑' x, q x * (X x) ^ 2 := by
  let C : Ω → ℝ := fun x => ∑ i, (p - returnWindowIndicator (E i) x)
  let m : ℝ := Fintype.card J
  let varX := ∑' x, q x * (X x) ^ 2
  let varC := m * (p * (1 - p))
  let cov := ∑ i, -(∑' x, q x * (X x * returnWindowIndicator (E i) x))
  have hsC : HasSum (fun x => q x * (C x) ^ 2) varC :=
    returnWindowCount_sq_hasSum q E p hq hE hPair
  have hsCov : HasSum (fun x => q x * (X x * C x)) cov :=
    returnWindowCount_cov_hasSum q X E p hq0 hq hmean hX2
  have hquad : 0 ≤ varX + κ ^ 2 * varC - (2 * κ) * cov := by
    have h := (hX2.hasSum.add (hsC.mul_left (κ ^ 2))).sub (hsCov.mul_left (2 * κ))
    have hf : (fun x => q x * (X x - κ * C x) ^ 2) =
        fun x => (q x * (X x) ^ 2 + κ ^ 2 * (q x * (C x) ^ 2)) -
          (2 * κ) * (q x * (X x * C x)) := by
      funext x
      ring
    have hh : HasSum (fun x => q x * (X x - κ * C x) ^ 2)
        (varX + κ ^ 2 * varC - (2 * κ) * cov) := by
      rw [hf]
      exact h
    rw [← hh.tsum_eq]
    exact tsum_nonneg fun x => mul_nonneg (hq0 x) (sq_nonneg _)
  have hcov : m * (p * κ) ≤ cov := by
    calc
      _ = ∑ _i : J, p * κ := by simp [m, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by simpa only [neg_neg] using neg_le_neg (hdef i)
  have hvar : varC ≤ m * p := by
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hp : p * (1 - p) ≤ p := by nlinarith [sq_nonneg p]
    exact mul_le_mul_of_nonneg_left hp hm
  have hlo := mul_le_mul_of_nonneg_left hcov (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hκ)
  have hhi := mul_le_mul_of_nonneg_left hvar (sq_nonneg κ)
  change m * (p * κ ^ 2) ≤ varX
  nlinarith only [hquad, hlo, hhi]

/-- Real Fubini for the finite product of nonnegative countable sums. -/
theorem returnWindow_product_hasSum {Ω : Type*} (n : ℕ)
    (f : Fin n → Ω → ℝ) (a : Fin n → ℝ)
    (h0 : ∀ i x, 0 ≤ f i x) (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun y : Fin n → Ω => ∏ i, f i (y i)) (∏ i, a i) := by
  classical
  induction n with
  | zero =>
      let : Unique (Fin 0 → Ω) :=
        { default := fun i => i.elim0
          uniq := fun _ => funext fun i => i.elim0 }
      simpa only [Fin.prod_univ_zero] using
        (hasSum_unique (fun _ : Fin 0 → Ω => (1 : ℝ)))
  | succ n ih =>
      let F : (Fin n → Ω) → ℝ := fun y => ∏ i, f i.succ (y i)
      let A : ℝ := ∏ i : Fin n, a i.succ
      let g : Ω × (Fin n → Ω) → ℝ := fun z => f 0 z.1 * F z.2
      have hF : HasSum F A :=
        ih (fun i => f i.succ) (fun i => a i.succ) (fun i => h0 i.succ) (fun i => h i.succ)
      have hrow (x : Ω) : HasSum (fun y => g (x, y)) (f 0 x * A) := hF.mul_left (f 0 x)
      have hg0 (z : Ω × (Fin n → Ω)) : 0 ≤ g z :=
        mul_nonneg (h0 0 z.1) (Finset.prod_nonneg fun i _ => h0 i.succ (z.2 i))
      have hG : Summable g := by
        apply (summable_prod_of_nonneg hg0).mpr
        refine ⟨fun x => (hrow x).summable, ?_⟩
        simp_rw [(hrow _).tsum_eq]
        exact (h 0).summable.mul_right A
      have hs : HasSum g (a 0 * A) := by
        have he : (∑' z, g z) = a 0 * A := by
          rw [hG.tsum_prod' (fun x => (hrow x).summable)]
          simp_rw [(hrow _).tsum_eq]
          exact ((h 0).mul_right A).tsum_eq
        exact he ▸ hG.hasSum
      let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => Ω)
      have he (z : Ω × (Fin n → Ω)) : (∏ i, f i (e z i)) = g z := by
        rcases z with ⟨x, y⟩
        simp [e, F, g, Fin.consEquiv, Fin.prod_univ_succ]
      rw [Fin.prod_univ_succ a]
      apply e.hasSum_iff.mp
      simpa only [Function.comp_def, he] using hs

private theorem returnWindow_prod_select {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → ℝ) (j : J) : (∏ i, if i = j then f i else 1) = f j := by
  rw [Finset.prod_eq_single j]
  · exact ite_eq_left rfl
  · intro i _ hi
    exact ite_eq_right hi
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private theorem returnWindow_singleton_hasSum {Ω : Type*} (q : Ω → ℝ) (u : Ω) :
    HasSum (fun x => q x * returnWindowIndicator (fun x => x = u) x) (q u) := by
  classical
  have h := hasSum_single (f := fun x => q x * returnWindowIndicator (fun x => x = u) x)
    u (fun x hx => by simp only [returnWindowIndicator, ite_eq_right hx, mul_zero])
  simpa only [returnWindowIndicator, ite_eq_left rfl, ite_true, mul_one] using h

private theorem returnWindowIndicator_nonneg {Ω : Type*} (E : Ω → Prop) (x : Ω) :
    0 ≤ returnWindowIndicator E x := by
  classical
  unfold returnWindowIndicator
  split_ifs <;> norm_num

/-- A specified window value has its one-slot mass under the iid grouped
law, regardless of the other slots. -/
theorem returnWindow_iid_event_hasSum {Ω : Type*} {ℓ : Ω → ℝ} (P : PlantingLaw Ω ℓ)
    {n : ℕ} (j : Fin n) (u : Ω) :
    HasSum (fun y : Fin n → Ω =>
      plantingTupleWeight P y * returnWindowIndicator (fun y => y j = u) y) (P.mass u) := by
  let I := returnWindowIndicator (fun x => x = u)
  let f : Fin n → Ω → ℝ := fun i x => P.mass x * (if i = j then I x else 1)
  let a : Fin n → ℝ := fun i => if i = j then P.mass u else 1
  have h (i : Fin n) : HasSum (f i) (a i) := by
    by_cases h : i = j
    · simpa only [f, a, I, ite_eq_left h] using returnWindow_singleton_hasSum P.mass u
    · simpa only [f, a, ite_eq_right h, mul_one] using P.total
  have h0 (i : Fin n) (x : Ω) : 0 ≤ f i x := by
    unfold f
    apply mul_nonneg (P.nonneg x)
    split_ifs
    · exact returnWindowIndicator_nonneg _ _
    · exact zero_le_one
  have hmass := returnWindow_product_hasSum n f a h0 h
  have he (y : Fin n → Ω) : (∏ i, f i (y i)) =
      plantingTupleWeight P y * returnWindowIndicator (fun y => y j = u) y := by
    simp only [f, Finset.prod_mul_distrib, returnWindow_prod_select, plantingTupleWeight]
    rfl
  simpa only [he, a, returnWindow_prod_select] using hmass

/-- Distinct specified grouped windows have the product of their one-slot
masses. -/
theorem returnWindow_iid_pair_hasSum {Ω : Type*} {ℓ : Ω → ℝ} (P : PlantingLaw Ω ℓ)
    {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (u : Ω) :
    HasSum (fun y : Fin n → Ω => plantingTupleWeight P y *
      (returnWindowIndicator (fun y => y j = u) y * returnWindowIndicator (fun y => y k = u) y))
      (P.mass u ^ 2) := by
  let I := returnWindowIndicator (fun x => x = u)
  let f : Fin n → Ω → ℝ :=
    fun i x => P.mass x * ((if i = j then I x else 1) * (if i = k then I x else 1))
  let a : Fin n → ℝ := fun i => (if i = j then P.mass u else 1) * (if i = k then P.mass u else 1)
  have h (i : Fin n) : HasSum (f i) (a i) := by
    by_cases hij : i = j
    · subst i
      simpa only [f, a, I, ite_eq_left rfl, ite_true, ite_eq_right hjk, mul_one] using
        returnWindow_singleton_hasSum P.mass u
    · by_cases hik : i = k
      · simpa only [f, a, I, ite_eq_right hij, ite_eq_left hik, one_mul] using
          returnWindow_singleton_hasSum P.mass u
      · simpa only [f, a, ite_eq_right hij, ite_eq_right hik, mul_one] using P.total
  have h0 (i : Fin n) (x : Ω) : 0 ≤ f i x := by
    unfold f
    apply mul_nonneg (P.nonneg x) (mul_nonneg ?_ ?_) <;>
      split_ifs <;> first | exact returnWindowIndicator_nonneg _ _ | exact zero_le_one
  have hmass := returnWindow_product_hasSum n f a h0 h
  have he (y : Fin n → Ω) : (∏ i, f i (y i)) =
      plantingTupleWeight P y *
        (returnWindowIndicator (fun y => y j = u) y * returnWindowIndicator (fun y => y k = u) y) := by
    simp only [f, Finset.prod_mul_distrib, returnWindow_prod_select, plantingTupleWeight]
    rfl
  simpa only [he, a, Finset.prod_mul_distrib, returnWindow_prod_select, ← pow_two] using hmass

/-- The window variance lower bound under iid grouped slots. Each selected
index corresponds to a disjoint original window. -/
theorem returnWindow_iid_variance_ge {Ω J : Type*} [Fintype J] {ℓ : Ω → ℝ}
    (P : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) {n : ℕ} (pick : J ↪ Fin n)
    (u : Ω) (X : (Fin n → Ω) → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hmean : HasSum (fun y => plantingTupleWeight P y * X y) 0)
    (hX2 : Summable (fun y => plantingTupleWeight P y * (X y) ^ 2))
    (hdef : ∀ j, (∑' y, plantingTupleWeight P y *
      (X y * returnWindowIndicator (fun y => y (pick j) = u) y)) ≤ -(P.mass u * κ)) :
    (Fintype.card J : ℝ) * (P.mass u * κ ^ 2) ≤ ∑' y, plantingTupleWeight P y * (X y) ^ 2 := by
  apply returnWindow_variance_ge (plantingTupleWeight P) X (fun j y => y (pick j) = u)
    (P.mass u) κ hκ (plantingIIDTupleLaw P hℓ n).nonneg (plantingIIDTupleLaw P hℓ n).total
    hmean hX2 _ _ hdef
  · exact fun j => returnWindow_iid_event_hasSum P (pick j) u
  · intro i j hij
    exact returnWindow_iid_pair_hasSum P (fun h => hij (pick.injective h)) u

/-- Restricting one iid coordinate to the specified value leaves the
original product law on its complement. The restricted expectation is
the singleton mass times the expectation with that coordinate inserted. -/
theorem returnWindow_iid_event_expectation {Ω : Type*} {ℓ : Ω → ℝ}
    (P : PlantingLaw Ω ℓ) {n : ℕ} (j : Fin (n + 1)) (u : Ω)
    (X : (Fin (n + 1) → Ω) → ℝ) :
    (∑' y, plantingTupleWeight P y * (X y * returnWindowIndicator (fun y => y j = u) y)) =
      P.mass u * ∑' z : Fin n → Ω, plantingTupleWeight P z * X (j.insertNth u z) := by
  classical
  let S : Set (Fin (n + 1) → Ω) := {y | y j = u}
  let e : (Fin n → Ω) ≃ S :=
    { toFun := fun z => ⟨Fin.insertNth (α := fun _ => Ω) j u z,
        Fin.insertNth_apply_same (α := fun _ => Ω) j u z⟩
      invFun := fun y => j.removeNth y.val
      left_inv := fun z => Fin.removeNth_insertNth (α := fun _ => Ω) j u z
      right_inv := fun y => Subtype.ext (by
        change j.insertNth u (j.removeNth y.val) = y.val
        have hy : y.val j = u := y.property
        calc
          _ = j.insertNth (y.val j) (j.removeNth y.val) :=
            congrArg (fun x => j.insertNth x (j.removeNth y.val)) hy.symm
          _ = _ := Fin.insertNth_self_removeNth j y.val) }
  let f : (Fin (n + 1) → Ω) → ℝ := fun y => plantingTupleWeight P y * X y
  calc
    _ = ∑' y, S.indicator f y := by
      apply tsum_congr
      intro y
      by_cases h : y j = u
      · have hy : y ∈ S := h
        rw [Set.indicator_of_mem hy]
        simp only [returnWindowIndicator, ite_eq_left h, mul_one, f]
      · have hy : y ∉ S := h
        rw [Set.indicator_of_notMem hy]
        simp only [returnWindowIndicator, ite_eq_right h, mul_zero]
    _ = ∑' y : S, f y.val := by rw [tsum_subtype]
    _ = ∑' z : Fin n → Ω, f (j.insertNth u z) := by
      exact (e.tsum_eq (fun y : S => f y.val)).symm
    _ = ∑' z : Fin n → Ω, P.mass u * (plantingTupleWeight P z * X (j.insertNth u z)) := by
      apply tsum_congr
      intro z
      unfold f plantingTupleWeight
      rw [Fin.prod_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_assoc]
    _ = _ := tsum_mul_left

/-- The product of two independent discrete weights has the product mass. -/
theorem returnWindow_product_two_hasSum {Ω Λ : Type*}
    {f : Ω → ℝ} {g : Λ → ℝ} {a b : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun z : Ω × Λ => f z.1 * g z.2) (a * b) := by
  let w : Ω × Λ → ℝ := fun z => f z.1 * g z.2
  have row (x : Ω) : HasSum (fun y => w (x, y)) (f x * b) := hg.mul_left (f x)
  have hw : Summable w := by
    apply (summable_prod_of_nonneg (f := w) (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))).mpr
    refine ⟨fun x => (row x).summable, ?_⟩
    simp_rw [(row _).tsum_eq]
    exact hf.summable.mul_right b
  have he : (∑' z, w z) = a * b := by
    rw [hw.tsum_prod' (fun x => (row x).summable)]
    simp_rw [(row _).tsum_eq]
    exact (hf.mul_right b).tsum_eq
  exact he ▸ hw.hasSum

/-- The leftover coordinates after grouping complete windows may carry
any normalized independent law. They need not have the same length as a
window and do not enter its event count. -/
theorem returnWindow_iid_variance_with_remainder_ge {Ω Λ J : Type*} [Fintype J]
    {ℓ : Ω → ℝ} (P : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    {n : ℕ} (pick : J ↪ Fin n) (u : Ω)
    (r : Λ → ℝ) (hr0 : ∀ y, 0 ≤ r y) (hr : HasSum r 1)
    (X : ((Fin n → Ω) × Λ) → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) :
    let Q : ((Fin n → Ω) × Λ) → ℝ := fun z => plantingTupleWeight P z.1 * r z.2
    HasSum (fun z => Q z * X z) 0 →
    Summable (fun z => Q z * (X z) ^ 2) →
    (∀ j, (∑' z, Q z * (X z * returnWindowIndicator (fun z => z.1 (pick j) = u) z))
      ≤ -(P.mass u * κ)) →
    (Fintype.card J : ℝ) * (P.mass u * κ ^ 2) ≤ ∑' z, Q z * (X z) ^ 2 := by
  let Q : ((Fin n → Ω) × Λ) → ℝ := fun z => plantingTupleWeight P z.1 * r z.2
  change HasSum (fun z => Q z * X z) 0 → _
  intro hmean hX2 hdef
  have hP0 : ∀ y : Fin n → Ω, 0 ≤ plantingTupleWeight P y :=
    (plantingIIDTupleLaw P hℓ n).nonneg
  have hQ0 (z : (Fin n → Ω) × Λ) : 0 ≤ Q z := mul_nonneg (hP0 z.1) (hr0 z.2)
  have hQ : HasSum Q 1 := by
    simpa only [mul_one] using
      returnWindow_product_two_hasSum hP0 hr0 (plantingIIDTupleLaw P hℓ n).total hr
  apply returnWindow_variance_ge Q X (fun j z => z.1 (pick j) = u)
    (P.mass u) κ hκ hQ0 hQ hmean hX2 _ _ hdef
  · intro j
    have hA (y : Fin n → Ω) : 0 ≤
        plantingTupleWeight P y * returnWindowIndicator (fun y => y (pick j) = u) y :=
      mul_nonneg (hP0 y) (returnWindowIndicator_nonneg _ _)
    have h := returnWindow_product_two_hasSum hA hr0 (returnWindow_iid_event_hasSum P (pick j) u) hr
    simpa only [Q, returnWindowIndicator, mul_right_comm, mul_one] using h
  · intro i j hij
    have hA (y : Fin n → Ω) : 0 ≤ plantingTupleWeight P y *
        (returnWindowIndicator (fun y => y (pick i) = u) y *
          returnWindowIndicator (fun y => y (pick j) = u) y) :=
      mul_nonneg (hP0 y)
        (mul_nonneg (returnWindowIndicator_nonneg _ _) (returnWindowIndicator_nonneg _ _))
    have h := returnWindow_product_two_hasSum hA hr0
      (returnWindow_iid_pair_hasSum P (fun h => hij (pick.injective h)) u) hr
    simpa only [Q, returnWindowIndicator, mul_right_comm, mul_one] using h


end Agafonov.Algthermo.Energy
