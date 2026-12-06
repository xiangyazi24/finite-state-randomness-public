module
public import Agafonov.Algthermo.Energy.ReturnTupleUngrouping
public import Agafonov.Algthermo.Energy.ReturnWindowCovariance
public import Agafonov.Algthermo.Energy.ReturnReplacementVariance
public import Agafonov.Algthermo.Energy.BoundedChannelVariance
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
@[expose] public section

/-!
# Variance witnesses from fixed return windows

The return-window argument in §4 of *Partition functions of finite-state
energies and loss of normality* conditions on one aligned window at a time.
After grouping the complete windows, the independent leftover block is
kept in the flat finite-return law.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators
open Filter

/-- Reindex a tuple along an equality of its counts. -/
def returnVarianceCastTuple {Ω : Type*} {m n : ℕ} (h : m = n) :
    (Fin m → Ω) ≃ (Fin n → Ω) :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Ω)

@[simp]
theorem returnVarianceCastTuple_ofFn {Ω : Type*} {m n : ℕ}
    (h : m = n) (y : Fin m → Ω) :
    List.ofFn (returnVarianceCastTuple h y) = List.ofFn y := by
  subst n
  rfl

@[simp]
theorem returnVarianceCastTuple_weight {Ω : Type*} {ℓ : Ω → ℝ} (Q : PlantingLaw Ω ℓ)
    {m n : ℕ} (h : m = n) (y : Fin m → Ω) :
    plantingTupleWeight Q (returnVarianceCastTuple h y) = plantingTupleWeight Q y := by
  subst n
  rfl

private theorem returnVariance_append_weight {Ω : Type*} {ℓ : Ω → ℝ} (Q : PlantingLaw Ω ℓ)
    {m n : ℕ} (x : Fin m → Ω) (y : Fin n → Ω) :
    plantingTupleWeight Q (Fin.append x y) = plantingTupleWeight Q x * plantingTupleWeight Q y := by
  unfold plantingTupleWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Ungroup complete windows, append the ungrouped remainder, and cast
to the original return count. -/
def returnVarianceGroupEquiv {Ω : Type*} {m p r n : ℕ} (hn : m * p + r = n) :
    (Fin m → Fin p → Ω) × (Fin r → Ω) ≃ (Fin n → Ω) :=
  ((returnTupleUngrouping m p).prodCongr (Equiv.refl _)).trans
    ((Fin.appendEquiv (m * p) r).trans (returnVarianceCastTuple hn))

/-- Ungrouping with a remainder preserves ordered concatenation. -/
theorem returnVarianceGroupEquiv_ofFn {Ω : Type*} {m p r n : ℕ} (hn : m * p + r = n)
    (y : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
    List.ofFn (returnVarianceGroupEquiv hn y) =
      (List.ofFn fun i => List.ofFn (y.1 i)).flatten ++ List.ofFn y.2 := by
  change List.ofFn (returnVarianceCastTuple hn
    (Fin.append (returnTupleUngrouping m p y.1) y.2)) = _
  rw [returnVarianceCastTuple_ofFn, List.ofFn_fin_append, returnTupleUngrouping_ofFn]

/-- Ungrouping with a remainder preserves the exact product weights. -/
theorem returnVarianceGroupEquiv_weight {Ω : Type*} {ℓ : Ω → ℝ} (Q : PlantingLaw Ω ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) {m p r n : ℕ} (hn : m * p + r = n)
    (y : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
    plantingTupleWeight Q (returnVarianceGroupEquiv hn y) =
      plantingTupleWeight (plantingIIDTupleLaw Q hℓ p) y.1 * plantingTupleWeight Q y.2 := by
  change plantingTupleWeight Q (returnVarianceCastTuple hn
    (Fin.append (returnTupleUngrouping m p y.1) y.2)) = _
  rw [returnVarianceCastTuple_weight, returnVariance_append_weight]
  exact congrArg (fun z : ℝ => z * plantingTupleWeight Q y.2)
    (returnTupleUngrouping_prod Q.mass y.1).symm

/-- The middle window of the original return tuple. -/
def returnVarianceWindowAt {Ω : Type*} (a p r : ℕ) (y : Fin (a + p + r) → Ω) : Fin p → Ω :=
  fun i => y (Fin.castAdd r (Fin.natAdd a i))

/-- Extracting the corresponding contiguous window after ungrouping
recovers that grouped coordinate. -/
theorem returnVarianceGroupEquiv_window {Ω : Type*} {m p r n a d : ℕ}
    (hn : m * p + r = n) (hd : n = a + p + d) (j : Fin m) (ha : a = j.val * p)
    (y : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
    returnVarianceWindowAt a p d (returnVarianceCastTuple hd (returnVarianceGroupEquiv hn y)) =
      y.1 j := by
  funext i
  have he : ((finCongr hn).symm ((finCongr hd).symm (Fin.castAdd d (Fin.natAdd a i)))) =
      Fin.castAdd r (finProdFinEquiv (j, i)) := by
    apply Fin.ext
    change a + i.val = i.val + p * j.val
    rw [ha]
    ring
  change Fin.append (returnTupleUngrouping m p y.1) y.2
    ((finCongr hn).symm ((finCongr hd).symm (Fin.castAdd d (Fin.natAdd a i)))) = _
  rw [he, Fin.append_left, returnTupleUngrouping_apply_pair]

def returnVarianceAppendThreeEquiv {Ω : Type*} (a p r : ℕ) :
    ((Fin a → Ω) × (Fin p → Ω)) × (Fin r → Ω) ≃ (Fin (a + p + r) → Ω) :=
  ((Fin.appendEquiv a p).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv (a + p) r)

theorem returnVarianceAppendThree_window {Ω : Type*} {a p r : ℕ}
    (x : Fin a → Ω) (u : Fin p → Ω) (z : Fin r → Ω) :
    returnVarianceWindowAt a p r (returnVarianceAppendThreeEquiv a p r ((x, u), z)) = u := by
  funext i
  change Fin.append (Fin.append x u) z (Fin.castAdd r (Fin.natAdd a i)) = u i
  rw [Fin.append_left, Fin.append_right]

/-- Appending a fixed middle block identifies the window event with the
product of its freely varying prefix and suffix. -/
def returnVariancePinnedEquiv {Ω : Type*} (a p r : ℕ) (u : Fin p → Ω) :
    (Fin a → Ω) × (Fin r → Ω) ≃
      {y : Fin (a + p + r) → Ω // returnVarianceWindowAt a p r y = u} where
  toFun z := ⟨returnVarianceAppendThreeEquiv a p r ((z.1, u), z.2),
    returnVarianceAppendThree_window z.1 u z.2⟩
  invFun y :=
    let t := (returnVarianceAppendThreeEquiv a p r).symm y.val
    (t.1.1, t.2)
  left_inv z := by
    change (((returnVarianceAppendThreeEquiv a p r).symm
      (returnVarianceAppendThreeEquiv a p r ((z.1, u), z.2))).1.1,
      ((returnVarianceAppendThreeEquiv a p r).symm
        (returnVarianceAppendThreeEquiv a p r ((z.1, u), z.2))).2) = z
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    let e : ((Fin a → Ω) × (Fin p → Ω)) × (Fin r → Ω) ≃ (Fin (a + p + r) → Ω) :=
      returnVarianceAppendThreeEquiv a p r
    let t := e.symm y.val
    have ht : e t = y.val := e.apply_symm_apply y.val
    have hm : t.1.2 = u := by
      calc
        _ = returnVarianceWindowAt a p r (e t) :=
          (returnVarianceAppendThree_window t.1.1 t.1.2 t.2).symm
        _ = u := ht.symm ▸ y.property
    change e ((t.1.1, u), t.2) = y.val
    calc
      _ = e t := congrArg (fun u' : Fin p → Ω => e ((t.1.1, u'), t.2)) hm.symm
      _ = _ := ht

/-- A restricted expectation on one window is its atom mass times the
weighted expectation over the remaining prefix and suffix. -/
theorem returnVariance_pinned_expectation {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) {a p r : ℕ} (u : Fin p → Ω) (X : (Fin (a + p + r) → Ω) → ℝ) :
    (∑' y, plantingTupleWeight Q y *
      (X y * returnWindowIndicator (fun y => returnVarianceWindowAt a p r y = u) y)) =
      plantingTupleWeight Q u *
        ∑' z : (Fin a → Ω) × (Fin r → Ω),
          (plantingTupleWeight Q z.1 * plantingTupleWeight Q z.2) *
            X (Fin.append (Fin.append z.1 u) z.2) := by
  classical
  let S : Set (Fin (a + p + r) → Ω) := {y | returnVarianceWindowAt a p r y = u}
  let f := fun y : Fin (a + p + r) → Ω => plantingTupleWeight Q y * X y
  calc
    _ = ∑' y, S.indicator f y := by
      apply tsum_congr
      intro y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        simp only [returnWindowIndicator, ite_eq_left (show returnVarianceWindowAt a p r y = u from hy),
          mul_one, f]
      · rw [Set.indicator_of_notMem hy]
        simp only [returnWindowIndicator, ite_eq_right (show returnVarianceWindowAt a p r y ≠ u from hy),
          mul_zero]
    _ = ∑' y : S, f y.val := by rw [tsum_subtype]
    _ = ∑' z : (Fin a → Ω) × (Fin r → Ω), f (Fin.append (Fin.append z.1 u) z.2) :=
      ((returnVariancePinnedEquiv a p r u).tsum_eq (fun y : S => f y.val)).symm
    _ = ∑' z : (Fin a → Ω) × (Fin r → Ω), plantingTupleWeight Q u *
        ((plantingTupleWeight Q z.1 * plantingTupleWeight Q z.2) *
          X (Fin.append (Fin.append z.1 u) z.2)) := by
      apply tsum_congr
      intro z
      simp only [f, returnVariance_append_weight]
      ring
    _ = _ := tsum_mul_left

/-- Mean of an observable under the exact iid return-tuple law. -/
noncomputable def returnVarianceMean {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (F : List Ω → ℝ) (n : ℕ) : ℝ :=
  ∑' y : Fin n → Ω, plantingTupleWeight Q y * F (List.ofFn y)

/-- Variance of an observable under the exact iid return-tuple law. -/
noncomputable def returnVarianceAt {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (F : List Ω → ℝ) (n : ℕ) : ℝ :=
  ∑' y : Fin n → Ω, plantingTupleWeight Q y * (F (List.ofFn y) - returnVarianceMean Q F n) ^ 2

private theorem returnVariance_shift_bound {Ω : Type*} {ℓ : Ω → ℝ}
    {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (μ : ℝ) :
    PlantingLengthBound ℓ (fun z => F z - μ) := by
  obtain ⟨C, D, h⟩ := hF
  refine ⟨C + |μ|, D, fun z => ?_⟩
  have htriangle : |F z - μ| ≤ |F z| + |μ| := by
    simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (F z) (-μ))
  have ha := htriangle.trans (add_le_add_left (h z) |μ|)
  linarith only [ha]

private theorem returnVariance_weight_norm {Ω : Type*} {ℓ : Ω → ℝ} (Q : PlantingLaw Ω ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ) :
    Summable (fun y : Fin n → Ω => ‖plantingTupleWeight Q y‖) := by
  apply (plantingIIDTupleLaw Q hℓ n).total.summable.congr
  intro y
  change plantingTupleWeight Q y = ‖plantingTupleWeight Q y‖
  rw [Real.norm_eq_abs, abs_of_nonneg (plantingTupleWeight_nonneg Q y)]

/-- Subadditivity bounds the conditional centered mean on a hit by the
energy of its fixed window and the unconditional means of the independent
prefix and suffix. -/
theorem returnVariance_pinned_deficit_le {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F)
    (hsub : ∀ x y, F (x ++ y) ≤ F x + F y)
    {a p r : ℕ} (u : Fin p → Ω) (hu : 0 < plantingTupleWeight Q u) (μ : ℝ) :
    (∑' y : Fin (a + p + r) → Ω, plantingTupleWeight Q y *
      ((F (List.ofFn y) - μ) * returnWindowIndicator (fun y => returnVarianceWindowAt a p r y = u) y)) ≤
      plantingTupleWeight Q u * (returnVarianceMean Q F a + F (List.ofFn u) +
        returnVarianceMean Q F r - μ) := by
  classical
  rw [returnVariance_pinned_expectation Q u (fun y => F (List.ofFn y) - μ)]
  apply mul_le_mul_of_nonneg_left _ hu.le
  let f : (Fin a → Ω) × (Fin r → Ω) → ℝ := fun z =>
    (plantingTupleWeight Q z.1 * plantingTupleWeight Q z.2) *
      (F (List.ofFn (Fin.append (Fin.append z.1 u) z.2)) - μ)
  have hf : Summable f := by
    let e := returnVariancePinnedEquiv a p r u
    have hInj : Function.Injective (fun z => (e z).val) := Subtype.val_injective.comp e.injective
    have hs := (plantingWeightedExpect_iid_hasSum Q (a + p + r)
      (fun z => F z - μ) (returnVariance_shift_bound hF μ)).1.of_norm.comp_injective hInj
    apply (summable_mul_left_iff hu.ne').1
    apply hs.congr
    intro z
    change plantingTupleWeight Q (Fin.append (Fin.append z.1 u) z.2) *
      (F (List.ofFn (Fin.append (Fin.append z.1 u) z.2)) - μ) = plantingTupleWeight Q u * f z
    simp only [returnVariance_append_weight, f]
    ring
  let L : (Fin a → Ω) → ℝ := plantingTupleWeight Q
  let R : (Fin r → Ω) → ℝ := plantingTupleWeight Q
  let fL : (Fin a → Ω) → ℝ := fun y => L y * F (List.ofFn y)
  let fR : (Fin r → Ω) → ℝ := fun y => R y * F (List.ofFn y)
  have hL : HasSum L 1 := (plantingIIDTupleLaw Q hℓ a).total
  have hR : HasSum R 1 := (plantingIIDTupleLaw Q hℓ r).total
  have hLnorm : Summable fun y => ‖L y‖ := returnVariance_weight_norm Q hℓ a
  have hRnorm : Summable fun y => ‖R y‖ := returnVariance_weight_norm Q hℓ r
  have hFL : Summable fun y => ‖fL y‖ := (plantingWeightedExpect_iid_hasSum Q a F hF).1
  have hFR : Summable fun y => ‖fR y‖ := (plantingWeightedExpect_iid_hasSum Q r F hF).1
  let Fmaj : (Fin a → Ω) × (Fin r → Ω) → ℝ := fun z =>
    (L z.1 * R z.2) * (F (List.ofFn z.1) + F (List.ofFn u) + F (List.ofFn z.2) - μ)
  have hmaj : HasSum Fmaj (returnVarianceMean Q F a + F (List.ofFn u) +
      returnVarianceMean Q F r - μ) := by
    have hLeft := hFL.of_norm.hasSum.mul hR (summable_mul_of_summable_norm hFL hRnorm)
    have hRight := hL.mul hFR.of_norm.hasSum (summable_mul_of_summable_norm hLnorm hFR)
    have hConst := (hL.mul hR (summable_mul_of_summable_norm hLnorm hRnorm)).mul_right
      (F (List.ofFn u) - μ)
    have hSum := (hLeft.add hRight).add hConst
    have he : Fmaj = (fun z => fL z.1 * R z.2 + L z.1 * fR z.2 +
        L z.1 * R z.2 * (F (List.ofFn u) - μ)) := by
      funext z
      dsimp only [Fmaj, fL, fR]
      ring
    rw [he]
    have hvalue :
        (∑' y, fL y) * 1 + 1 * (∑' y, fR y) + 1 * 1 * (F (List.ofFn u) - μ) =
          returnVarianceMean Q F a + F (List.ofFn u) + returnVarianceMean Q F r - μ := by
      change returnVarianceMean Q F a * 1 + 1 * returnVarianceMean Q F r +
          1 * 1 * (F (List.ofFn u) - μ) = _
      ring
    rw [← hvalue]
    exact hSum
  change (∑' z, f z) ≤ _
  rw [← hmaj.tsum_eq]
  apply hf.tsum_le_tsum _ hmaj.summable
  intro z
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (plantingTupleWeight_nonneg Q z.1) (plantingTupleWeight_nonneg Q z.2))
  simp only [List.ofFn_fin_append]
  have h1 := hsub (List.ofFn z.1 ++ List.ofFn u) (List.ofFn z.2)
  have h2 := hsub (List.ofFn z.1) (List.ofFn u)
  linarith only [h1, h2]

/-- One negative block gives a positive variance contribution for every
aligned complete window, with the unused remainder kept independent. -/
theorem returnVarianceAt_lower_of_bad_window {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F)
    (hsub : ∀ x y, F (x ++ y) ≤ F x + F y)
    (B : ℝ) (hE : ∀ n, 0 ≤ returnVarianceMean Q F n ∧ returnVarianceMean Q F n ≤ B)
    (hSq : ∀ n, Summable (fun y : Fin n → Ω =>
      plantingTupleWeight Q y * (F (List.ofFn y) - returnVarianceMean Q F n) ^ 2))
    {p : ℕ} (U : Fin p → Ω) (hU : 0 < plantingTupleWeight Q U)
    (hbad : F (List.ofFn U) < -2 * B) (n : ℕ) :
    ((n / p : ℕ) : ℝ) * (plantingTupleWeight Q U * (-(F (List.ofFn U) + 2 * B)) ^ 2)
      ≤ returnVarianceAt Q F n := by
  classical
  let m := n / p
  let r := n % p
  let κ := -(F (List.ofFn U) + 2 * B)
  have hκ : 0 < κ := by dsimp [κ]; linarith only [hbad]
  have hn : m * p + r = n := Nat.div_add_mod' n p
  let e : (Fin m → Fin p → Ω) × (Fin r → Ω) ≃ (Fin n → Ω) := returnVarianceGroupEquiv hn
  let P := plantingIIDTupleLaw Q hℓ p
  let μ := returnVarianceMean Q F n
  let wR : (Fin r → Ω) → ℝ := plantingTupleWeight Q
  let wG : ((Fin m → Fin p → Ω) × (Fin r → Ω)) → ℝ :=
    fun z => plantingTupleWeight P z.1 * wR z.2
  let X : ((Fin m → Fin p → Ω) × (Fin r → Ω)) → ℝ := fun z => F (List.ofFn (e z)) - μ
  have hw (z : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
      plantingTupleWeight Q (e z) = wG z := returnVarianceGroupEquiv_weight Q hℓ hn z
  have hmean : HasSum (fun y : Fin n → Ω => plantingTupleWeight Q y * (F (List.ofFn y) - μ)) 0 := by
    have hF' := (plantingWeightedExpect_iid_hasSum Q n F hF).1.of_norm.hasSum
    have hQ : HasSum (fun y : Fin n → Ω => plantingTupleWeight Q y) 1 :=
      (plantingIIDTupleLaw Q hℓ n).total
    simpa only [mul_sub, one_mul, μ, returnVarianceMean, sub_self] using
      hF'.sub (hQ.mul_right μ)
  have hmeanG : HasSum (fun z => wG z * X z) 0 := by
    simpa only [Function.comp_def, hw, X] using e.hasSum_iff.mpr hmean
  have hsG : Summable (fun z => wG z * (X z) ^ 2) := by
    simpa only [Function.comp_def, hw, X, μ] using e.summable_iff.mpr (hSq n)
  have hdef (j : Fin m) : (∑' z, wG z *
      (X z * returnWindowIndicator (fun z => z.1 j = U) z)) ≤ -(P.mass U * κ) := by
    let a := j.val * p
    let d := (m - j.val - 1) * p + r
    have hm : j.val + 1 + (m - j.val - 1) = m := by
      have hj := j.isLt
      omega
    have hd : n = a + p + d := by
      calc
        n = m * p + r := hn.symm
        _ = (j.val + 1 + (m - j.val - 1)) * p + r := by rw [hm]
        _ = _ := by dsimp [a, d]; ring
    let e' := e.trans (returnVarianceCastTuple hd)
    have hW (z : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
        plantingTupleWeight Q (e' z) = wG z := by
      change plantingTupleWeight Q (returnVarianceCastTuple hd (e z)) = wG z
      rw [returnVarianceCastTuple_weight, hw]
    have hX (z : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
        F (List.ofFn (e' z)) - μ = X z := by
      change F (List.ofFn (returnVarianceCastTuple hd (e z))) - μ = X z
      rw [returnVarianceCastTuple_ofFn]
    have hWin (z : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
        returnVarianceWindowAt a p d (e' z) = z.1 j :=
      returnVarianceGroupEquiv_window hn hd j rfl z
    let f : (Fin (a + p + d) → Ω) → ℝ := fun y =>
      plantingTupleWeight Q y *
        ((F (List.ofFn y) - μ) * returnWindowIndicator (fun y => returnVarianceWindowAt a p d y = U) y)
    have hFun (z : (Fin m → Fin p → Ω) × (Fin r → Ω)) :
        f (e' z) = wG z * (X z * returnWindowIndicator (fun z => z.1 j = U) z) := by
      unfold f
      rw [hW, hX]
      by_cases hz : z.1 j = U
      · simp only [returnWindowIndicator, ite_eq_left ((hWin z).trans hz), ite_eq_left hz]
      · have hnot : returnVarianceWindowAt a p d (e' z) ≠ U :=
          fun h => hz ((hWin z).symm.trans h)
        simp only [returnWindowIndicator, ite_eq_right hnot, ite_eq_right hz]
    have he := e'.tsum_eq f
    simp only [hFun] at he
    rw [he]
    have hc := returnVariance_pinned_deficit_le Q hℓ F hF hsub (a := a) (r := d) U hU μ
    change (∑' y, f y) ≤ -(plantingTupleWeight Q U * κ)
    refine hc.trans ?_
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hU.le
    dsimp only [κ, μ]
    linarith only [(hE a).2, (hE d).2, (hE n).1]
  have h := returnWindow_iid_variance_with_remainder_ge P
    (fun x => by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      exact hℓ u)
    (Function.Embedding.refl (Fin m)) U wR
    (fun y => plantingTupleWeight_nonneg Q y)
    (plantingIIDTupleLaw Q hℓ r).total X κ hκ.le hmeanG hsG hdef
  have he := e.tsum_eq (fun y => plantingTupleWeight Q y * (F (List.ofFn y) - μ) ^ 2)
  simp only [hw, show ∀ z, F (List.ofFn (e z)) - μ = X z from fun _ => rfl] at he
  rw [he] at h
  simpa only [Fintype.card_fin, returnVarianceAt, μ, m, κ, P, plantingIIDTupleLaw] using h

private theorem returnVariance_replicate_le {Ω : Type*} (F : List Ω → ℝ)
    (hsub : ∀ x y, F (x ++ y) ≤ F x + F y) (hzero : F [] = 0)
    (W : List Ω) (k : ℕ) :
    F (List.replicate k W).flatten ≤ (k : ℝ) * F W := by
  induction k with
  | zero =>
      simp only [List.replicate_zero, List.flatten_nil, hzero, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, Nat.cast_succ, add_mul, one_mul]
      have h := hsub W (List.replicate k W).flatten
      linarith only [h, ih]

/-- Vanishing real liminf of normalized variance excludes negative
energy on any finite concatenation. The replacement bound ensures that
the normalized variance is bounded above as required by the real liminf. -/
theorem returnVariance_nonneg_of_liminf_zero {Ω : Type*} {ℓ : Ω → ℝ}
    (Q : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hq : ∀ x, 0 < Q.mass x)
    (hLength : Summable (fun x => Q.mass x * (ℓ x) ^ 2))
    (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F) (L K B : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hzeroF : F [] = 0)
    (hsub : ∀ x y, F (x ++ y) ≤ F x + F y)
    (hreplace : ∀ (u v : List Ω) x y,
      |F (u ++ x :: v) - F (u ++ y :: v)| ≤ L * (ℓ x + ℓ y) + 2 * K)
    (hE : ∀ n, 0 ≤ returnVarianceMean Q F n ∧ returnVarianceMean Q F n ≤ B)
    (hzero : liminf (fun n : ℕ => returnVarianceAt Q F n / (n : ℝ)) atTop = 0)
    (W : List Ω) : 0 ≤ F W := by
  by_contra hneg
  have hneg' : F W < 0 := lt_of_not_ge hneg
  have hB : 0 ≤ B := (hE 0).1.trans (hE 0).2
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * B) / (-F W))
  have hk' := (div_lt_iff₀ (neg_pos.mpr hneg')).mp hk
  let V := (List.replicate k W).flatten
  have hV : F V < -2 * B := by
    refine (returnVariance_replicate_le F hsub hzeroF W k).trans_lt ?_
    linarith only [hk']
  let p := V.length
  have hp : 0 < p := List.length_pos_iff.mpr (fun h => by
    have he : F V = 0 := h.symm ▸ hzeroF
    linarith only [hV, hB, he])
  let U : Fin p → Ω := V.get
  have hU : List.ofFn U = V := List.ofFn_get V
  have hbad : F (List.ofFn U) < -2 * B := hU.symm ▸ hV
  have hmass : 0 < plantingTupleWeight Q U := Finset.prod_pos fun i _ => hq (U i)
  let a := plantingTupleWeight Q U * (-(F (List.ofFn U) + 2 * B)) ^ 2
  have ha : 0 < a := mul_pos hmass (pow_pos (by linarith only [hbad]) _)
  let C := (2 * L ^ 2) * (∑' x, Q.mass x * (ℓ x) ^ 2) + 2 * (L * Q.meanLength + 2 * K) ^ 2
  have hvar (n : ℕ) := replacementVariance_iid Q hℓ hLength F hF n L K hL hK hreplace
  have hlow (n : ℕ) : ((n / p : ℕ) : ℝ) * a ≤ returnVarianceAt Q F n :=
    returnVarianceAt_lower_of_bad_window Q hℓ F hF hsub B hE (fun i => (hvar i).1) U hmass hbad n
  have hpos := normalizedVariance_liminf_pos (returnVarianceAt Q F) p hp a C ha hlow
    (fun n => (hvar n).2)
  rw [hzero] at hpos
  exact (lt_irrefl _) hpos


end Agafonov.Algthermo.Energy
