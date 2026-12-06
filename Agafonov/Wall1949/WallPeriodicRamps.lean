module
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Periodic interval ramps

For the converse part of the Weyl criterion quoted in D. D. Wall,
*Normal Numbers* (1949), Section 2, a half-open interval indicator
admits continuous periodic upper and lower bounds whose integrals
approach the length of the interval.
-/

namespace Agafonov.Wall1949

open Set

/-- A continuous trapezoid, with slopes of width `δ` at its endpoints. -/
private noncomputable def wallRamp (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ)))

private theorem wallRamp_continuous (a b δ : ℝ) :
    Continuous (wallRamp a b δ) := by
  unfold wallRamp
  fun_prop

private theorem wallRamp_nonneg (a b δ x : ℝ) :
    0 ≤ wallRamp a b δ x := by
  unfold wallRamp
  exact le_max_left _ _

private theorem wallRamp_le_one (a b δ x : ℝ) :
    wallRamp a b δ x ≤ 1 := by
  unfold wallRamp
  exact max_le zero_le_one (min_le_left _ _)

private theorem wallRamp_zero_left (a b δ x : ℝ)
    (hδ : 0 < δ) (hx : x ≤ a) :
    wallRamp a b δ x = 0 := by
  have hquot : (x - a) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  unfold wallRamp
  apply le_antisymm
  · exact max_le le_rfl
      ((min_le_right _ _).trans ((min_le_left _ _).trans hquot))
  · exact le_max_left _ _

private theorem wallRamp_zero_right (a b δ x : ℝ)
    (hδ : 0 < δ) (hx : b ≤ x) :
    wallRamp a b δ x = 0 := by
  have hquot : (b - x) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  unfold wallRamp
  apply le_antisymm
  · exact max_le le_rfl
      ((min_le_right _ _).trans ((min_le_right _ _).trans hquot))
  · exact le_max_left _ _

private theorem wallRamp_eq_one (a b δ x : ℝ)
    (hδ : 0 < δ) (hleft : a + δ ≤ x) (hright : x ≤ b - δ) :
    wallRamp a b δ x = 1 := by
  have hl : (1 : ℝ) ≤ (x - a) / δ :=
    (le_div_iff₀ hδ).2 (by linarith)
  have hr : (1 : ℝ) ≤ (b - x) / δ :=
    (le_div_iff₀ hδ).2 (by linarith)
  have hm : (1 : ℝ) ≤ min ((x - a) / δ) ((b - x) / δ) :=
    le_min hl hr
  unfold wallRamp
  rw [min_eq_left hm]
  norm_num

private theorem wallRamp_endpoints (a b δ : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ) :
    wallRamp a b δ 0 = wallRamp a b δ 1 := by
  rw [wallRamp_zero_left a b δ 0 hδ ha,
    wallRamp_zero_right a b δ 1 hδ hb]

/-- A trapezoid that vanishes at both endpoints becomes continuous
after composition with the fractional-part map. -/
private theorem wallRamp_fract_continuous (a b δ : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ) :
    Continuous (fun y : ℝ => wallRamp a b δ (Int.fract y)) := by
  simpa only [Function.comp_def] using
    ((wallRamp_continuous a b δ).continuousOn.comp_fract''
      (wallRamp_endpoints a b δ ha hb hδ))

/-- A unit-interval integral is unchanged by fractional-part composition
when the two endpoint values agree. -/
private theorem wallIntegral_fract (h : ℝ → ℝ)
    (hend : h 0 = h 1) :
    (∫ y in (0 : ℝ)..1, h (Int.fract y)) =
      ∫ y in (0 : ℝ)..1, h y := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  by_cases hlast : y = 1
  · subst y
    simpa only [Int.fract_one] using hend
  · have hlt : y < 1 := lt_of_le_of_ne hy.2 hlast
    show h (Int.fract y) = h y
    rw [Int.fract_eq_self.2 ⟨hy.1, hlt⟩]

/-- A trapezoid loses at most two ramp widths from the length
of its supporting interval. -/
private theorem wallRamp_integral_lower (a b δ : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ) :
    b - a - 2 * δ ≤ ∫ x in (0 : ℝ)..1, wallRamp a b δ x := by
  by_cases hshort : b - a ≤ 2 * δ
  · have hnonneg :
        0 ≤ ∫ x in (0 : ℝ)..1, wallRamp a b δ x :=
      intervalIntegral.integral_nonneg zero_le_one
        (fun x _ => wallRamp_nonneg a b δ x)
    linarith
  · have hwide : 2 * δ < b - a := lt_of_not_ge hshort
    have hinner : a + δ ≤ b - δ := by linarith
    have hfirst : (0 : ℝ) ≤ a + δ := by linarith
    have hlast : b - δ ≤ (1 : ℝ) := by linarith
    have hmiddle :
        (∫ x in (a + δ)..(b - δ), wallRamp a b δ x) =
          b - a - 2 * δ := by
      calc
        (∫ x in (a + δ)..(b - δ), wallRamp a b δ x) =
            ∫ _ in (a + δ)..(b - δ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hinner] at hx
          exact wallRamp_eq_one a b δ x hδ hx.1 hx.2
        _ = b - a - 2 * δ := by
          calc
            (∫ _ in (a + δ)..(b - δ), (1 : ℝ)) =
                b - δ - (a + δ) := by
                  simp [intervalIntegral.integral_const]
            _ = b - a - 2 * δ := by ring
    have hmono :
        (∫ x in (a + δ)..(b - δ), wallRamp a b δ x) ≤
          ∫ x in (0 : ℝ)..1, wallRamp a b δ x := by
      apply intervalIntegral.integral_mono_interval hfirst hinner hlast
      · exact Filter.Eventually.of_forall
          (fun x : ℝ => wallRamp_nonneg a b δ x)
      · exact (wallRamp_continuous a b δ).intervalIntegrable 0 1
    calc
      b - a - 2 * δ =
          (∫ x in (a + δ)..(b - δ), wallRamp a b δ x) :=
        hmiddle.symm
      _ ≤ ∫ x in (0 : ℝ)..1, wallRamp a b δ x := hmono

/-- Integrating the upper ramp amounts to subtracting the two
trapezoids placed inside the complementary intervals. -/
private theorem wallUpper_integral (u v δ : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hδ : 0 < δ) :
    (∫ y in (0 : ℝ)..1,
      ((1 : ℝ) - wallRamp 0 u δ (Int.fract y) -
        wallRamp v 1 δ (Int.fract y))) =
      (1 : ℝ) -
        (∫ y in (0 : ℝ)..1, wallRamp 0 u δ y) -
        (∫ y in (0 : ℝ)..1, wallRamp v 1 δ y) := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
      MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hl : IntervalIntegrable
      (fun y : ℝ => wallRamp 0 u δ (Int.fract y))
      MeasureTheory.volume 0 1 :=
    (wallRamp_fract_continuous 0 u δ le_rfl (huv.trans hv)
      hδ).intervalIntegrable 0 1
  have hr : IntervalIntegrable
      (fun y : ℝ => wallRamp v 1 δ (Int.fract y))
      MeasureTheory.volume 0 1 :=
    (wallRamp_fract_continuous v 1 δ (hu.trans huv)
      le_rfl hδ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hc.sub hl) hr,
    intervalIntegral.integral_sub hc hl,
    wallIntegral_fract (wallRamp 0 u δ)
      (wallRamp_endpoints 0 u δ le_rfl (huv.trans hv) hδ),
    wallIntegral_fract (wallRamp v 1 δ)
      (wallRamp_endpoints v 1 δ (hu.trans huv) le_rfl hδ)]
  simp

open Classical in
/-- Wall (1949), Section 2, converse Weyl criterion:
continuous one-periodic linear ramps sandwich every half-open
interval indicator, with integrals arbitrarily close to its length. -/
theorem wall_interval_ramp_sandwich (u v η : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) (hη : 0 < η) :
    ∃ gl gu : ℝ → ℝ,
      Continuous gl ∧ Continuous gu ∧
      Function.Periodic gl 1 ∧ Function.Periodic gu 1 ∧
      (∀ y : ℝ, gl y ≤ if u ≤ Int.fract y ∧ Int.fract y < v then 1 else 0) ∧
      (∀ y : ℝ, (if u ≤ Int.fract y ∧ Int.fract y < v then (1 : ℝ) else 0) ≤ gu y) ∧
      v - u - η ≤ ∫ y in (0 : ℝ)..1, gl y ∧
      (∫ y in (0 : ℝ)..1, gu y) ≤ v - u + η := by
  let δ : ℝ := min (η / 4) (1 / 4)
  have hδ : 0 < δ := by
    change (0 : ℝ) < min (η / 4) (1 / 4)
    apply lt_min
    · exact div_pos hη (by norm_num)
    · norm_num
  have hfour : 4 * δ ≤ η := by
    have hbound : δ ≤ η / 4 := by
      dsimp [δ]
      exact min_le_left _ _
    linarith
  let gl : ℝ → ℝ :=
    fun y => wallRamp u v δ (Int.fract y)
  let gu : ℝ → ℝ :=
    fun y => (1 : ℝ) - wallRamp 0 u δ (Int.fract y) -
      wallRamp v 1 δ (Int.fract y)
  have hgl : Continuous gl := by
    change Continuous (fun y : ℝ => wallRamp u v δ (Int.fract y))
    exact wallRamp_fract_continuous u v δ hu hv hδ
  have hgu : Continuous gu := by
    change Continuous (fun y : ℝ => (1 : ℝ) -
      wallRamp 0 u δ (Int.fract y) -
      wallRamp v 1 δ (Int.fract y))
    exact (continuous_const.sub
      (wallRamp_fract_continuous 0 u δ le_rfl
        (huv.trans hv) hδ)).sub
      (wallRamp_fract_continuous v 1 δ (hu.trans huv) le_rfl hδ)
  refine ⟨gl, gu, hgl, hgu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    change wallRamp u v δ (Int.fract (y + 1)) =
      wallRamp u v δ (Int.fract y)
    rw [Int.fract_add_one]
  · intro y
    change (1 : ℝ) - wallRamp 0 u δ (Int.fract (y + 1)) -
      wallRamp v 1 δ (Int.fract (y + 1)) =
      (1 : ℝ) - wallRamp 0 u δ (Int.fract y) -
      wallRamp v 1 δ (Int.fract y)
    rw [Int.fract_add_one]
  · intro y
    change wallRamp u v δ (Int.fract y) ≤
      if u ≤ Int.fract y ∧ Int.fract y < v then (1 : ℝ) else 0
    by_cases hi : u ≤ Int.fract y ∧ Int.fract y < v
    · rw [ite_eq_left hi]
      exact wallRamp_le_one u v δ (Int.fract y)
    · rw [ite_eq_right hi]
      by_cases hpos : u ≤ Int.fract y
      · have hright : v ≤ Int.fract y := by
          by_contra hn
          exact hi ⟨hpos, lt_of_not_ge hn⟩
        rw [wallRamp_zero_right u v δ (Int.fract y) hδ hright]
      · have hleft : Int.fract y ≤ u := (lt_of_not_ge hpos).le
        rw [wallRamp_zero_left u v δ (Int.fract y) hδ hleft]
  · intro y
    change (if u ≤ Int.fract y ∧ Int.fract y < v then (1 : ℝ) else 0) ≤
      (1 : ℝ) - wallRamp 0 u δ (Int.fract y) -
        wallRamp v 1 δ (Int.fract y)
    by_cases hi : u ≤ Int.fract y ∧ Int.fract y < v
    · rw [ite_eq_left hi,
        wallRamp_zero_right 0 u δ (Int.fract y) hδ hi.1,
        wallRamp_zero_left v 1 δ (Int.fract y) hδ hi.2.le]
      norm_num
    · rw [ite_eq_right hi]
      by_cases hleft : Int.fract y ≤ u
      · have hright : Int.fract y ≤ v := hleft.trans huv
        rw [wallRamp_zero_left v 1 δ (Int.fract y) hδ hright]
        have hb := wallRamp_le_one 0 u δ (Int.fract y)
        linarith
      · have hright : u ≤ Int.fract y := (lt_of_not_ge hleft).le
        rw [wallRamp_zero_right 0 u δ (Int.fract y) hδ hright]
        have hb := wallRamp_le_one v 1 δ (Int.fract y)
        linarith
  · have heq :
        (∫ y in (0 : ℝ)..1, gl y) =
          ∫ y in (0 : ℝ)..1, wallRamp u v δ y :=
      wallIntegral_fract (wallRamp u v δ)
        (wallRamp_endpoints u v δ hu hv hδ)
    rw [heq]
    have hb := wallRamp_integral_lower u v δ hu hv hδ
    linarith
  · change (∫ y in (0 : ℝ)..1,
      ((1 : ℝ) - wallRamp 0 u δ (Int.fract y) -
        wallRamp v 1 δ (Int.fract y))) ≤ v - u + η
    rw [wallUpper_integral u v δ hu huv hv hδ]
    have hl := wallRamp_integral_lower 0 u δ le_rfl (huv.trans hv) hδ
    have hr := wallRamp_integral_lower v 1 δ (hu.trans huv) le_rfl hδ
    linarith

end Agafonov.Wall1949
