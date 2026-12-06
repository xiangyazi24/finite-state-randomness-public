module
public import Agafonov.Wall1949.WallRealFoundations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Nested closed cores in Wall's construction

Wall (1949), Theorem 4, constructs a real number `ξ > 1` such that `α ξ^n`
lies, modulo one, in a prescribed interval of length `ε` for every `n`. The
key step builds strictly nested closed intervals `[ξ_n, η_n]` whose `n`-th
powers, scaled by `α`, land in the interior cores
`[a_n + δ_n + ε/4, a_n + δ_n + 3ε/4]` of the prescribed intervals, with an
explicit power-decay bound on their diameters. The exported theorem is
`wall_closed_core_exists`.
-/

namespace Agafonov.Wall1949

/-- The positive real root used in the closed-core construction of
Wall (1949), Theorem 4. -/
private noncomputable def wallRoot (n : ℕ) (x : ℝ) : ℝ :=
  x ^ ((n : ℝ)⁻¹)

private theorem wallRoot_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < wallRoot n x := by
  unfold wallRoot
  exact Real.rpow_pos_of_pos hx _

private theorem wallRoot_pow (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hn : n ≠ 0) :
    (wallRoot n x) ^ n = x := by
  unfold wallRoot
  exact Real.rpow_inv_natCast_pow hx hn

/-- An interior value core of width ε/2, with enough multiplicative
reserve for the next step of Wall (1949), Theorem 4. -/
private structure ClosedCore (α ε : ℝ) (δ : ℕ → ℝ) (n : ℕ) where
  a : ℤ
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ a
  gt_one : 1 < lo
  proper : lo < hi
  lo_value : α * lo ^ n = (a : ℝ) + δ n + ε / 4
  hi_value : α * hi ^ n = (a : ℝ) + δ n + 3 * ε / 4
  reserve : 1 + ε / 2 < lo * (ε / 2)

/-- The initial trimmed interval; the strengthened initial threshold
retains the reserve after trimming. Wall (1949), Theorem 4. -/
private noncomputable def wallFirstCore
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n ∧ δ n + ε ≤ 1)
    (aFirst : ℕ)
    (haFirst : α * (1 + 2 / ε) < (aFirst : ℝ)) :
    ClosedCore α ε δ 1 := by
  let x : ℝ := ((aFirst : ℝ) + δ 1 + ε / 4) / α
  let y : ℝ := ((aFirst : ℝ) + δ 1 + 3 * ε / 4) / α
  have hx : α * x = (aFirst : ℝ) + δ 1 + ε / 4 := by
    dsimp [x]
    field_simp [ne_of_gt hα]
  have hy : α * y = (aFirst : ℝ) + δ 1 + 3 * ε / 4 := by
    dsimp [y]
    field_simp [ne_of_gt hα]
  have hxLower : 1 + 2 / ε < x := by
    apply lt_of_mul_lt_mul_left _ hα.le
    rw [hx]
    have hd := (hδ 1 (by omega)).1
    linarith [haFirst, hε]
  have hxOne : 1 < x := by
    have hdiv : 0 < 2 / ε := div_pos (by norm_num) hε
    linarith
  have hxy : x < y := by
    apply lt_of_mul_lt_mul_left _ hα.le
    rw [hx, hy]
    linarith [hε]
  have hreserve : 1 + ε / 2 < x * (ε / 2) := by
    have hhalf : 0 < ε / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hxLower hhalf
    have hident : (1 + 2 / ε) * (ε / 2) = 1 + ε / 2 := by
      (field_simp [ne_of_gt hε]; ring)
    rw [hident] at hmul
    exact hmul
  refine {
    a := (aFirst : ℤ)
    lo := x
    hi := y
    nonneg := ?_
    gt_one := hxOne
    proper := hxy
    lo_value := ?_
    hi_value := ?_
    reserve := hreserve
  }
  · exact_mod_cast (Nat.zero_le aFirst)
  · simpa only [pow_one, Int.cast_natCast] using hx
  · simpa only [pow_one, Int.cast_natCast] using hy

/-- The image width of a value core is exactly ε/2.
Wall (1949), Theorem 4, in the closed-core form. -/
private theorem wallCore_value_width
    {α ε : ℝ} {δ : ℕ → ℝ} {n : ℕ}
    (s : ClosedCore α ε δ n) :
    α * (s.hi ^ n - s.lo ^ n) = ε / 2 := by
  calc
    α * (s.hi ^ n - s.lo ^ n) =
        α * s.hi ^ n - α * s.lo ^ n := by ring
    _ = ε / 2 := by
      rw [s.hi_value, s.lo_value]
      ring

/-- The next-power image has width strictly greater than 1 + ε/2.
This is the reserve calculation in Wall (1949), Theorem 4. -/
private theorem wallCore_next_width
    {α ε : ℝ} (hα : 0 < α)
    {δ : ℕ → ℝ} {n : ℕ}
    (s : ClosedCore α ε δ n) :
    1 + ε / 2 <
      α * s.hi ^ (n + 1) - α * s.lo ^ (n + 1) := by
  have hhi : 0 < s.hi := (zero_lt_one.trans s.gt_one).trans s.proper
  have htail : 0 < α * (s.hi - s.lo) * s.hi ^ n :=
    mul_pos (mul_pos hα (sub_pos.mpr s.proper)) (pow_pos hhi n)
  have hidentity :
      α * s.hi ^ (n + 1) - α * s.lo ^ (n + 1) =
        s.lo * (ε / 2) + α * (s.hi - s.lo) * s.hi ^ n := by
    rw [← wallCore_value_width s]
    rw [pow_succ s.hi n, pow_succ s.lo n]
    ring
  rw [hidentity]
  linarith [s.reserve, htail]

/-- Choose a nonnegative integer translate whose trimmed value core
is strictly inside a next-power image. Wall (1949), Theorem 4. -/
private theorem wallInteger_fit
    (U V d ε : ℝ) (hU : 0 < U)
    (hε : 0 < ε)
    (hd : 0 ≤ d ∧ d + ε ≤ 1)
    (hwide : 1 + ε / 2 < V - U) :
    ∃ b : ℤ, 0 ≤ b ∧
      U < (b : ℝ) + d + ε / 4 ∧
      (b : ℝ) + d + 3 * ε / 4 < V := by
  let h : ℝ := U - d - ε / 4
  let b : ℤ := ⌊h⌋ + 1
  have hhgt : (-1 : ℝ) < h := by
    dsimp [h]
    linarith [hU, hε, hd.2]
  have hfloor : (-1 : ℤ) ≤ ⌊h⌋ :=
    (Int.le_floor).mpr (by exact_mod_cast le_of_lt hhgt)
  have hbNonneg : 0 ≤ b := by
    dsimp [b]
    omega
  have hbLower : h < (b : ℝ) := by
    simpa only [b, Int.cast_add, Int.cast_one] using
      ((Int.floor_le_iff).mp (le_refl (⌊h⌋)))
  have hbUpper : (b : ℝ) ≤ h + 1 := by
    simpa only [b, Int.cast_add, Int.cast_one] using
      (add_le_add (Int.floor_le h) (le_refl (1 : ℝ)))
  refine ⟨b, hbNonneg, ?_, ?_⟩
  · dsimp [h] at hbLower
    linarith
  · dsimp [h] at hbUpper
    linarith

/-- A positive power is strictly order-reflecting on nonnegative reals.
Used to translate strict image inequalities into strict root nesting. -/
private theorem wall_lt_of_pow_lt
    (α : ℝ) (hα : 0 < α) (n : ℕ) (hn : 0 < n)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : α * x ^ n < α * y ^ n) : x < y := by
  have hp : x ^ n < y ^ n := lt_of_mul_lt_mul_left h hα.le
  have hr : x ^ (n : ℝ) < y ^ (n : ℝ) := by
    simpa only [Real.rpow_natCast] using hp
  exact (Real.rpow_lt_rpow_iff hx hy (Nat.cast_pos.mpr hn)).mp hr

/-- Extend one closed core to a strictly internal closed core.
Wall (1949), Theorem 4, repaired closed-core construction. -/
private theorem wallCore_extend
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ j : ℕ, 1 ≤ j → 0 ≤ δ j ∧ δ j + ε ≤ 1)
    (n : ℕ) (s : ClosedCore α ε δ n) :
    ∃ t : ClosedCore α ε δ (n + 1),
      s.lo < t.lo ∧ t.hi < s.hi := by
  let U : ℝ := α * s.lo ^ (n + 1)
  let V : ℝ := α * s.hi ^ (n + 1)
  have hloPos : 0 < s.lo := zero_lt_one.trans s.gt_one
  have hhiPos : 0 < s.hi := hloPos.trans s.proper
  have hUpos : 0 < U := mul_pos hα (pow_pos hloPos _)
  have hwide : 1 + ε / 2 < V - U := wallCore_next_width hα s
  obtain ⟨b, hb, hLow, hHigh⟩ :=
    wallInteger_fit U V (δ (n + 1)) ε hUpos hε
      (hδ (n + 1) (by omega)) hwide
  have htargets :
      (b : ℝ) + δ (n + 1) + ε / 4 <
        (b : ℝ) + δ (n + 1) + 3 * ε / 4 := by
    linarith [hε]
  let X : ℝ := ((b : ℝ) + δ (n + 1) + ε / 4) / α
  let Y : ℝ := ((b : ℝ) + δ (n + 1) + 3 * ε / 4) / α
  have hXpos : 0 < X := div_pos (hUpos.trans hLow) hα
  have hYpos : 0 < Y :=
    div_pos ((hUpos.trans hLow).trans htargets) hα
  let x : ℝ := wallRoot (n + 1) X
  let y : ℝ := wallRoot (n + 1) Y
  have hxPos : 0 < x := wallRoot_pos (n + 1) hXpos
  have hyPos : 0 < y := wallRoot_pos (n + 1) hYpos
  have hxPower :
      α * x ^ (n + 1) = (b : ℝ) + δ (n + 1) + ε / 4 := by
    change α * (wallRoot (n + 1) X) ^ (n + 1) =
      (b : ℝ) + δ (n + 1) + ε / 4
    rw [wallRoot_pow (n + 1) X hXpos.le (by omega)]
    dsimp [X]
    field_simp [ne_of_gt hα]
  have hyPower :
      α * y ^ (n + 1) = (b : ℝ) + δ (n + 1) + 3 * ε / 4 := by
    change α * (wallRoot (n + 1) Y) ^ (n + 1) =
      (b : ℝ) + δ (n + 1) + 3 * ε / 4
    rw [wallRoot_pow (n + 1) Y hYpos.le (by omega)]
    dsimp [Y]
    field_simp [ne_of_gt hα]
  have hxGreater : s.lo < x := by
    apply wall_lt_of_pow_lt α hα (n + 1) (by omega)
      hloPos.le hxPos.le
    rw [hxPower]
    exact hLow
  have hxy : x < y := by
    apply wall_lt_of_pow_lt α hα (n + 1) (by omega)
      hxPos.le hyPos.le
    rw [hxPower, hyPower]
    exact htargets
  have hySmaller : y < s.hi := by
    apply wall_lt_of_pow_lt α hα (n + 1) (by omega)
      hyPos.le hhiPos.le
    rw [hyPower]
    exact hHigh
  have hreserve : 1 + ε / 2 < x * (ε / 2) := by
    have hhalf : 0 < ε / 2 := by positivity
    exact s.reserve.trans (mul_lt_mul_of_pos_right hxGreater hhalf)
  let t : ClosedCore α ε δ (n + 1) := {
    a := b
    lo := x
    hi := y
    nonneg := hb
    gt_one := s.gt_one.trans hxGreater
    proper := hxy
    lo_value := hxPower
    hi_value := hyPower
    reserve := hreserve
  }
  exact ⟨t, hxGreater, hySmaller⟩

/-- A recursively chosen chain of closed cores, indexed from stage one.
Wall (1949), Theorem 4. -/
private noncomputable def wallCores
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ j : ℕ, 1 ≤ j → 0 ≤ δ j ∧ δ j + ε ≤ 1)
    (aFirst : ℕ)
    (haFirst : α * (1 + 2 / ε) < (aFirst : ℝ)) :
    (k : ℕ) → ClosedCore α ε δ (k + 1)
  | 0 => wallFirstCore α ε hα hε δ hδ aFirst haFirst
  | k + 1 =>
      (wallCore_extend α ε hα hε δ hδ (k + 1)
        (wallCores α ε hα hε δ hδ aFirst haFirst k)).choose

private theorem wallCores_step
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ j : ℕ, 1 ≤ j → 0 ≤ δ j ∧ δ j + ε ≤ 1)
    (aFirst : ℕ)
    (haFirst : α * (1 + 2 / ε) < (aFirst : ℝ))
    (k : ℕ) :
    (wallCores α ε hα hε δ hδ aFirst haFirst k).lo <
      (wallCores α ε hα hε δ hδ aFirst haFirst (k + 1)).lo ∧
    (wallCores α ε hα hε δ hδ aFirst haFirst (k + 1)).hi <
      (wallCores α ε hα hε δ hδ aFirst haFirst k).hi := by
  exact (wallCore_extend α ε hα hε δ hδ (k + 1)
    (wallCores α ε hα hε δ hδ aFirst haFirst k)).choose_spec

private theorem wallCores_left_base
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ j : ℕ, 1 ≤ j → 0 ≤ δ j ∧ δ j + ε ≤ 1)
    (aFirst : ℕ)
    (haFirst : α * (1 + 2 / ε) < (aFirst : ℝ))
    (k : ℕ) :
    (wallCores α ε hα hε δ hδ aFirst haFirst 0).lo ≤
      (wallCores α ε hα hε δ hδ aFirst haFirst k).lo := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      exact ih.trans
        (wallCores_step α ε hα hε δ hδ aFirst haFirst k).1.le

/-- For 0 ≤ x ≤ y, the secant slope of the (k+1)-st power is at
least (k+1)x^k. This supplies the explicit diameter bound in
Wall (1949), Theorem 4. -/
private theorem wall_pow_slope (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * x ^ k * (y - x) ≤
        y ^ (k + 1) - x ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hpow : 0 ≤ y ^ (k + 1) - x ^ (k + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hx hxy (k + 1))
      have hbound :
          ((k + 1 : ℕ) : ℝ) * x ^ k * (y - x) * x ≤
            (y ^ (k + 1) - x ^ (k + 1)) * y := by
        calc
          ((k + 1 : ℕ) : ℝ) * x ^ k * (y - x) * x ≤
              (y ^ (k + 1) - x ^ (k + 1)) * x :=
            mul_le_mul_of_nonneg_right ih hx
          _ ≤ (y ^ (k + 1) - x ^ (k + 1)) * y :=
            mul_le_mul_of_nonneg_left hxy hpow
      calc
        ((k + 1 + 1 : ℕ) : ℝ) * x ^ (k + 1) * (y - x) =
            ((k + 1 : ℕ) : ℝ) * x ^ k * (y - x) * x +
              x ^ (k + 1) * (y - x) := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ]
          ring
        _ ≤ (y ^ (k + 1) - x ^ (k + 1)) * y +
              x ^ (k + 1) * (y - x) :=
          add_le_add hbound le_rfl
        _ = y ^ (k + 1 + 1) - x ^ (k + 1 + 1) := by
          rw [pow_succ y (k + 1), pow_succ x (k + 1)]
          ring

/-- Wall (1949), Theorem 4: existence of strictly nested closed
interior cores. Their endpoints carry a fixed ε/4 margin within the
original prescribed intervals, and their diameters have the displayed
power-decay bound. -/
theorem wall_closed_core_exists
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n ∧ δ n + ε ≤ 1)
    (aFirst : ℕ)
    (haFirst : α * (1 + 2 / ε) < (aFirst : ℝ)) :
    ∃ (a : ℕ → ℤ) (ξ η : ℕ → ℝ),
      a 1 = (aFirst : ℤ) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ a n ∧
        1 < ξ n ∧ ξ n < η n ∧
        α * (ξ n) ^ n =
          (a n : ℝ) + δ n + ε / 4 ∧
        α * (η n) ^ n =
          (a n : ℝ) + δ n + 3 * ε / 4 ∧
        ξ n < ξ (n + 1) ∧ η (n + 1) < η n) ∧
      (∀ n : ℕ, 1 ≤ n →
        η n - ξ n ≤
          ε / (2 * α * (n : ℝ) * (ξ 1) ^ (n - 1))) := by
  let c : (k : ℕ) → ClosedCore α ε δ (k + 1) :=
    wallCores α ε hα hε δ hδ aFirst haFirst
  let a : ℕ → ℤ := fun n => (c (n - 1)).a
  let ξ : ℕ → ℝ := fun n => (c (n - 1)).lo
  let η : ℕ → ℝ := fun n => (c (n - 1)).hi
  refine ⟨a, ξ, η, ?_, ?_, ?_⟩
  · change (c 0).a = (aFirst : ℤ)
    simp only [c, wallCores, wallFirstCore]
  · intro n hn
    have hindex : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hnext : n + 1 - 1 = n := by omega
    have hstep :=
      wallCores_step α ε hα hε δ hδ aFirst haFirst (n - 1)
    refine ⟨(c (n - 1)).nonneg,
      (c (n - 1)).gt_one, (c (n - 1)).proper, ?_, ?_, ?_, ?_⟩
    · change α * (c (n - 1)).lo ^ n =
        ((c (n - 1)).a : ℝ) + δ n + ε / 4
      simpa only [hindex] using (c (n - 1)).lo_value
    · change α * (c (n - 1)).hi ^ n =
        ((c (n - 1)).a : ℝ) + δ n + 3 * ε / 4
      simpa only [hindex] using (c (n - 1)).hi_value
    · change (c (n - 1)).lo < (c (n + 1 - 1)).lo
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hstep.1
    · change (c (n + 1 - 1)).hi < (c (n - 1)).hi
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hstep.2
  · intro n hn
    have hindex : n - 1 + 1 = n := Nat.sub_add_cancel hn
    let s := c (n - 1)
    have hloPos : 0 < s.lo := zero_lt_one.trans s.gt_one
    have hwidth : α * (s.hi ^ n - s.lo ^ n) = ε / 2 := by
      simpa only [hindex] using wallCore_value_width s
    have hslope :
        (n : ℝ) * s.lo ^ (n - 1) * (s.hi - s.lo) ≤
          s.hi ^ n - s.lo ^ n := by
      simpa only [hindex] using
        wall_pow_slope s.lo s.hi hloPos.le s.proper.le (n - 1)
    have hbase : (c 0).lo ≤ s.lo :=
      wallCores_left_base α ε hα hε δ hδ aFirst haFirst (n - 1)
    have hpow : (c 0).lo ^ (n - 1) ≤ s.lo ^ (n - 1) :=
      pow_le_pow_left₀ (zero_lt_one.trans (c 0).gt_one).le hbase (n - 1)
    have hcoeff :
        (n : ℝ) * (c 0).lo ^ (n - 1) * (s.hi - s.lo) ≤
          s.hi ^ n - s.lo ^ n := by
      calc
        (n : ℝ) * (c 0).lo ^ (n - 1) * (s.hi - s.lo) ≤
            (n : ℝ) * s.lo ^ (n - 1) * (s.hi - s.lo) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n))
            (sub_nonneg.mpr s.proper.le)
        _ ≤ s.hi ^ n - s.lo ^ n := hslope
    have hmul :
        α * ((n : ℝ) * (c 0).lo ^ (n - 1) * (s.hi - s.lo)) ≤
          α * (s.hi ^ n - s.lo ^ n) :=
      mul_le_mul_of_nonneg_left hcoeff hα.le
    have hbound :
        (s.hi - s.lo) *
            (2 * α * (n : ℝ) * (c 0).lo ^ (n - 1)) ≤ ε := by
      calc
        (s.hi - s.lo) *
            (2 * α * (n : ℝ) * (c 0).lo ^ (n - 1)) =
            2 * (α * ((n : ℝ) * (c 0).lo ^ (n - 1) *
              (s.hi - s.lo))) := by ring
        _ ≤ 2 * (α * (s.hi ^ n - s.lo ^ n)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = ε := by rw [hwidth]; ring
    have hnPos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (by omega)
    have hbasePos : 0 < (c 0).lo :=
      zero_lt_one.trans (c 0).gt_one
    have hdenPos :
        0 < 2 * α * (n : ℝ) * (c 0).lo ^ (n - 1) := by
      positivity
    have hresult :
        s.hi - s.lo ≤
          ε / (2 * α * (n : ℝ) * (c 0).lo ^ (n - 1)) :=
      (le_div_iff₀ hdenPos).mpr hbound
    change s.hi - s.lo ≤
      ε / (2 * α * (n : ℝ) * (c 0).lo ^ (n - 1))
    exact hresult


end Agafonov.Wall1949
