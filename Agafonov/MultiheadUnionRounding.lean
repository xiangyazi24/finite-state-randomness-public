import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Rational rounding and capital budgets for Theorem 7.1
Huang--Li--Lutz--Lutz, *Multi-Head Finite-State Dimension*,
arXiv:2509.22912v2, Theorem 7.1 and Appendix C.
The corrected budget induction follows
docs/multihead/D-signed-union-7.1.md, especially its capital
identity and zero-denominator argument. All statements are
arithmetic; no automata or measure theory occur.
-/
namespace Agafonov.MultiheadUnionRounding
/-- Number of available grid intervals. -/
def D (r : ℕ) : ℕ := 2 ^ r
/-- Rational rounding loss and its real counterpart. -/
def lossFactor (r : ℕ) : ℚ := 1 - 2 / (D r : ℚ)
noncomputable def lossFactorReal (r : ℕ) : ℝ := 1 - 2 / (D r : ℝ)
theorem D_pos (r : ℕ) : 0 < D r := pow_pos (by norm_num) _
theorem D_half (r : ℕ) (hr : 1 ≤ r) :
    D r = 2 * 2 ^ (r - 1) := by
  have h : r - 1 + 1 = r := Nat.sub_add_cancel hr
  calc
    D r = 2 ^ (r - 1 + 1) := by rw [h]; rfl
    _ = 2 * 2 ^ (r - 1) := by rw [pow_succ]; ring
theorem D_even (r : ℕ) (hr : 2 ≤ r) : Even (D r) := by
  refine ⟨2 ^ (r - 1), ?_⟩
  rw [D_half r (by omega)]
  omega
theorem D_ge_four (r : ℕ) (hr : 2 ≤ r) : 4 ≤ D r := by
  have h : r - 2 + 2 = r := Nat.sub_add_cancel hr
  have he : D r = 4 * 2 ^ (r - 2) := by
    calc
      D r = 2 ^ (r - 2 + 2) := by rw [h]; rfl
      _ = 2 ^ (r - 2) * 2 ^ 2 := pow_add _ _ _
      _ = 4 * 2 ^ (r - 2) := by norm_num; ring
  have hp : 0 < 2 ^ (r - 2) := pow_pos (by norm_num) _
  omega
theorem lambdaReal_nonneg (r : ℕ) (hr : 2 ≤ r) :
    0 ≤ lossFactorReal r := by
  have hd : (4 : ℝ) ≤ (D r : ℝ) := by exact_mod_cast D_ge_four r hr
  have hp : (0 : ℝ) < (D r : ℝ) := by exact_mod_cast D_pos r
  have hf : (2 : ℝ) / (D r : ℝ) ≤ 1 :=
    (div_le_iff₀ hp).mpr (by linarith)
  dsimp [lossFactorReal]
  linarith
@[simp] theorem lossFactor_cast (r : ℕ) :
    ((lossFactor r : ℚ) : ℝ) = lossFactorReal r := by
  simp [lossFactor, lossFactorReal]
/-- Clamp a field value to the unit interval. -/
def clamp {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [DecidableLE α]
    (u : α) : α := max 0 (min 1 u)
private theorem clamp_bounds {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [DecidableLE α] (u : α) :
    0 ≤ clamp u ∧ clamp u ≤ 1 := by
  unfold clamp
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private theorem clamp_eq_self {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [DecidableLE α] (u : α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    clamp u = u := by
  simp [clamp, min_eq_right hu1, max_eq_right hu0]
/-- Grid index; ceiling is used below the midpoint, floor above it. -/
def roundNat {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorSemiring α] [DecidableLE α] (r : ℕ) (u : α) : ℕ :=
  let v := clamp u
  if v ≤ 1 / 2 then Nat.ceil ((D r : α) * v)
  else Nat.floor ((D r : α) * v)
theorem roundNat_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorSemiring α] [DecidableLE α] (r : ℕ) (u : α) :
    roundNat r u ≤ D r := by
  have hv := clamp_bounds u
  have hh : (D r : α) * clamp u ≤ (D r : α) := by
    calc
      _ ≤ (D r : α) * 1 :=
        mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg _)
      _ = _ := mul_one _
  change
    (if clamp u ≤ (1 / 2 : α) then Nat.ceil ((D r : α) * clamp u)
      else Nat.floor ((D r : α) * clamp u)) ≤ D r
  split_ifs
  · exact (Nat.ceil_le).mpr hh
  · exact Nat.floor_le_of_le hh
/-- Total finite-state allocation index for arbitrary rational input. -/
def roundIndex (r : ℕ) (u : ℚ) : Fin (D r + 1) :=
  ⟨roundNat r u, Nat.lt_succ_of_le (roundNat_le r u)⟩
/-- Rational rounding, executable by finite integer floor/ceiling. -/
def roundWeight (r : ℕ) (u : ℚ) : ℚ :=
  (roundNat r u : ℚ) / (D r : ℚ)
/-- Real counterpart for the purely analytic capital estimates. -/
noncomputable def Rreal (r : ℕ) (u : ℝ) : ℝ := by
  classical
  exact (roundNat r u : ℝ) / (D r : ℝ)
theorem roundIndex_value (r : ℕ) (u : ℚ) :
    ((roundIndex r u).val : ℚ) / (D r : ℚ) = roundWeight r u := rfl
private theorem roundCore_eq_if {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorSemiring α] [DecidableLE α] (r : ℕ)
    (u : α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (roundNat r u : α) / (D r : α) =
      if u ≤ 1 / 2 then
        (Nat.ceil ((D r : α) * u) : α) / (D r : α)
      else
        (Nat.floor ((D r : α) * u) : α) / (D r : α) := by
  have hc := clamp_eq_self u hu0 hu1
  change
    ((if clamp u ≤ (1 / 2 : α) then Nat.ceil ((D r : α) * clamp u)
      else Nat.floor ((D r : α) * clamp u) : ℕ) : α) / (D r : α) =
      if u ≤ 1 / 2 then
        (Nat.ceil ((D r : α) * u) : α) / (D r : α)
      else (Nat.floor ((D r : α) * u) : α) / (D r : α)
  rw [hc]
  by_cases hh : u ≤ (1 / 2 : α)
  · simp only [if_pos hh]
  · simp only [if_neg hh]
/-- Both rounded component weights dominate their unrounded shares. -/
private theorem roundCore_bounds {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorSemiring α] [DecidableLE α]
    (r : ℕ) (u : α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (roundNat r u : α) / (D r : α) ∧
      (roundNat r u : α) / (D r : α) ≤ 1 ∧
      (1 - 2 / (D r : α)) * u ≤
        (roundNat r u : α) / (D r : α) ∧
      (1 - 2 / (D r : α)) * (1 - u) ≤
        1 - (roundNat r u : α) / (D r : α) := by
  let z : α := (D r : α)
  have hz : 0 < z := by
    dsimp [z]
    exact_mod_cast D_pos r
  have hne : z ≠ 0 := ne_of_gt hz
  have hi : 0 ≤ z * u := mul_nonneg hz.le hu0
  have hcap : z * u ≤ z := by
    calc
      z * u ≤ z * 1 := mul_le_mul_of_nonneg_left hu1 hz.le
      _ = z := mul_one _
  have hfrac : 0 ≤ (2 : α) / z := div_nonneg (by norm_num) hz.le
  simp only [roundCore_eq_if r u hu0 hu1]
  by_cases hhalf : u ≤ (1 / 2 : α)
  · simp only [if_pos hhalf]
    have hn : Nat.ceil (z * u) ≤ D r := (Nat.ceil_le).mpr hcap
    have hceil : z * u ≤ (Nat.ceil (z * u) : α) := Nat.le_ceil _
    have hch : (Nat.ceil (z * u) : α) ≤ z * u + 1 :=
      (Nat.ceil_lt_add_one hi).le
    have hnonneg : 0 ≤ (Nat.ceil (z * u) : α) / z :=
      div_nonneg (Nat.cast_nonneg _) hz.le
    have hleone : (Nat.ceil (z * u) : α) / z ≤ 1 :=
      (div_le_iff₀ hz).mpr (by
        simpa only [one_mul] using
          (Nat.cast_le.mpr hn : (Nat.ceil (z * u) : α) ≤ z))
    have hule : u ≤ (Nat.ceil (z * u) : α) / z :=
      (le_div_iff₀ hz).mpr (by
        calc
          u * z = z * u := mul_comm _ _
          _ ≤ _ := hceil)
    have herr : (Nat.ceil (z * u) : α) / z ≤ u + 1 / z := by
      apply (div_le_iff₀ hz).mpr
      calc
        (Nat.ceil (z * u) : α) ≤ z * u + 1 := hch
        _ = (u + 1 / z) * z := by field_simp [hne]
    have hgeom : (1 : α) ≤ 2 * (1 - u) := by linarith
    have hslack : (1 : α) / z ≤ (2 / z) * (1 - u) := by
      calc
        (1 : α) / z = z⁻¹ * 1 := by ring
        _ ≤ z⁻¹ * (2 * (1 - u)) :=
          mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hz.le)
        _ = (2 / z) * (1 - u) := by ring
    have hright :
        (Nat.ceil (z * u) : α) / z ≤
          1 - (1 - 2 / z) * (1 - u) := by
      calc
        _ ≤ u + 1 / z := herr
        _ ≤ u + (2 / z) * (1 - u) := add_le_add le_rfl hslack
        _ = 1 - (1 - 2 / z) * (1 - u) := by ring
    refine ⟨hnonneg, hleone, ?_, ?_⟩
    · calc
        (1 - 2 / z) * u = u - (2 / z) * u := by ring
        _ ≤ u := sub_le_self _ (mul_nonneg hfrac hu0)
        _ ≤ _ := hule
    · calc
        (1 - 2 / z) * (1 - u) =
            1 - (1 - (1 - 2 / z) * (1 - u)) := by ring
        _ ≤ 1 - ((Nat.ceil (z * u) : α) / z) :=
          sub_le_sub_left hright 1
  · simp only [if_neg hhalf]
    have hlow : (Nat.floor (z * u) : α) ≤ z * u := Nat.floor_le hi
    have hhigh : z * u < (Nat.floor (z * u) : α) + 1 :=
      Nat.lt_floor_add_one _
    have hnonneg : 0 ≤ (Nat.floor (z * u) : α) / z :=
      div_nonneg (Nat.cast_nonneg _) hz.le
    have hleu : (Nat.floor (z * u) : α) / z ≤ u :=
      (div_le_iff₀ hz).mpr (by simpa only [mul_comm] using hlow)
    have herr : u - 1 / z ≤ (Nat.floor (z * u) : α) / z := by
      apply (le_div_iff₀ hz).mpr
      calc
        (u - 1 / z) * z = z * u - 1 := by field_simp [hne]
        _ ≤ (Nat.floor (z * u) : α) := by linarith
    have hgeom : (1 : α) ≤ 2 * u := by linarith
    have hslack : (1 : α) / z ≤ (2 / z) * u := by
      calc
        (1 : α) / z = z⁻¹ * 1 := by ring
        _ ≤ z⁻¹ * (2 * u) :=
          mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hz.le)
        _ = (2 / z) * u := by ring
    refine ⟨hnonneg, hleu.trans hu1, ?_, ?_⟩
    · calc
        (1 - 2 / z) * u = u - (2 / z) * u := by ring
        _ ≤ u - 1 / z := sub_le_sub_left hslack _
        _ ≤ _ := herr
    · calc
        (1 - 2 / z) * (1 - u) =
            (1 - u) - (2 / z) * (1 - u) := by ring
        _ ≤ 1 - u :=
          sub_le_self _ (mul_nonneg hfrac (sub_nonneg.mpr hu1))
        _ ≤ 1 - ((Nat.floor (z * u) : α) / z) :=
          sub_le_sub_left hleu 1
/-- Exact rational rounding inequalities. -/
theorem roundWeight_bounds (r : ℕ) (u : ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ roundWeight r u ∧ roundWeight r u ≤ 1 ∧
      lossFactor r * u ≤ roundWeight r u ∧
      lossFactor r * (1 - u) ≤ 1 - roundWeight r u :=
  roundCore_bounds r u hu0 hu1
/-- The same inequalities for real capital shares. -/
theorem Rreal_bounds (r : ℕ) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ Rreal r u ∧ Rreal r u ≤ 1 ∧
      lossFactorReal r * u ≤ Rreal r u ∧
      lossFactorReal r * (1 - u) ≤ 1 - Rreal r u := by
  classical
  exact roundCore_bounds r u hu0 hu1
/-- Real casts of both rational lower bounds. -/
theorem roundWeight_cast_bounds (r : ℕ) (u : ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((lossFactor r : ℚ) : ℝ) * (u : ℝ) ≤ (roundWeight r u : ℝ) ∧
      ((lossFactor r : ℚ) : ℝ) * (1 - (u : ℝ)) ≤ 1 - (roundWeight r u : ℝ) := by
  obtain ⟨_, _, hl, hr⟩ := roundWeight_bounds r u hu0 hu1
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hr
theorem roundWeight_zero (r : ℕ) : roundWeight r 0 = 0 := by
  rw [show roundWeight r 0 = (roundNat r (0 : ℚ) : ℚ) / (D r : ℚ) from rfl,
    roundCore_eq_if r (0 : ℚ) (by norm_num) (by norm_num)]
  simp
theorem roundWeight_one (r : ℕ) : roundWeight r 1 = 1 := by
  have hd : (D r : ℚ) ≠ 0 := by exact_mod_cast (D_pos r).ne'
  change (roundNat r (1 : ℚ) : ℚ) / (D r : ℚ) = 1
  rw [roundCore_eq_if r (1 : ℚ) (by norm_num) (by norm_num)]
  simp [Nat.floor_natCast, div_self hd]
theorem roundWeight_half (r : ℕ) (hr : 2 ≤ r) : roundWeight r (1 / 2) = 1 / 2 := by
  have hd : (D r : ℚ) ≠ 0 := by exact_mod_cast (D_pos r).ne'
  have hh : (D r : ℚ) * (1 / 2) = (2 ^ (r - 1) : ℕ) := by
    rw [D_half r (by omega)]
    push_cast
    ring
  change (roundNat r (1 / 2 : ℚ) : ℚ) / (D r : ℚ) = 1 / 2
  rw [roundCore_eq_if r (1 / 2 : ℚ) (by norm_num) (by norm_num)]
  simp only [if_pos le_rfl, hh, Nat.ceil_natCast]
  apply (div_eq_iff hd).mpr
  rw [D_half r (by omega)]
  push_cast
  ring
/-- A zero-denominator posterior is assigned one half. -/
def postCore {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [DecidableLT α]
    (a p1 p2 : α) : α :=
  let m := a * p1 + (1 - a) * p2
  if 0 < m then a * p1 / m else 1 / 2
def post (a p1 p2 : ℚ) : ℚ := postCore a p1 p2
noncomputable def postReal (a p1 p2 : ℝ) : ℝ := by
  classical
  exact postCore a p1 p2
private theorem postCore_bounds {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [DecidableLT α] (a p1 p2 : α)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    0 ≤ postCore a p1 p2 ∧ postCore a p1 p2 ≤ 1 := by
  let m := a * p1 + (1 - a) * p2
  have hleft : 0 ≤ a * p1 := mul_nonneg ha0 hp1
  have hright : 0 ≤ (1 - a) * p2 :=
    mul_nonneg (sub_nonneg.mpr ha1) hp2
  by_cases hm : 0 < m
  · have hquot : 0 ≤ a * p1 / m ∧ a * p1 / m ≤ 1 := by
      constructor
      · exact div_nonneg hleft hm.le
      · apply (div_le_iff₀ hm).mpr
        have h : a * p1 ≤ m := by
          dsimp [m]
          exact le_add_of_nonneg_right hright
        simpa only [one_mul] using h
    simpa [postCore, hm, m] using hquot
  · have hhalf : (0 : α) ≤ 1 / 2 ∧ (1 / 2 : α) ≤ 1 := by
      constructor <;> norm_num
    simpa [postCore, hm, m] using hhalf
private theorem postCore_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [DecidableLT α] (a p1 p2 : α)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    postCore a p1 p2 * (a * p1 + (1 - a) * p2) = a * p1 ∧
      (1 - postCore a p1 p2) *
        (a * p1 + (1 - a) * p2) = (1 - a) * p2 := by
  let m := a * p1 + (1 - a) * p2
  have hleft : 0 ≤ a * p1 := mul_nonneg ha0 hp1
  have hright : 0 ≤ (1 - a) * p2 :=
    mul_nonneg (sub_nonneg.mpr ha1) hp2
  have hnonneg : 0 ≤ m := add_nonneg hleft hright
  by_cases hm : 0 < m
  · have hid : (a * p1 / m) * m = a * p1 :=
      div_mul_cancel₀ _ (ne_of_gt hm)
    have hidRight : (1 - a * p1 / m) * m = (1 - a) * p2 := by
      calc
        (1 - a * p1 / m) * m = m - a * p1 := by
          rw [sub_mul, one_mul, hid]
        _ = (1 - a) * p2 := by dsimp [m]; ring
    simpa [postCore, hm, m] using And.intro hid hidRight
  · have hzero : m = 0 := le_antisymm (le_of_not_gt hm) hnonneg
    have hlzero : a * p1 = 0 := by dsimp [m] at hzero; linarith
    have hrzero : (1 - a) * p2 = 0 := by
      dsimp [m] at hzero
      linarith
    simp [postCore, hlzero, hrzero]
theorem post_bounds (a p1 p2 : ℚ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    0 ≤ post a p1 p2 ∧ post a p1 p2 ≤ 1 :=
  postCore_bounds a p1 p2 ha0 ha1 hp1 hp2
theorem post_mul (a p1 p2 : ℚ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    post a p1 p2 * (a * p1 + (1 - a) * p2) = a * p1 ∧
      (1 - post a p1 p2) *
        (a * p1 + (1 - a) * p2) = (1 - a) * p2 :=
  postCore_mul a p1 p2 ha0 ha1 hp1 hp2
theorem postReal_bounds (a p1 p2 : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    0 ≤ postReal a p1 p2 ∧ postReal a p1 p2 ≤ 1 := by
  classical
  exact postCore_bounds a p1 p2 ha0 ha1 hp1 hp2
theorem postReal_mul (a p1 p2 : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    postReal a p1 p2 * (a * p1 + (1 - a) * p2) = a * p1 ∧
      (1 - postReal a p1 p2) *
        (a * p1 + (1 - a) * p2) = (1 - a) * p2 := by
  classical
  exact postCore_mul a p1 p2 ha0 ha1 hp1 hp2
/-- Zero mixture mass means both weighted expert stakes vanish. -/
theorem post_zero_mass (a p1 p2 : ℚ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hm : a * p1 + (1 - a) * p2 = 0) :
    a * p1 = 0 ∧ (1 - a) * p2 = 0 := by
  have hl : 0 ≤ a * p1 := mul_nonneg ha0 hp1
  have hr : 0 ≤ (1 - a) * p2 :=
    mul_nonneg (sub_nonneg.mpr ha1) hp2
  constructor <;> linarith
/-- Nonnegative capital lets the posterior and rounding bounds
propagate to both experts, even after bankruptcy. -/
theorem budget_step (r : ℕ) (a p1 p2 k d : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hk : 0 < k) (hd : 0 ≤ d) :
    let m := a * p1 + (1 - a) * p2
    let u := postReal a p1 p2
    let dn := k * m * d
    let an := Rreal r u
    lossFactorReal r * k * (d * a) * p1 ≤ dn * an ∧
      lossFactorReal r * k * (d * (1 - a)) * p2 ≤ dn * (1 - an) := by
  dsimp only
  have hm : 0 ≤ a * p1 + (1 - a) * p2 :=
    add_nonneg (mul_nonneg ha0 hp1)
      (mul_nonneg (sub_nonneg.mpr ha1) hp2)
  have hdn : 0 ≤ k * (a * p1 + (1 - a) * p2) * d :=
    mul_nonneg (mul_nonneg hk.le hm) hd
  obtain ⟨hu0, hu1⟩ := postReal_bounds a p1 p2 ha0 ha1 hp1 hp2
  obtain ⟨_, _, hleft, hright⟩ :=
    Rreal_bounds r (postReal a p1 p2) hu0 hu1
  obtain ⟨hpLeft, hpRight⟩ :=
    postReal_mul a p1 p2 ha0 ha1 hp1 hp2
  constructor
  · calc
      lossFactorReal r * k * (d * a) * p1 =
          k * d * lossFactorReal r * (a * p1) := by ring
      _ = k * d * lossFactorReal r *
            (postReal a p1 p2 * (a * p1 + (1 - a) * p2)) := by
        rw [hpLeft]
      _ = (k * (a * p1 + (1 - a) * p2) * d) *
            (lossFactorReal r * postReal a p1 p2) := by ring
      _ ≤ (k * (a * p1 + (1 - a) * p2) * d) *
            Rreal r (postReal a p1 p2) :=
        mul_le_mul_of_nonneg_left hleft hdn
  · calc
      lossFactorReal r * k * (d * (1 - a)) * p2 =
          k * d * lossFactorReal r * ((1 - a) * p2) := by ring
      _ = k * d * lossFactorReal r *
            ((1 - postReal a p1 p2) *
              (a * p1 + (1 - a) * p2)) := by rw [hpRight]
      _ = (k * (a * p1 + (1 - a) * p2) * d) *
            (lossFactorReal r * (1 - postReal a p1 p2)) := by ring
      _ ≤ (k * (a * p1 + (1 - a) * p2) * d) *
            (1 - Rreal r (postReal a p1 p2)) :=
        mul_le_mul_of_nonneg_left hright hdn
/-- Abstract recurrences for a rounded mixture of two expert capitals. -/
structure MixRun (r : ℕ) (k : ℝ) where
  a : ℕ → ℝ
  pLeft : ℕ → ℝ
  pRight : ℕ → ℝ
  d : ℕ → ℝ
  dLeft : ℕ → ℝ
  dRight : ℕ → ℝ
  a_nonneg : ∀ n, 0 ≤ a n
  a_le_one : ∀ n, a n ≤ 1
  pLeft_nonneg : ∀ n, 0 ≤ pLeft n
  pRight_nonneg : ∀ n, 0 ≤ pRight n
  a_zero : a 0 = 1 / 2
  d_zero : d 0 = 1
  dLeft_zero : dLeft 0 = 1
  dRight_zero : dRight 0 = 1
  a_step : ∀ n, a (n + 1) =
    Rreal r (postReal (a n) (pLeft n) (pRight n))
  d_step : ∀ n, d (n + 1) =
    k * (a n * pLeft n + (1 - a n) * pRight n) * d n
  dLeft_step : ∀ n, dLeft (n + 1) = k * pLeft n * dLeft n
  dRight_step : ∀ n, dRight (n + 1) = k * pRight n * dRight n
namespace MixRun
variable {r : ℕ} {k : ℝ} (P : MixRun r k) (hk : 0 < k)
include hk
theorem nonneg_d : ∀ n, 0 ≤ P.d n := by
  intro n
  induction n with
  | zero => rw [P.d_zero]; norm_num
  | succ n ih =>
      rw [P.d_step]
      apply mul_nonneg
      · exact mul_nonneg hk.le
          (add_nonneg
            (mul_nonneg (P.a_nonneg n) (P.pLeft_nonneg n))
            (mul_nonneg (sub_nonneg.mpr (P.a_le_one n))
              (P.pRight_nonneg n)))
      · exact ih
/-- The two separate budget bounds are proved without dividing by d. -/
theorem budget_left (hr : 2 ≤ r) (n : ℕ) :
    (lossFactorReal r ^ n / 2) * P.dLeft n ≤ P.d n * P.a n := by
  induction n with
  | zero =>
      rw [P.dLeft_zero, P.d_zero, P.a_zero]
      norm_num
  | succ n ih =>
      have hstep := (budget_step r (P.a n) (P.pLeft n) (P.pRight n)
        k (P.d n) (P.a_nonneg n) (P.a_le_one n)
        (P.pLeft_nonneg n) (P.pRight_nonneg n) hk
        (P.nonneg_d hk n)).1
      have hc : 0 ≤ lossFactorReal r * k * P.pLeft n :=
        mul_nonneg
          (mul_nonneg (lambdaReal_nonneg r hr) hk.le)
          (P.pLeft_nonneg n)
      calc
        (lossFactorReal r ^ (n + 1) / 2) * P.dLeft (n + 1) =
            (lossFactorReal r * k * P.pLeft n) *
              ((lossFactorReal r ^ n / 2) * P.dLeft n) := by
          rw [P.dLeft_step n, pow_succ]
          ring
        _ ≤ (lossFactorReal r * k * P.pLeft n) * (P.d n * P.a n) :=
          mul_le_mul_of_nonneg_left ih hc
        _ = lossFactorReal r * k * (P.d n * P.a n) * P.pLeft n := by ring
        _ ≤ P.d (n + 1) * P.a (n + 1) := by
          rw [P.d_step n, P.a_step n]
          exact hstep
theorem budget_right (hr : 2 ≤ r) (n : ℕ) :
    (lossFactorReal r ^ n / 2) * P.dRight n ≤
      P.d n * (1 - P.a n) := by
  induction n with
  | zero =>
      rw [P.dRight_zero, P.d_zero, P.a_zero]
      norm_num
  | succ n ih =>
      have hstep := (budget_step r (P.a n) (P.pLeft n) (P.pRight n)
        k (P.d n) (P.a_nonneg n) (P.a_le_one n)
        (P.pLeft_nonneg n) (P.pRight_nonneg n) hk
        (P.nonneg_d hk n)).2
      have hc : 0 ≤ lossFactorReal r * k * P.pRight n :=
        mul_nonneg
          (mul_nonneg (lambdaReal_nonneg r hr) hk.le)
          (P.pRight_nonneg n)
      calc
        (lossFactorReal r ^ (n + 1) / 2) * P.dRight (n + 1) =
            (lossFactorReal r * k * P.pRight n) *
              ((lossFactorReal r ^ n / 2) * P.dRight n) := by
          rw [P.dRight_step n, pow_succ]
          ring
        _ ≤ (lossFactorReal r * k * P.pRight n) *
            (P.d n * (1 - P.a n)) :=
          mul_le_mul_of_nonneg_left ih hc
        _ = lossFactorReal r * k *
              (P.d n * (1 - P.a n)) * P.pRight n := by ring
        _ ≤ P.d (n + 1) * (1 - P.a (n + 1)) := by
          rw [P.d_step n, P.a_step n]
          exact hstep
/-- Pointwise mixture capital bounds the geometrically discounted sum. -/
theorem capital_sum_lower (hr : 2 ≤ r) (n : ℕ) :
    (lossFactorReal r ^ n / 2) *
      (P.dLeft n + P.dRight n) ≤ P.d n := by
  calc
    _ = (lossFactorReal r ^ n / 2) * P.dLeft n +
        (lossFactorReal r ^ n / 2) * P.dRight n := by ring
    _ ≤ P.d n * P.a n + P.d n * (1 - P.a n) :=
      add_le_add (P.budget_left hk hr n) (P.budget_right hk hr n)
    _ = P.d n := by ring
/-- The same lower bound holds for each expert separately. -/
theorem capital_left_lower (hr : 2 ≤ r) (n : ℕ) :
    (lossFactorReal r ^ n / 2) * P.dLeft n ≤ P.d n := by
  calc
    _ ≤ P.d n * P.a n := P.budget_left hk hr n
    _ ≤ P.d n * P.a n + P.d n * (1 - P.a n) :=
      le_add_of_nonneg_right
        (mul_nonneg (P.nonneg_d hk n)
          (sub_nonneg.mpr (P.a_le_one n)))
    _ = P.d n := by ring
theorem capital_right_lower (hr : 2 ≤ r) (n : ℕ) :
    (lossFactorReal r ^ n / 2) * P.dRight n ≤ P.d n := by
  calc
    _ ≤ P.d n * (1 - P.a n) := P.budget_right hk hr n
    _ ≤ P.d n * (1 - P.a n) + P.d n * P.a n :=
      le_add_of_nonneg_right
        (mul_nonneg (P.nonneg_d hk n) (P.a_nonneg n))
    _ = P.d n := by ring
end MixRun
/-- Some grid is fine enough to compensate for every positive
real gale exponent margin on an alphabet of size at least two. -/
theorem exists_rounding_precision (k : ℕ) (hk : 2 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 2 ≤ r ∧ 1 < (k : ℝ) ^ ε * lossFactorReal r := by
  let A : ℝ := (k : ℝ) ^ ε
  have hkone : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hk)
  have hA : 1 < A := Real.one_lt_rpow hkone hε
  have hdelta : (0 : ℝ) < A - 1 := sub_pos.mpr hA
  obtain ⟨t, ht⟩ :=
    pow_unbounded_of_one_lt (2 * A / (A - 1))
      (by norm_num : (1 : ℝ) < 2)
  refine ⟨t + 2, by omega, ?_⟩
  have hpow : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (t + 2) := by
    calc
      (2 : ℝ) ^ t = (2 : ℝ) ^ t * 1 := by ring
      _ ≤ (2 : ℝ) ^ t * 4 :=
        mul_le_mul_of_nonneg_left (by norm_num)
          (pow_nonneg (by norm_num) t)
      _ = (2 : ℝ) ^ (t + 2) := by rw [pow_add]; norm_num
  have hb : 2 * A / (A - 1) < (D (t + 2) : ℝ) := by
    calc
      _ < (2 : ℝ) ^ t := ht
      _ ≤ (2 : ℝ) ^ (t + 2) := hpow
      _ = (D (t + 2) : ℝ) := by simp [D]
  have hdp : (0 : ℝ) < (D (t + 2) : ℝ) := by
    exact_mod_cast D_pos (t + 2)
  have hmul : 2 * A < (A - 1) * (D (t + 2) : ℝ) := by
    have hh := (div_lt_iff₀ hdelta).mp hb
    nlinarith
  have hsmall : 2 * A / (D (t + 2) : ℝ) < A - 1 :=
    (div_lt_iff₀ hdp).mpr hmul
  change 1 < A * (1 - 2 / (D (t + 2) : ℝ))
  calc
    1 < A - 2 * A / (D (t + 2) : ℝ) := by linarith
    _ = A * (1 - 2 / (D (t + 2) : ℝ)) := by ring
/-- An s-gale rescaling for an arbitrary finite alphabet size. -/
noncomputable def gale (k : ℕ) (s : ℝ) (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (k : ℝ) ^ ((s - 1) * (n : ℝ)) * d n
private theorem gale_factor (k : ℕ) (hk : 0 < k)
    (s ε ell : ℝ) (n : ℕ) (x : ℝ) :
    (((k : ℝ) ^ ε * ell) ^ n / 2) *
      ((k : ℝ) ^ ((s - 1) * (n : ℝ)) * x) =
    (k : ℝ) ^ (((s + ε) - 1) * (n : ℝ)) *
      ((ell ^ n / 2) * x) := by
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkn : (0 : ℝ) ≤ (k : ℝ) := hkp.le
  have he :
      (k : ℝ) ^ (((s + ε) - 1) * (n : ℝ)) =
        (k : ℝ) ^ ((s - 1) * (n : ℝ)) *
          ((k : ℝ) ^ ε) ^ n := by
    calc
      _ = (k : ℝ) ^
          ((s - 1) * (n : ℝ) + ε * (n : ℝ)) := by
        congr 1
        ring
      _ = (k : ℝ) ^ ((s - 1) * (n : ℝ)) *
          (k : ℝ) ^ (ε * (n : ℝ)) :=
        Real.rpow_add hkp _ _
      _ = (k : ℝ) ^ ((s - 1) * (n : ℝ)) *
          ((k : ℝ) ^ ε) ^ n := by
        rw [Real.rpow_mul_natCast hkn ε n]
  rw [he, mul_pow]
  ring
/-- Each expert s-gale is pointwise dominated by the mixed
(s+epsilon)-gale with its exponentially growing multiplier. -/
theorem gale_domination (k : ℕ) (hk : 2 ≤ k)
    (r : ℕ) (hr : 2 ≤ r)
    (P : MixRun r (k : ℝ)) (s ε : ℝ) (n : ℕ) :
    (((k : ℝ) ^ ε * lossFactorReal r) ^ n / 2) *
      gale k s P.dLeft n ≤ gale k (s + ε) P.d n ∧
    (((k : ℝ) ^ ε * lossFactorReal r) ^ n / 2) *
      gale k s P.dRight n ≤ gale k (s + ε) P.d n := by
  have hkpos : 0 < k := by omega
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hscale : 0 ≤ (k : ℝ) ^
      (((s + ε) - 1) * (n : ℝ)) := Real.rpow_nonneg hkp.le _
  constructor
  · calc
      _ = (k : ℝ) ^ (((s + ε) - 1) * (n : ℝ)) *
            ((lossFactorReal r ^ n / 2) * P.dLeft n) := by
        exact gale_factor k hkpos s ε (lossFactorReal r) n (P.dLeft n)
      _ ≤ (k : ℝ) ^ (((s + ε) - 1) * (n : ℝ)) * P.d n :=
        mul_le_mul_of_nonneg_left
          (P.capital_left_lower hkp hr n) hscale
      _ = gale k (s + ε) P.d n := rfl
  · calc
      _ = (k : ℝ) ^ (((s + ε) - 1) * (n : ℝ)) *
            ((lossFactorReal r ^ n / 2) * P.dRight n) := by
        exact gale_factor k hkpos s ε (lossFactorReal r) n (P.dRight n)
      _ ≤ (k : ℝ) ^ (((s + ε) - 1) * (n : ℝ)) * P.d n :=
        mul_le_mul_of_nonneg_left
          (P.capital_right_lower hkp hr n) hscale
      _ = gale k (s + ε) P.d n := rfl
end Agafonov.MultiheadUnionRounding
#print axioms Agafonov.MultiheadUnionRounding.D_pos
#print axioms Agafonov.MultiheadUnionRounding.D_half
#print axioms Agafonov.MultiheadUnionRounding.D_even
#print axioms Agafonov.MultiheadUnionRounding.D_ge_four
#print axioms Agafonov.MultiheadUnionRounding.lambdaReal_nonneg
#print axioms Agafonov.MultiheadUnionRounding.lossFactor_cast
#print axioms Agafonov.MultiheadUnionRounding.roundNat_le
#print axioms Agafonov.MultiheadUnionRounding.roundIndex_value
#print axioms Agafonov.MultiheadUnionRounding.roundWeight_bounds
#print axioms Agafonov.MultiheadUnionRounding.Rreal_bounds
#print axioms Agafonov.MultiheadUnionRounding.roundWeight_cast_bounds
#print axioms Agafonov.MultiheadUnionRounding.roundWeight_zero
#print axioms Agafonov.MultiheadUnionRounding.roundWeight_one
#print axioms Agafonov.MultiheadUnionRounding.roundWeight_half
#print axioms Agafonov.MultiheadUnionRounding.post_bounds
#print axioms Agafonov.MultiheadUnionRounding.post_mul
#print axioms Agafonov.MultiheadUnionRounding.postReal_bounds
#print axioms Agafonov.MultiheadUnionRounding.postReal_mul
#print axioms Agafonov.MultiheadUnionRounding.post_zero_mass
#print axioms Agafonov.MultiheadUnionRounding.budget_step
#print axioms Agafonov.MultiheadUnionRounding.MixRun.nonneg_d
#print axioms Agafonov.MultiheadUnionRounding.MixRun.budget_left
#print axioms Agafonov.MultiheadUnionRounding.MixRun.budget_right
#print axioms Agafonov.MultiheadUnionRounding.MixRun.capital_sum_lower
#print axioms Agafonov.MultiheadUnionRounding.MixRun.capital_left_lower
#print axioms Agafonov.MultiheadUnionRounding.MixRun.capital_right_lower
#print axioms Agafonov.MultiheadUnionRounding.exists_rounding_precision
#print axioms Agafonov.MultiheadUnionRounding.gale_domination
