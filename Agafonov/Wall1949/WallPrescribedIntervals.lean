import Agafonov.Wall1949.WallNestedClosedCores
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Prescribed intervals and the emptiness of Wall's Class VI

D. D. Wall, *Normal Numbers* (1949), Section 2, Theorem 4 and its
first corollary. A nested family of closed interior cores supplies
arbitrarily large bases with all prescribed fractional-part constraints.
The signed case uses the nonintegral fractional-part reflection.
-/

namespace Agafonov.Wall1949

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The closed-core construction of Wall's Theorem 4 contains a real base
whose every positive power lies strictly inside the prescribed interval.
The base can be forced above the first chosen integer divided by α. -/
private theorem wall_prescribed_from_first
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n ∧ δ n + ε ≤ 1)
    (aFirst : ℕ)
    (haFirst : α * (1 + 2 / ε) < (aFirst : ℝ)) :
    ∃ ρ : ℝ, 1 < ρ ∧ (aFirst : ℝ) < α * ρ ∧
      ∀ n : ℕ, 1 ≤ n →
        δ n < Int.fract (α * ρ ^ n) ∧
          Int.fract (α * ρ ^ n) < δ n + ε := by
  obtain ⟨a, ξ, η, haFirstValue, hcore, _hdiam⟩ :=
    wall_closed_core_exists α ε hα hε δ hδ aFirst haFirst
  let low : ℕ → ℝ := fun j => ξ (j + 1)
  let high : ℕ → ℝ := fun j => η (j + 1)
  have hlowStep (n : ℕ) (hn : 1 ≤ n) : ξ n ≤ ξ (n + 1) := by
    obtain ⟨_, _, _, _, _, hs, _⟩ := hcore n hn
    exact hs.le
  have hhighStep (n : ℕ) (hn : 1 ≤ n) : η (n + 1) ≤ η n := by
    obtain ⟨_, _, _, _, _, _, hs⟩ := hcore n hn
    exact hs.le
  have hproper (n : ℕ) (hn : 1 ≤ n) : ξ n ≤ η n := by
    obtain ⟨_, _, hs, _, _, _, _⟩ := hcore n hn
    exact hs.le
  have hlowMono : Monotone low :=
    monotone_nat_of_le_succ (fun j => hlowStep (j + 1) (by omega))
  have hhighAnti : Antitone high :=
    antitone_nat_of_succ_le (fun j => hhighStep (j + 1) (by omega))
  have hcross (i j : ℕ) : low i ≤ high j := by
    rcases le_total i j with hij | hji
    · exact (hlowMono hij).trans (hproper (j + 1) (by omega))
    · exact (hproper (i + 1) (by omega)).trans (hhighAnti hji)
  have hnonempty : (Set.range low).Nonempty := ⟨low 0, 0, rfl⟩
  have hbounded : BddAbove (Set.range low) := by
    refine ⟨high 0, ?_⟩
    rintro x ⟨j, rfl⟩
    exact hcross j 0
  let ρ : ℝ := sSup (Set.range low)
  have hlowBound (j : ℕ) : low j ≤ ρ :=
    le_csSup hbounded ⟨j, rfl⟩
  have hhighBound (j : ℕ) : ρ ≤ high j := by
    apply csSup_le hnonempty
    rintro x ⟨i, rfl⟩
    exact hcross i j
  have hξBound (n : ℕ) (hn : 1 ≤ n) : ξ n ≤ ρ := by
    have h := hlowBound (n - 1)
    change ξ (n - 1 + 1) ≤ ρ at h
    simpa only [Nat.sub_add_cancel hn] using h
  have hηBound (n : ℕ) (hn : 1 ≤ n) : ρ ≤ η n := by
    have h := hhighBound (n - 1)
    change ρ ≤ η (n - 1 + 1) at h
    simpa only [Nat.sub_add_cancel hn] using h
  have hξOne : 1 < ξ 1 := by
    obtain ⟨_, hs, _, _, _, _, _⟩ := hcore 1 (by omega)
    exact hs
  have hρOne : 1 < ρ := lt_of_lt_of_le hξOne (hξBound 1 (by omega))
  have hfirstPower : α * ξ 1 = (aFirst : ℝ) + δ 1 + ε / 4 := by
    obtain ⟨_, _, _, hs, _, _, _⟩ := hcore 1 (by omega)
    simpa only [haFirstValue, Int.cast_natCast, pow_one] using hs
  have hfirstLarge : (aFirst : ℝ) < α * ρ := by
    have hmul := mul_le_mul_of_nonneg_left (hξBound 1 (by omega)) hα.le
    rw [hfirstPower] at hmul
    have hδOne : 0 ≤ δ 1 := (hδ 1 (by omega)).1
    linarith
  refine ⟨ρ, hρOne, hfirstLarge, ?_⟩
  intro n hn
  obtain ⟨_ha, hξOneN, _hproperN, hξPower, hηPower, _, _⟩ := hcore n hn
  have hlowPower : ξ n ^ n ≤ ρ ^ n :=
    pow_le_pow_left₀ (le_of_lt (lt_trans zero_lt_one hξOneN))
      (hξBound n hn) n
  have hhighPower : ρ ^ n ≤ η n ^ n :=
    pow_le_pow_left₀ (le_of_lt (zero_lt_one.trans hρOne))
      (hηBound n hn) n
  have hlowValue : (a n : ℝ) + δ n + ε / 4 ≤ α * ρ ^ n := by
    rw [← hξPower]
    exact mul_le_mul_of_nonneg_left hlowPower hα.le
  have hhighValue : α * ρ ^ n ≤ (a n : ℝ) + δ n + 3 * ε / 4 := by
    rw [← hηPower]
    exact mul_le_mul_of_nonneg_left hhighPower hα.le
  let t : ℝ := α * ρ ^ n - (a n : ℝ)
  have htLower : δ n + ε / 4 ≤ t := by
    dsimp [t]
    linarith
  have htUpper : t ≤ δ n + 3 * ε / 4 := by
    dsimp [t]
    linarith
  have htNonneg : 0 ≤ t := by
    have hδNonneg := (hδ n hn).1
    linarith
  have htLessOne : t < 1 := by
    have hδUpper := (hδ n hn).2
    linarith
  have hfract : Int.fract (α * ρ ^ n) = t := by
    have hsplit : α * ρ ^ n = (a n : ℝ) + t := by
      dsimp [t]
      ring
    calc
      Int.fract (α * ρ ^ n) = Int.fract ((a n : ℝ) + t) :=
        congrArg Int.fract hsplit
      _ = Int.fract t := Int.fract_intCast_add (a n) t
      _ = t := Int.fract_eq_self.mpr ⟨htNonneg, htLessOne⟩
  rw [hfract]
  constructor
  · linarith
  · linarith

/-- Wall's Theorem 4: admissible bases are unbounded because the
first integer in the closed-core construction is arbitrary. -/
theorem wall_positive_prescribed_intervals_unbounded
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n ∧ δ n + ε ≤ 1) :
    ¬ BddAbove {ρ : ℝ | 1 < ρ ∧
      ∀ n : ℕ, 1 ≤ n →
        δ n < Int.fract (α * ρ ^ n) ∧
          Int.fract (α * ρ ^ n) < δ n + ε} := by
  rintro ⟨B, hB⟩
  obtain ⟨aFirst, haFirst⟩ :=
    exists_nat_gt (max (α * (1 + 2 / ε)) (α * B))
  have hstart : α * (1 + 2 / ε) < (aFirst : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) haFirst
  obtain ⟨ρ, hρ, hlarge, htarget⟩ :=
    wall_prescribed_from_first α ε hα hε δ hδ aFirst hstart
  have hBmul : α * B < α * ρ :=
    (lt_of_le_of_lt (le_max_right _ _) haFirst).trans hlarge
  have hBlt : B < ρ := lt_of_mul_lt_mul_left hBmul hα.le
  have hρle : ρ ≤ B := hB ⟨hρ, htarget⟩
  exact (not_lt_of_ge hρle) hBlt

/-- Wall's Theorem 4 supplies infinitely many distinct real bases. -/
theorem wall_positive_prescribed_intervals_infinite
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n ∧ δ n + ε ≤ 1) :
    Set.Infinite {ρ : ℝ | 1 < ρ ∧
      ∀ n : ℕ, 1 ≤ n →
        δ n < Int.fract (α * ρ ^ n) ∧
          Int.fract (α * ρ ^ n) < δ n + ε} := by
  intro hfinite
  exact (wall_positive_prescribed_intervals_unbounded α ε hα hε δ hδ)
    hfinite.bddAbove

/-- Signed form of Wall's prescribed-interval theorem: reflecting the
positive-coefficient intervals handles every negative nonzero coefficient. -/
theorem wall_signed_prescribed_intervals_infinite
    (α ε : ℝ) (hα : α ≠ 0) (hε : 0 < ε)
    (δ : ℕ → ℝ)
    (hδ : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n ∧ δ n + ε ≤ 1) :
    Set.Infinite {ρ : ℝ | 1 < ρ ∧
      ∀ n : ℕ, 1 ≤ n →
        δ n < Int.fract (α * ρ ^ n) ∧
          Int.fract (α * ρ ^ n) < δ n + ε} := by
  rcases lt_trichotomy α 0 with hneg | hzero | hpos
  · let d : ℕ → ℝ := fun n => 1 - δ n - ε
    have hd : ∀ n : ℕ, 1 ≤ n → 0 ≤ d n ∧ d n + ε ≤ 1 := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := hδ n hn
      dsimp [d]
      constructor <;> linarith
    have hsubset :
        {ρ : ℝ | 1 < ρ ∧
          ∀ n : ℕ, 1 ≤ n →
            d n < Int.fract ((-α) * ρ ^ n) ∧
              Int.fract ((-α) * ρ ^ n) < d n + ε} ⊆
        {ρ : ℝ | 1 < ρ ∧
          ∀ n : ℕ, 1 ≤ n →
            δ n < Int.fract (α * ρ ^ n) ∧
              Int.fract (α * ρ ^ n) < δ n + ε} := by
      rintro ρ ⟨hρ, htarget⟩
      refine ⟨hρ, ?_⟩
      intro n hn
      obtain ⟨hlower, hupper⟩ := htarget n hn
      have hfractPos : 0 < Int.fract ((-α) * ρ ^ n) :=
        lt_of_le_of_lt (hd n hn).1 hlower
      have hfractNe : Int.fract ((-α) * ρ ^ n) ≠ 0 :=
        ne_of_gt hfractPos
      have hreflect :
          Int.fract (α * ρ ^ n) =
            1 - Int.fract ((-α) * ρ ^ n) := by
        have hnegPow : α * ρ ^ n = -((-α) * ρ ^ n) := by
          ring
        rw [hnegPow]
        exact Int.fract_neg hfractNe
      rw [hreflect]
      dsimp [d] at hlower hupper
      constructor <;> linarith
    exact (wall_positive_prescribed_intervals_infinite
      (-α) ε (neg_pos.mpr hneg) hε d hd).mono hsubset
  · exact (hα hzero).elim
  · exact wall_positive_prescribed_intervals_infinite α ε hpos hε δ hδ

/-- Every positive observation has fractional part strictly above t,
so Wall's closed CDF at t is identically zero. -/
private theorem wall_cdf_zero_of_avoid
    (f : ℕ → ℝ) (t : ℝ)
    (havoid : ∀ n : ℕ, 1 ≤ n → t < Int.fract (f n)) :
    ∀ N : ℕ, wallCDFCount f N t = 0 := by
  intro N
  classical
  unfold wallCDFCount
  have hempty :
      (Finset.range N).filter
        (fun j => Int.fract (f (j + 1)) ≤ t) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _hj
    exact not_le.mpr (havoid (j + 1) (Nat.succ_pos j))
  rw [hempty]
  rfl

/-- A fixed interval missing every positive-index observation contradicts
Wall's one-based CDF definition of uniform distribution. -/
private theorem wall_not_ud_of_avoid
    (f : ℕ → ℝ) (t : ℝ) (ht : 0 < t) (htOne : t ≤ 1)
    (havoid : ∀ n : ℕ, 1 ≤ n → t < Int.fract (f n)) :
    ¬ WallUD f := by
  intro hUD
  have htend := hUD t ht.le htOne
  have hzero : Tendsto
      (fun N : ℕ => (wallCDFCount f N t : ℝ) / (N : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
    have hconst :
        (fun N : ℕ => (wallCDFCount f N t : ℝ) / (N : ℝ)) =
          (fun _ : ℕ => (0 : ℝ)) := by
      funext N
      rw [wall_cdf_zero_of_avoid f t havoid N]
      simp
    rw [hconst]
    exact tendsto_const_nhds
  have heq : t = (0 : ℝ) := tendsto_nhds_unique htend hzero
  exact (ne_of_gt ht) heq

/-- The constant zero orbit has closed-CDF frequency one at threshold zero,
so it cannot be uniformly distributed in Wall's convention. -/
private theorem wall_not_ud_zero :
    ¬ WallUD (fun _ : ℕ => (0 : ℝ)) := by
  intro hUD
  have hzero := hUD 0 (le_refl (0 : ℝ)) (zero_le_one)
  have hcount (N : ℕ) :
      wallCDFCount (fun _ : ℕ => (0 : ℝ)) N 0 = N := by
    simp [wallCDFCount]
  have hconst :
      (fun N : ℕ =>
        (wallCDFCount (fun _ : ℕ => (0 : ℝ)) N 0 : ℝ) / (N : ℝ))
        =ᶠ[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hcount]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hN))
  have hone : Tendsto
      (fun N : ℕ =>
        (wallCDFCount (fun _ : ℕ => (0 : ℝ)) N 0 : ℝ) / (N : ℝ))
      atTop (𝓝 (1 : ℝ)) :=
    (tendsto_congr' hconst).mpr tendsto_const_nhds
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hone
  norm_num at heq

/-- Wall (1949), first corollary to Theorem 4:
no coefficient has equidistributed power orbits in every real base above one. -/
theorem wall_classVI_empty :
    ∀ α : ℝ, ¬ WallClassVI α := by
  intro α hVI
  by_cases hα : α = 0
  · subst α
    have hUD : WallUD (fun _ : ℕ => (0 : ℝ)) := by
      have h := hVI 2 (by norm_num)
      simpa only [zero_mul] using h
    exact wall_not_ud_zero hUD
  · let δ : ℕ → ℝ := fun _ => 1 / 2
    have hδ : ∀ n : ℕ, 1 ≤ n →
        0 ≤ δ n ∧ δ n + (1 / 4 : ℝ) ≤ 1 := by
      intro n _hn
      dsimp [δ]
      norm_num
    have hInf :=
      wall_signed_prescribed_intervals_infinite
        α (1 / 4) hα (by norm_num) δ hδ
    obtain ⟨ρ, hρgt, htarget⟩ := hInf.nonempty
    have havoid : ∀ n : ℕ, 1 ≤ n →
        (1 / 4 : ℝ) < Int.fract (α * ρ ^ n) := by
      intro n hn
      have h := (htarget n hn).1
      dsimp [δ] at h
      linarith
    exact (wall_not_ud_of_avoid (fun j => α * ρ ^ j)
      (1 / 4) (by norm_num) (by norm_num) havoid) (hVI ρ hρgt)

end
end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wall_positive_prescribed_intervals_unbounded
#print axioms Agafonov.Wall1949.wall_positive_prescribed_intervals_infinite
#print axioms Agafonov.Wall1949.wall_signed_prescribed_intervals_infinite
#print axioms Agafonov.Wall1949.wall_classVI_empty
