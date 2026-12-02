-- Agafonov/Becher/EvenSelfSimilarGambler.lean
import Agafonov.MultiheadPredimension
import Agafonov.NormalityDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A half-speed predictor for an even-position fixed point

The two-head consequence of Becher--Carton--Heiber, Section 5.5 of
the paper-phase analysis, uses the value observed by the trailing
head on an even step only in the wager on the following odd step.
-/

namespace Agafonov.Becher

open Filter
open scoped BigOperators

noncomputable section

private def halfSpeedCache (a : Fin 2) : Fin 3 :=
  if a = 0 then 1 else 2

private theorem halfSpeedCache_ne_zero (a : Fin 2) :
    halfSpeedCache a ≠ 0 := by
  fin_cases a <;> decide

private def halfSpeedWager (q : Fin 3) (a : Fin 2) : ℚ :=
  if q = 0 then 1 / 2 else if q = halfSpeedCache a then 1 else 0

/-- The positional clock alternates hold and advance. The neutral
betting state caches one observed tail letter, and the cache state
wagers on that letter before returning to neutral. -/
private def halfSpeedMachine :
    MultiheadGambler (Fin 2) (Fin 2) (Fin 3) 1 where
  alphabet_card := by simp
  nextPosition t := if t = 0 then 1 else 0
  nextBet q v _ := if q = 0 then halfSpeedCache (v 0) else 0
  move t _ := decide (t = 1)
  bet := halfSpeedWager
  bet_nonneg := by
    intro q a
    unfold halfSpeedWager
    split
    · norm_num
    · split <;> norm_num
  bet_sum := by
    intro q
    rw [Fin.sum_univ_two]
    fin_cases q <;> norm_num [halfSpeedWager, halfSpeedCache] <;> decide
  startPosition := 0
  startBet := 0
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

private theorem halfSpeed_clock_hold {n j : ℕ}
    (hs : halfSpeedMachine.positionState n = 0)
    (hp : halfSpeedMachine.position n 0 = j) :
    halfSpeedMachine.positionState (n+1) = 1 ∧
      halfSpeedMachine.position (n+1) 0 = j := by
  constructor
  · calc
      _ = halfSpeedMachine.nextPosition 0 :=
        congrArg halfSpeedMachine.nextPosition hs
      _ = _ := rfl
  · calc
      _ = j + (halfSpeedMachine.move 0 0).toNat :=
        congrArg₂ (fun p t => p + (halfSpeedMachine.move t 0).toNat) hp hs
      _ = _ := rfl

private theorem halfSpeed_clock_advance {n j : ℕ}
    (hs : halfSpeedMachine.positionState n = 1)
    (hp : halfSpeedMachine.position n 0 = j) :
    halfSpeedMachine.positionState (n+1) = 0 ∧
      halfSpeedMachine.position (n+1) 0 = j+1 := by
  constructor
  · calc
      _ = halfSpeedMachine.nextPosition 1 :=
        congrArg halfSpeedMachine.nextPosition hs
      _ = _ := rfl
  · calc
      _ = j + (halfSpeedMachine.move 1 0).toNat :=
        congrArg₂ (fun p t => p + (halfSpeedMachine.move t 0).toNat) hp hs
      _ = _ := rfl

private theorem halfSpeed_even_clock (j : ℕ) :
    halfSpeedMachine.positionState (2*j) = 0 ∧
      halfSpeedMachine.position (2*j) 0 = j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
      have hodd := halfSpeed_clock_hold ih.1 ih.2
      have hnext := halfSpeed_clock_advance hodd.1 hodd.2
      rw [show 2*(j+1) = (2*j+1)+1 by omega]
      exact hnext

private theorem halfSpeed_odd_clock (j : ℕ) :
    halfSpeedMachine.positionState (2*j+1) = 1 ∧
      halfSpeedMachine.position (2*j+1) 0 = j :=
  halfSpeed_clock_hold (halfSpeed_even_clock j).1 (halfSpeed_even_clock j).2

private theorem halfSpeed_position (n : ℕ) :
    halfSpeedMachine.position n 0 = n/2 := by
  have H : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases H with h | h
  · exact (congrArg (fun m : ℕ => halfSpeedMachine.position m 0) h).trans
      (halfSpeed_even_clock (n/2)).2
  · exact (congrArg (fun m : ℕ => halfSpeedMachine.position m 0) h).trans
      (halfSpeed_odd_clock (n/2)).2

private theorem halfSpeed_cache_step (x : ℕ → Fin 2) {n j : ℕ}
    (hs : halfSpeedMachine.betState x n = 0)
    (hp : halfSpeedMachine.position n 0 = j) :
    halfSpeedMachine.betState x (n+1) = halfSpeedCache (x j) := by
  change (if halfSpeedMachine.betState x n = 0 then
    halfSpeedCache (x (halfSpeedMachine.position n 0)) else 0) =
      halfSpeedCache (x j)
  rw [hs, if_pos rfl, hp]

private theorem halfSpeed_reset_step (x : ℕ → Fin 2) {n : ℕ} {a : Fin 2}
    (hs : halfSpeedMachine.betState x n = halfSpeedCache a) :
    halfSpeedMachine.betState x (n+1) = 0 := by
  change (if halfSpeedMachine.betState x n = 0 then
    halfSpeedCache (x (halfSpeedMachine.position n 0)) else 0) = 0
  rw [hs, if_neg (halfSpeedCache_ne_zero a)]

private theorem halfSpeed_even_bet (x : ℕ → Fin 2) (j : ℕ) :
    halfSpeedMachine.betState x (2*j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hcache := halfSpeed_cache_step x (n := 2*j) (j := j)
        ih (halfSpeed_even_clock j).2
      have hreset := halfSpeed_reset_step x (n := 2*j+1) (a := x j) hcache
      rw [show 2*(j+1) = (2*j+1)+1 by omega]
      exact hreset

private theorem halfSpeed_odd_bet (x : ℕ → Fin 2) (j : ℕ) :
    halfSpeedMachine.betState x (2*j+1) = halfSpeedCache (x j) :=
  halfSpeed_cache_step x (halfSpeed_even_bet x j) (halfSpeed_even_clock j).2

private theorem halfSpeed_neutral_factor (a : Fin 2) :
    halfSpeedMachine.factor 0 a = 1 := by
  change (Fintype.card (Fin 2) : ℝ) * (halfSpeedWager 0 a : ℝ) = 1
  rw [Fintype.card_fin, halfSpeedWager, if_pos rfl]
  norm_num

private theorem halfSpeed_cache_factor (a : Fin 2) :
    halfSpeedMachine.factor (halfSpeedCache a) a = 2 := by
  change (Fintype.card (Fin 2) : ℝ) *
    (halfSpeedWager (halfSpeedCache a) a : ℝ) = 2
  rw [Fintype.card_fin, halfSpeedWager, if_neg (halfSpeedCache_ne_zero a),
    if_pos rfl]
  norm_num

private theorem halfSpeed_capital_hold (x : ℕ → Fin 2) (j : ℕ) :
    halfSpeedMachine.normalizedCapital x (2*j+1) =
      halfSpeedMachine.normalizedCapital x (2*j) := by
  change halfSpeedMachine.normalizedCapital x (2*j) *
    halfSpeedMachine.factor (halfSpeedMachine.betState x (2*j)) (x (2*j)) =
      halfSpeedMachine.normalizedCapital x (2*j)
  rw [halfSpeed_even_bet x j, halfSpeed_neutral_factor, mul_one]

private theorem halfSpeed_capital_even (x : ℕ → Fin 2)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) (j : ℕ) :
    halfSpeedMachine.normalizedCapital x (2*j) = (2 : ℝ)^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [show 2*(j+1) = (2*j+1)+1 by omega]
      change halfSpeedMachine.normalizedCapital x (2*j+1) *
        halfSpeedMachine.factor (halfSpeedMachine.betState x (2*j+1))
          (x (2*j+1)) = (2 : ℝ)^(j+1)
      rw [halfSpeed_capital_hold x j, ih, halfSpeed_odd_bet x j, hx j,
        halfSpeed_cache_factor, pow_succ]

private theorem halfSpeed_capital (x : ℕ → Fin 2)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) (n : ℕ) :
    halfSpeedMachine.normalizedCapital x n = (2 : ℝ)^(n/2) := by
  have H : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases H with h | h
  · exact (congrArg (halfSpeedMachine.normalizedCapital x) h).trans
      (halfSpeed_capital_even x hx (n/2))
  · exact (congrArg (halfSpeedMachine.normalizedCapital x) h).trans
      ((halfSpeed_capital_hold x (n/2)).trans (halfSpeed_capital_even x hx (n/2)))

/-- The exact half-speed predictor for the zero-based fixed-point
identity in Section 5.5. Its initial capital is one, its tail position
is the floor of half the leading position, and it doubles capital
on precisely the odd reads. -/
theorem even_self_similar_half_speed_gambler
    (x : ℕ → Fin 2) (hx : ∀ n : ℕ, x (2*n+1) = x n) :
    ∃ G : Agafonov.MultiheadGambler (Fin 2) (Fin 2) (Fin 3) 1,
      G.initialCapital = 1 ∧
      (∀ n : ℕ, G.position n 0 = n / 2) ∧
      (∀ n : ℕ, G.normalizedCapital x n = (2 : ℝ) ^ (n / 2)) :=
  ⟨halfSpeedMachine,rfl,halfSpeed_position,halfSpeed_capital x hx⟩

private theorem halfSpeed_gale_lower (x : ℕ → Fin 2)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) (s : ℝ) (n : ℕ) :
    (1/2 : ℝ) * ((2 : ℝ)^(s-1/2))^n ≤
      halfSpeedMachine.gale 1 s (prefixList x n) := by
  have hg : halfSpeedMachine.gale 1 s (prefixList x n) =
      (2 : ℝ)^((s-1)*(n : ℝ)+((n/2 : ℕ) : ℝ)) := by
    unfold MultiheadGambler.gale MultiheadGambler.finiteCapital
    rw [halfSpeedMachine.finiteNormalizedCapital_prefix, halfSpeed_capital x hx n,
      one_mul, prefix_length, Fintype.card_fin]
    change (2 : ℝ)^((s-1)*(n : ℝ)) * (2 : ℝ)^(n/2) = _
    rw [← Real.rpow_natCast (2 : ℝ) (n/2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hn : n ≤ 2*(n/2)+1 := by omega
  have hnR : (n : ℝ) ≤ 2*((n/2 : ℕ) : ℝ)+1 := by exact_mod_cast hn
  have hfloor : (n : ℝ)/2-1 ≤ ((n/2 : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ 2*((n/2 : ℕ) : ℝ)+1 := hnR
      _ ≤ 2*((n/2 : ℕ) : ℝ)+2 := add_le_add le_rfl (by norm_num)
      _ = _ := by ring
  have hexp : (s-1/2)*(n : ℝ)-1 ≤
      (s-1)*(n : ℝ)+((n/2 : ℕ) : ℝ) := by
    calc
      _ = (s-1)*(n : ℝ)+((n : ℝ)/2-1) := by ring
      _ ≤ _ := add_le_add le_rfl hfloor
  calc
    _ = (2 : ℝ)^((s-1/2)*(n : ℝ)-1) := by
      have h2 : (2 : ℝ)^((s-1/2)*(n : ℝ)-1) = (2 : ℝ)^((s-1/2)*(n : ℝ)) / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2) ((s-1/2)*(n : ℝ)) 1, Real.rpow_one]
      have h3 : ((2 : ℝ)^(s-1/2))^n = (2 : ℝ)^((s-1/2)*(n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h2, h3]
      ring
    _ ≤ (2 : ℝ)^((s-1)*(n : ℝ)+((n/2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := hg.symm

private theorem halfSpeed_strong_success (x : ℕ → Fin 2)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) {s : ℝ} (hs : 1/2 < s) :
    Multihead.StrongSuccess (halfSpeedMachine.gale 1 s) x := by
  have hb : 1 < (2 : ℝ)^(s-1/2) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs)
  change Tendsto (fun n : ℕ => halfSpeedMachine.gale 1 s (prefixList x n))
    atTop atTop
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N,hN⟩ := (Filter.tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hb)) (2*B)
  refine ⟨N,?_⟩
  intro n hn
  calc
    B = (1/2 : ℝ)*(2*B) := by ring
    _ ≤ (1/2 : ℝ)*((2 : ℝ)^(s-1/2))^n :=
      mul_le_mul_of_nonneg_left (hN n hn) (by norm_num)
    _ ≤ _ := halfSpeed_gale_lower x hx s n

/-- Every real parameter strictly above one half belongs to the
strong two-head success set of the fixed-point stream (Section 5.5).
The estimate holds at all finite cutoffs. -/
theorem even_self_similar_strong_parameter (x : ℕ → Fin 2)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) {s : ℝ} (hs : 1/2 < s) :
    s ∈ Multihead.strongSuccessParameters 2 {x} := by
  have hsnon : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1/2).trans hs.le
  refine ⟨by decide,hsnon,2,3,by decide,by decide,halfSpeedMachine,1,zero_le_one,?_⟩
  intro y hy
  have hyx : y = x := Set.mem_singleton_iff.mp hy
  subst y
  exact halfSpeed_strong_success x hx hs

/-- Both two-head predimensions are at most one half on a stream
satisfying the fixed-point identity. Normality is not needed for
these upper bounds (Section 5.5). -/
theorem even_self_similar_two_head_bounds (x : ℕ → Fin 2)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) :
    Multihead.dimH 2 {x} ≤ (1/2 : ℝ) ∧
      Multihead.DimH 2 {x} ≤ (1/2 : ℝ) := by
  have hstrong : Multihead.DimH 2 {x} ≤ (1/2 : ℝ) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    exact Multihead.DimH_le_of_mem
      (even_self_similar_strong_parameter x hx (lt_add_of_pos_right (1/2 : ℝ) hε))
  exact ⟨(Multihead.dimH_le_DimH (by decide : 2 ≤ 2)
    (by decide : 0 < (2 : ℕ)) ({x} : Set (ℕ → Fin 2))).trans hstrong,hstrong⟩

/-- The one-head and two-head dimension comparison on every normal
binary fixed-point stream, as in Section 5.5. Normality forces
both one-head dimensions to be one, whereas the half-speed predictor
bounds both two-head dimensions by one half. -/
theorem even_self_similar_normal_dimensions (x : ℕ → Fin 2) (hn : IsNormal x)
    (hx : ∀ n : ℕ, x (2*n+1) = x n) :
    Multihead.dimH 1 {x} = 1 ∧ Multihead.DimH 1 {x} = 1 ∧
      Multihead.dimH 2 {x} ≤ (1/2 : ℝ) ∧
      Multihead.DimH 2 {x} ≤ (1/2 : ℝ) := by
  have hsupp : (LetterDistribution.uniform 2 (by decide)).FullSupport := by
    intro _
    change (0 : ℝ) < (2 : ℝ)⁻¹
    norm_num
  have hw : IsWeightedNormal (LetterDistribution.uniform 2 (by decide)) x :=
    (isWeightedNormal_uniform_iff (by decide : 0 < (2 : ℕ)) x).mpr hn
  refine ⟨?_,?_,even_self_similar_two_head_bounds x hx⟩
  · rw [Multihead.dimH_one_eq_finiteStateDimension (by decide : 2 ≤ 2) x]
    exact (finiteStateDimension_binary_eq_one_iff_normal x).mpr hn
  · rw [Multihead.DimH_one_eq_finiteStateStrongDimension (by decide : 2 ≤ 2) x]
    exact finiteStateStrongDimension_eq_one_of_normal (by decide : 2 ≤ 2) _ hsupp hw

end
end Agafonov.Becher

#print axioms Agafonov.Becher.even_self_similar_half_speed_gambler
#print axioms Agafonov.Becher.even_self_similar_strong_parameter
#print axioms Agafonov.Becher.even_self_similar_two_head_bounds
#print axioms Agafonov.Becher.even_self_similar_normal_dimensions
