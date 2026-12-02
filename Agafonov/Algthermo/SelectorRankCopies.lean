import Agafonov.Algthermo.SelectorCausalWords
import Agafonov.Algthermo.AdaptiveCapitalRate
import Agafonov.AdaptiveEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ordered copies on the selected tape

A copy of an even-rank letter is used at most once, in source order.
The exceptional odd ranks advance a counter of unused copy
opportunities. A two-head predictor can lose at most this many bets,
even when the exceptional letters are chosen arbitrarily.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators Classical
noncomputable section

/-- Number of copied odd letters among the first i pairs. -/
def rankCopyCount (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (rankCopyCount g i) (i+1-g i)

theorem rankCopyCount_le (g : ℕ → ℕ) (i : ℕ) : rankCopyCount g i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
      rw [rankCopyCount]
      exact max_le (ih.trans (Nat.le_succ i)) (Nat.sub_le _ _)

theorem rankCopyCount_lower (g : ℕ → ℕ) (hg : Monotone g) (i : ℕ) :
    i-g i ≤ rankCopyCount g i := by
  cases i with
  | zero => simp [rankCopyCount]
  | succ i =>
      calc
        _ ≤ i+1-g i := Nat.sub_le_sub_left (hg (Nat.le_succ i)) _
        _ ≤ _ := le_max_right _ _

theorem rankCopyCount_step (g : ℕ → ℕ) (hg : Monotone g) (i : ℕ) :
    rankCopyCount g (i+1)=rankCopyCount g i ∨
      rankCopyCount g (i+1)=rankCopyCount g i+1 := by
  have hlo := rankCopyCount_lower g hg i
  have hhi : i+1-g i ≤ rankCopyCount g i+1 := by omega
  have hmono : rankCopyCount g i ≤ rankCopyCount g (i+1) := le_max_left _ _
  have hupper : rankCopyCount g (i+1) ≤ rankCopyCount g i+1 := by
    rw [rankCopyCount]
    exact max_le (Nat.le_succ _) hhi
  omega

/-- Count of exceptional odd ranks before pair i. -/
def rankCopyExceptions (g : ℕ → ℕ) (i : ℕ) : ℕ := i-rankCopyCount g i

theorem rankCopyExceptions_le (g : ℕ → ℕ) (hg : Monotone g) (i : ℕ) :
    rankCopyExceptions g i ≤ g i := by
  unfold rankCopyExceptions
  have H := rankCopyCount_lower g hg i
  omega

theorem rankCopyExceptions_step (g : ℕ → ℕ) (hg : Monotone g) (i : ℕ) :
    rankCopyExceptions g (i+1)=rankCopyExceptions g i ∨
      rankCopyExceptions g (i+1)=rankCopyExceptions g i+1 := by
  have h := rankCopyCount_step g hg i
  have hi := rankCopyCount_le g i
  have hj := rankCopyCount_le g (i+1)
  unfold rankCopyExceptions
  omega

/-- Even ranks are fresh; at an ordinary odd rank use the next
even-rank source, and at an exceptional odd rank use a fresh letter. -/
def rankCopyTape (g : ℕ → ℕ) (E O : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if n%2=0 then E (n/2)
  else if rankCopyCount g (n/2+1)=rankCopyCount g (n/2) then O (n/2)
  else E (rankCopyCount g (n/2))

theorem rankCopyTape_even (g : ℕ → ℕ) (E O : ℕ → Fin 2) (i : ℕ) :
    rankCopyTape g E O (2*i)=E i := by
  unfold rankCopyTape
  rw [if_pos (show (2*i)%2=0 by omega),show (2*i)/2=i by omega]

theorem rankCopyTape_copied (g : ℕ → ℕ) (E O : ℕ → Fin 2) (i : ℕ)
    (h : rankCopyExceptions g (i+1)=rankCopyExceptions g i) :
    rankCopyTape g E O (2*i+1)=
      rankCopyTape g E O (2*(i-rankCopyExceptions g i)) := by
  have hi := rankCopyCount_le g i
  have hj := rankCopyCount_le g (i+1)
  unfold rankCopyExceptions at h
  have hc : rankCopyCount g (i+1) ≠ rankCopyCount g i := by omega
  have he : i-rankCopyExceptions g i=rankCopyCount g i := by
    unfold rankCopyExceptions
    omega
  rw [rankCopyTape_even,he]
  unfold rankCopyTape
  rw [if_neg (show (2*i+1)%2 ≠ 0 by omega),show (2*i+1)/2=i by omega,if_neg hc]

/-- On a rank tape with a finite initial word of length L, this
counts incorrect predictions at the odd steps. -/
def rankCopyMisses (x : ℕ → Fin 2) (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
      let h := rankCopyMisses x L i
      if x (L+2*i+1)=x (L+2*(i-h)) then h else h+1

theorem rankCopyMisses_le (x : ℕ → Fin 2) (L i : ℕ) :
    rankCopyMisses x L i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
      rw [rankCopyMisses]
      split <;> omega

/-- An ordinary copy cannot cause an incorrect prediction when the
predictor has caught up with the exception count. -/
theorem rankCopyMisses_le_exceptions (x : ℕ → Fin 2) (L : ℕ) (F : ℕ → ℕ)
    (hzero : F 0=0)
    (hstep : ∀ i,F (i+1)=F i ∨ F (i+1)=F i+1)
    (hcopy : ∀ i,F (i+1)=F i → x (L+2*i+1)=x (L+2*(i-F i))) :
    ∀ i,rankCopyMisses x L i ≤ F i := by
  intro i
  induction i with
  | zero => rw [rankCopyMisses,hzero]
  | succ i ih =>
      rcases hstep i with hs | hs
      · by_cases he : rankCopyMisses x L i=F i
        · have hmatch : x (L+2*i+1)=x (L+2*(i-rankCopyMisses x L i)) := by
            rw [he]
            exact hcopy i hs
          rw [rankCopyMisses,if_pos hmatch,hs]
          exact ih
        · rw [rankCopyMisses,hs]
          split <;> omega
      · rw [rankCopyMisses,hs]
        split <;> omega

/-- A countdown aligns both heads after a finite initial segment.
The second coordinate records a free even step, a held even step
with its cached letter, or an odd prediction. -/
private abbrev RankCopyControl (L : ℕ) :=
  Fin (L+1) × (Option (Fin 2) ⊕ Fin 2)

private def rankCopyWaiting (L n : ℕ) : RankCopyControl L :=
  (⟨L-n,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,Sum.inl none)

private def rankCopyEven (L : ℕ) (c : Option (Fin 2)) : RankCopyControl L :=
  (0,Sum.inl c)

private def rankCopyOdd (L : ℕ) (c : Fin 2) : RankCopyControl L :=
  (0,Sum.inr c)

private def rankCopyAdvance {L : ℕ} (s : RankCopyControl L)
    (obs a : Fin 2) : RankCopyControl L × Bool :=
  if s.1=0 then
    match s.2 with
    | Sum.inl none => (rankCopyOdd L obs,true)
    | Sum.inl (some c) => (rankCopyOdd L c,false)
    | Sum.inr c =>
        if a=c then (rankCopyEven L none,true)
        else (rankCopyEven L (some c),false)
  else
    ((⟨s.1.val-1,(Nat.sub_le _ _).trans_lt s.1.isLt⟩,Sum.inl none),true)

private def rankCopyWager {L : ℕ} (s : RankCopyControl L) (a : Fin 2) : ℚ :=
  match s.2 with
  | Sum.inl _ => 1/2
  | Sum.inr c => if a=c then 3/4 else 1/4

private theorem rankCopyWager_nonneg {L : ℕ} (s : RankCopyControl L) (a : Fin 2) :
    0 ≤ rankCopyWager s a := by
  rcases s with ⟨d,p⟩
  cases p with
  | inl c => norm_num [rankCopyWager]
  | inr c =>
      by_cases h : a=c <;> norm_num [rankCopyWager,h]

private theorem rankCopyWager_sum {L : ℕ} (s : RankCopyControl L) :
    ∑ a : Fin 2,rankCopyWager s a=1 := by
  rcases s with ⟨d,p⟩
  cases p with
  | inl c => norm_num [rankCopyWager,Fin.sum_univ_two]
  | inr c =>
      fin_cases c <;> norm_num [rankCopyWager,Fin.sum_univ_two]

private def rankCopyGambler (L : ℕ) :
    AdaptiveMultiheadGambler (Fin 2) (RankCopyControl L) 1 where
  alphabet_card := by simp
  start := rankCopyWaiting L 0
  step s obs a :=
    let r := rankCopyAdvance s (obs 0) a
    (r.1,fun _ => r.2)
  bet := rankCopyWager
  bet_nonneg := rankCopyWager_nonneg
  bet_sum := rankCopyWager_sum

private def rankCopyCapital (L : ℕ) (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  (rankCopyGambler L).finiteNormalizedCapital (prefixList x n)

private theorem rankCopy_run_next (L : ℕ) (x : ℕ → Fin 2) (n p : ℕ)
    (s : RankCopyControl L)
    (h : (rankCopyGambler L).run x n=(s,fun _ => p)) :
    (rankCopyGambler L).run x (n+1)=
      ((rankCopyAdvance s (x p) (x n)).1,
        fun _ => p+(rankCopyAdvance s (x p) (x n)).2.toNat) := by
  calc
    _ = ((rankCopyAdvance ((rankCopyGambler L).run x n).1
          (x (((rankCopyGambler L).run x n).2 0)) (x n)).1,
        fun i => ((rankCopyGambler L).run x n).2 i+
          (rankCopyAdvance ((rankCopyGambler L).run x n).1
            (x (((rankCopyGambler L).run x n).2 0)) (x n)).2.toNat) := rfl
    _ = _ := by rw [h]

private theorem rankCopy_run_waiting (L : ℕ) (x : ℕ → Fin 2) (n : ℕ) (hn : n ≤ L) :
    (rankCopyGambler L).run x n=(rankCopyWaiting L n,fun _ => n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := ih (by omega)
      have hne : (rankCopyWaiting L n).1 ≠ 0 := by
        intro he
        have H := congrArg Fin.val he
        change L-n=0 at H
        omega
      have hdec :
          (⟨(rankCopyWaiting L n).1.val-1,
            (Nat.sub_le _ _).trans_lt (rankCopyWaiting L n).1.isLt⟩ : Fin (L+1)) =
            (rankCopyWaiting L (n+1)).1 :=
        Fin.ext (by change L-n-1=L-(n+1); omega)
      calc
        _ = ((rankCopyAdvance (rankCopyWaiting L n) (x n) (x n)).1,
            fun _ => n+(rankCopyAdvance (rankCopyWaiting L n) (x n) (x n)).2.toNat) :=
          rankCopy_run_next L x n n _ h
        _ = _ := by
          simp only [rankCopyAdvance,if_neg hne,hdec,Bool.toNat_true]
          rfl

private theorem rankCopy_run_aligned (L : ℕ) (x : ℕ → Fin 2) :
    (rankCopyGambler L).run x L=(rankCopyEven L none,fun _ => L) := by
  rw [rankCopy_run_waiting L x L le_rfl]
  have he : rankCopyWaiting L L=rankCopyEven L none := by
    unfold rankCopyWaiting rankCopyEven
    exact congrArg (fun d : Fin (L+1) => (d,Sum.inl (none : Option (Fin 2))))
      (Fin.ext (Nat.sub_self L))
  rw [he]

private theorem rankCopy_cap_next (L : ℕ) (x : ℕ → Fin 2) (n p : ℕ)
    (s : RankCopyControl L)
    (h : (rankCopyGambler L).run x n=(s,fun _ => p)) :
    rankCopyCapital L x (n+1)=rankCopyCapital L x n*(rankCopyGambler L).factor s (x n) := by
  unfold rankCopyCapital
  rw [AdaptiveMultiheadGambler.prefixList_snoc',
    AdaptiveMultiheadGambler.finiteNormalizedCapital_snoc,
    AdaptiveMultiheadGambler.finiteBetState_prefix,AdaptiveMultiheadGambler.betState,h]

private theorem rankCopy_factor_waiting (L n : ℕ) (a : Fin 2) :
    (rankCopyGambler L).factor (rankCopyWaiting L n) a=1 := by
  norm_num [AdaptiveMultiheadGambler.factor,rankCopyGambler,rankCopyWager,rankCopyWaiting]

private theorem rankCopy_factor_even (L : ℕ) (c : Option (Fin 2)) (a : Fin 2) :
    (rankCopyGambler L).factor (rankCopyEven L c) a=1 := by
  norm_num [AdaptiveMultiheadGambler.factor,rankCopyGambler,rankCopyWager,rankCopyEven]

private theorem rankCopy_factor_odd (L : ℕ) (c a : Fin 2) :
    (rankCopyGambler L).factor (rankCopyOdd L c) a=
      if a=c then (3/2 : ℝ) else 1/2 := by
  by_cases h : a=c <;>
    norm_num [AdaptiveMultiheadGambler.factor,rankCopyGambler,rankCopyWager,rankCopyOdd,h]

private theorem rankCopy_cap_waiting (L : ℕ) (x : ℕ → Fin 2) (n : ℕ) (hn : n ≤ L) :
    rankCopyCapital L x n=1 := by
  induction n with
  | zero => exact (rankCopyGambler L).finiteNormalizedCapital_nil
  | succ n ih =>
      have h : n ≤ L := by omega
      rw [rankCopy_cap_next L x n n _ (rankCopy_run_waiting L x n h),
        rankCopy_factor_waiting,ih h,mul_one]

private theorem rankCopy_pair_step (L : ℕ) (x : ℕ → Fin 2) (t p : ℕ) (c : Fin 2)
    (hr : (rankCopyGambler L).run x t=(rankCopyOdd L c,fun _ => p)) :
    (rankCopyGambler L).run x (t+2)=
      ((if x t=c then rankCopyOdd L (x (p+1)) else rankCopyOdd L c),
        fun _ => if x t=c then p+2 else p) ∧
    rankCopyCapital L x (t+2)=rankCopyCapital L x t*
      (if x t=c then (3/2 : ℝ) else 1/2) := by
  have H := rankCopy_run_next L x t p _ hr
  have hc := rankCopy_cap_next L x t p _ hr
  rw [rankCopy_factor_odd] at hc
  by_cases h : x t=c
  · have hmid : (rankCopyGambler L).run x (t+1)=(rankCopyEven L none,fun _ => p+1) := by
      simpa [rankCopyAdvance,rankCopyOdd,h] using H
    have hlast : (rankCopyGambler L).run x (t+2)=
        (rankCopyOdd L (x (p+1)),fun _ => p+2) :=
      rankCopy_run_next L x (t+1) (p+1) _ hmid
    have he := rankCopy_cap_next L x (t+1) (p+1) _ hmid
    rw [rankCopy_factor_even,mul_one] at he
    exact ⟨by simpa only [if_pos h] using hlast,he.trans hc⟩
  · have hmid : (rankCopyGambler L).run x (t+1)=(rankCopyEven L (some c),fun _ => p) := by
      simpa [rankCopyAdvance,rankCopyOdd,h] using H
    have hlast : (rankCopyGambler L).run x (t+2)=
        (rankCopyOdd L c,fun _ => p) :=
      rankCopy_run_next L x (t+1) p _ hmid
    have he := rankCopy_cap_next L x (t+1) p _ hmid
    rw [rankCopy_factor_even,mul_one] at he
    exact ⟨by simpa only [if_neg h] using hlast,he.trans hc⟩

/-- At each odd prediction the trailer is one cell beyond the even
source whose letter is cached. An incorrect prediction stalls the
trailer for precisely two steps. -/
private theorem rankCopy_odd_invariant (L : ℕ) (x : ℕ → Fin 2) (i : ℕ) :
    (rankCopyGambler L).run x (L+2*i+1)=
      (rankCopyOdd L (x (L+2*(i-rankCopyMisses x L i))),
        fun _ => L+2*(i-rankCopyMisses x L i)+1) := by
  induction i with
  | zero =>
      exact rankCopy_run_next L x L L _ (rankCopy_run_aligned L x)
  | succ i ih =>
      let t := L+2*i+1
      let p := L+2*(i-rankCopyMisses x L i)+1
      let c := x (L+2*(i-rankCopyMisses x L i))
      have hi := rankCopyMisses_le x L i
      have H := (rankCopy_pair_step L x t p c ih).1
      have ht : L+2*(i+1)+1=t+2 := by dsimp [t]; omega
      rw [ht]
      by_cases h : x t=c
      · have hm : rankCopyMisses x L (i+1)=rankCopyMisses x L i := by
          rw [rankCopyMisses]
          exact if_pos h
        have hp : L+2*(i+1-rankCopyMisses x L (i+1))=p+1 := by
          rw [hm]
          dsimp [p]
          omega
        rw [hp]
        simpa only [if_pos h] using H
      · have hm : rankCopyMisses x L (i+1)=rankCopyMisses x L i+1 := by
          rw [rankCopyMisses]
          exact if_neg h
        have hp : L+2*(i+1-rankCopyMisses x L (i+1))=
            L+2*(i-rankCopyMisses x L i) := by rw [hm]; omega
        rw [hp]
        simpa only [if_neg h] using H

/-- The capital at an odd prediction depends only on the number of
earlier incorrect predictions. The initial segment costs nothing. -/
private theorem rankCopy_odd_capital (L : ℕ) (x : ℕ → Fin 2) (i : ℕ) :
    rankCopyCapital L x (L+2*i+1)=
      (3/2 : ℝ)^(i-rankCopyMisses x L i)*(1/2 : ℝ)^(rankCopyMisses x L i) := by
  induction i with
  | zero =>
      have H := rankCopy_cap_next L x L L _ (rankCopy_run_aligned L x)
      rw [rankCopy_factor_even,rankCopy_cap_waiting L x L le_rfl,mul_one] at H
      simpa only [Nat.mul_zero,Nat.add_zero,rankCopyMisses,Nat.sub_zero,pow_zero,one_mul] using H
  | succ i ih =>
      let t := L+2*i+1
      let p := L+2*(i-rankCopyMisses x L i)+1
      let c := x (L+2*(i-rankCopyMisses x L i))
      have hi := rankCopyMisses_le x L i
      have H := (rankCopy_pair_step L x t p c (rankCopy_odd_invariant L x i)).2
      have ht : L+2*(i+1)+1=t+2 := by dsimp [t]; omega
      rw [ht,H,show rankCopyCapital L x t=
        (3/2 : ℝ)^(i-rankCopyMisses x L i)*(1/2 : ℝ)^rankCopyMisses x L i from ih]
      by_cases h : x t=c
      · have hm : rankCopyMisses x L (i+1)=rankCopyMisses x L i := by
          rw [rankCopyMisses]
          exact if_pos h
        have he : i + 1 - rankCopyMisses x L i =
            i - rankCopyMisses x L i + 1 := by omega
        rw [if_pos h, hm, he, pow_succ]
        ring
      · have hm : rankCopyMisses x L (i+1)=rankCopyMisses x L i+1 := by
          rw [rankCopyMisses]
          exact if_neg h
        have he : i + 1 - (rankCopyMisses x L i + 1) =
            i - rankCopyMisses x L i := by omega
        rw [if_neg h, hm, he, pow_succ]
        ring

/-- Sparse exceptional odd ranks give a two-head exponential
winner. No distribution assumption is needed for this conclusion. -/
theorem rankCopy_not_dimensionNormal (x : ℕ → Fin 2) (L : ℕ) (F : ℕ → ℕ)
    (hzero : F 0=0)
    (hstep : ∀ i,F (i+1)=F i ∨ F (i+1)=F i+1)
    (hcopy : ∀ i,F (i+1)=F i → x (L+2*i+1)=x (L+2*(i-F i)))
    (hsparse : ∀ᶠ i : ℕ in atTop,8*F i ≤ i) :
    ¬ DimensionNormal 2 x := by
  have hmiss := rankCopyMisses_le_exceptions x L F hzero hstep hcopy
  obtain ⟨K,hK⟩ := eventually_atTop.mp hsparse
  let e := Fintype.equivFin (RankCopyControl L)
  let G := reindexAdaptive (rankCopyGambler L) e
  have hcap (n : ℕ) :
      G.finiteNormalizedCapital (prefixList x n)=rankCopyCapital L x n := by
    unfold G rankCopyCapital AdaptiveMultiheadGambler.finiteNormalizedCapital
      AdaptiveMultiheadGambler.finiteFactors
    rw [reindexAdaptive_trace]
  have hgain : ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)) := by
    let a : ℝ := (2 : ℝ)^(1/32 : ℝ)
    refine ⟨a,Real.one_lt_rpow (by norm_num) (by norm_num),?_⟩
    intro N
    let k := N+K+L+1
    let i := 8*k
    let n := L+2*i+1
    have hkn : K ≤ i := by dsimp [i,k]; omega
    have hsmall := hK i hkn
    have hFk : F i ≤ k := by
      have hsmall' : 8 * F i ≤ 8 * k := hsmall
      omega
    have hH : rankCopyMisses x L i ≤ k := (hmiss i).trans hFk
    have hn : N ≤ n := by dsimp [n,i,k]; omega
    have hnupper : n ≤ 32*k := by dsimp [n,i,k]; omega
    have hcast : (n : ℝ) ≤ 32*(k : ℝ) := by exact_mod_cast hnupper
    have ha : a^n ≤ (2 : ℝ)^k := by
      calc
        a^n = (2 : ℝ)^((1/32 : ℝ)*(n : ℝ)) :=
          (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (1/32 : ℝ) n).symm
        _ ≤ (2 : ℝ)^(k : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          calc
            (1/32 : ℝ)*(n : ℝ) ≤ (1/32 : ℝ)*(32*(k : ℝ)) :=
              mul_le_mul_of_nonneg_left hcast (by norm_num)
            _ = _ := by ring
        _ = _ := Real.rpow_natCast _ _
    refine ⟨n,hn,ha.trans ?_⟩
    change (2 : ℝ)^k ≤ G.finiteNormalizedCapital (prefixList x n)
    rw [hcap n,show rankCopyCapital L x n=
      (3/2 : ℝ)^(i-rankCopyMisses x L i)*(1/2 : ℝ)^rankCopyMisses x L i
        from rankCopy_odd_capital L x i]
    have hcorrect : 7*k ≤ i-rankCopyMisses x L i := by
      have hi : i = 8 * k := rfl
      omega
    calc
      _ ≤ ((3/2 : ℝ)^7*(1/2 : ℝ))^k := by
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (3/2 : ℝ)^(7*k)*(1/2 : ℝ)^k := by rw [mul_pow,pow_mul]
      _ ≤ _ := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hcorrect)
        (pow_right_anti₀ (by norm_num) (by norm_num) hH)
        (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
  have hlt := adim_lt_one_of_adaptiveExponentialGain (b:=2) (h:=2)
    (by decide) (by decide) G x hgain
  exact ne_of_lt hlt

/-- A causal selector with this prescribed copied output fails
two-head dimension normality whenever the constructed physical tape
is all-head normal. The finite access word is retained. -/
theorem selectorRankCopy_deficient {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (u : List (Fin 2)) (hu : S.run S.start u∈C)
    (hk : ∃ s∈C,S.keep s=true)
    (g : ℕ → ℕ) (hg : Monotone g) (hsparse : ∀ᶠ i : ℕ in atTop,8*g i ≤ i)
    (E O z : ℕ → Fin 2)
    (hx : AllHeadNormal (selectorCausalTape S u (rankCopyTape g E O) z)) :
    let x := selectorCausalTape S u (rankCopyTape g E O) z
    PositiveDensity (selectorPhysicalFlag S x) ∧
      ¬ DimensionNormal 2 (output x (selectorPhysicalFlag S x)) := by
  let y := rankCopyTape g E O
  let x := selectorCausalTape S u y z
  have hn : IsNormal x := selectorDimensionNormal_isNormal (by decide) (by decide : 0<1)
    x (hx 1 (by decide))
  have hp : PositiveDensity (selectorPhysicalFlag S x) :=
    selectorCausalTape_proper_of_normal S C hC u hu hk y z hn
  let v := output x (selectorPhysicalFlag S x)
  let L := (S.select S.start u).length
  have ht (i : ℕ) : v (L+i)=y i :=
    selectorCausalTape_output_tail S u y z hp i
  refine ⟨hp,rankCopy_not_dimensionNormal v L (rankCopyExceptions g) rfl
    (rankCopyExceptions_step g hg) ?_ ?_⟩
  · intro i hi
    calc
      _ = y (2*i+1) := by
        simpa only [← Nat.add_assoc] using ht (2*i+1)
      _ = y (2*(i-rankCopyExceptions g i)) := rankCopyTape_copied g E O i hi
      _ = _ := (ht _).symm
  · exact hsparse.mono (fun i hi => (Nat.mul_le_mul_left 8
      (rankCopyExceptions_le g hg i)).trans hi)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.rankCopyCount_le
#print axioms Agafonov.Algthermo.rankCopyCount_lower
#print axioms Agafonov.Algthermo.rankCopyCount_step
#print axioms Agafonov.Algthermo.rankCopyExceptions_le
#print axioms Agafonov.Algthermo.rankCopyExceptions_step
#print axioms Agafonov.Algthermo.rankCopyTape_even
#print axioms Agafonov.Algthermo.rankCopyTape_copied
#print axioms Agafonov.Algthermo.rankCopyMisses_le
#print axioms Agafonov.Algthermo.rankCopyMisses_le_exceptions
#print axioms Agafonov.Algthermo.rankCopy_not_dimensionNormal
#print axioms Agafonov.Algthermo.selectorRankCopy_deficient
