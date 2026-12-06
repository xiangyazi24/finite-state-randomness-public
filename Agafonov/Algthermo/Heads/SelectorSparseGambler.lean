module
public import Agafonov.Algthermo.Heads.SelectorSparseLag
public import Agafonov.Algthermo.AdaptiveAlphabetBalance
public import Agafonov.Algthermo.AdaptiveCapitalRate
public import Agafonov.Algthermo.AffineGambling
public import Agafonov.AdaptiveEmbedding
@[expose] public section

/-!
# Finite sparse predictor on the selected tape

The output gamble in *Selection-based multi-head Kamae–Weiss*
(§3.14.16) can carry a sparse mismatch clock. The finite state
holds the cached even bit, the pair phase and the test residue.
Every tested mismatch uses exactly two trailer holds.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped BigOperators Classical

noncomputable section

/-- Residue and even or odd phase with the saved source bit. -/
abbrev SparseSelectorControl (P : ℕ) := Fin P × (Option (Fin 2) ⊕ Fin 2)

def sparseControlPeriod {P : ℕ} (hp : 0 < P) (i : ℕ) : Fin P :=
  ⟨i%P,Nat.mod_lt _ hp⟩

def sparseControlNext {P : ℕ} (s : Fin P) : Fin P :=
  sparseControlPeriod (Nat.zero_lt_of_lt s.isLt) (s.val+1)

private theorem sparseControlNext_period {P : ℕ} (hP : 0 < P) (i : ℕ) :
    sparseControlNext (sparseControlPeriod hP i) = sparseControlPeriod hP (i+1) := by
  apply Fin.ext
  change ((i%P)+1)%P = (i+1)%P
  simp only [Nat.add_mod,Nat.mod_mod]

def sparsePredictionStep {P : ℕ} (s : SparseSelectorControl P) (obs a : Fin 2) :
    SparseSelectorControl P × Bool :=
  match s.2 with
  | .inl none => ((s.1,.inr obs),true)
  | .inl (some c) => ((s.1,.inr c),false)
  | .inr c =>
      if s.1.val = 0 ∧ a ≠ c then ((sparseControlNext s.1,.inl (some c)),false)
      else ((sparseControlNext s.1,.inl none),true)

def sparsePredictionWager {P : ℕ} (θ : ℚ) (s : SparseSelectorControl P) (a : Fin 2) : ℚ :=
  match s.2 with
  | .inl _ => 1/2
  | .inr c => if s.1.val = 0 then (if a = c then (1+θ)/2 else (1-θ)/2) else 1/2

/-- A finite betting table testing every `P`-th odd pair. -/
def sparseSelectorGambler (P : ℕ) (hP : 0 < P) (θ : ℚ) (hθ : 0 ≤ θ) (hmax : θ ≤ 1) :
    AdaptiveMultiheadGambler (Fin 2) (SparseSelectorControl P) 1 where
  alphabet_card := by simp
  start := (sparseControlPeriod hP 0,.inl none)
  step s obs a := let r := sparsePredictionStep s (obs 0) a; (r.1,fun _ => r.2)
  bet := sparsePredictionWager θ
  bet_nonneg := by
    rintro ⟨i,c|c⟩ a
    · norm_num [sparsePredictionWager]
    · by_cases hi : i.val = 0 <;> by_cases ha : a = c <;> simp [sparsePredictionWager,hi,ha] <;> linarith
  bet_sum := by
    rintro ⟨i,c|c⟩
    · norm_num [sparsePredictionWager,Fin.sum_univ_two]
    · by_cases hi : i.val = 0
      · fin_cases c <;> norm_num [sparsePredictionWager,Fin.sum_univ_two,hi] <;> ring
      · norm_num [sparsePredictionWager,Fin.sum_univ_two,hi]

private theorem sparseSelector_run_next {P : ℕ} {hP : 0 < P} {θ : ℚ} {hθ : 0 ≤ θ} {hmax : θ ≤ 1}
    (x : ℕ → Fin 2) (n p : ℕ) (s : SparseSelectorControl P)
    (h : (sparseSelectorGambler P hP θ hθ hmax).run x n = (s,fun _ => p)) :
    (sparseSelectorGambler P hP θ hθ hmax).run x (n+1) =
      ((sparsePredictionStep s (x p) (x n)).1,fun _ => p+(sparsePredictionStep s (x p) (x n)).2.toNat) := by
  rw [AdaptiveMultiheadGambler.run,h]
  rfl

/-- The physical trailer is one cell beyond its cached even
source at every odd output rank. -/
theorem sparseSelector_odd_run (P : ℕ) (hP : 0 < P) (θ : ℚ) (hθ : 0 ≤ θ) (hmax : θ ≤ 1)
    (x : ℕ → Fin 2) (i : ℕ) :
    let r := sparseSelectorSource P x i
    (sparseSelectorGambler P hP θ hθ hmax).run x (2*i+1) =
      ((sparseControlPeriod hP i,.inr (x (2*r))),fun _ => 2*r+1) := by
  let G := sparseSelectorGambler P hP θ hθ hmax
  intro r
  change G.run x (2*i+1) = ((sparseControlPeriod hP i,.inr (x (2*sparseSelectorSource P x i))),
    fun _ => 2*sparseSelectorSource P x i+1)
  induction i with
  | zero => rfl
  | succ i ih =>
      let t := 2*i+1
      let p := 2*sparseSelectorSource P x i+1
      let c := x (2*sparseSelectorSource P x i)
      let u := sparseControlPeriod hP i
      let v := sparseControlPeriod hP (i+1)
      change G.run x t = ((u,.inr c),fun _ => p) at ih
      have hV : sparseControlNext u = v := sparseControlNext_period hP i
      have hNext := sparseSelector_run_next x t p (u,.inr c) ih
      have htime : 2*(i+1)+1 = (t+1)+1 := by unfold t; omega
      rw [htime]
      by_cases hm : i%P = 0 ∧ x t ≠ c
      · have hcond : u.val = 0 ∧ x t ≠ c := hm
        have hEven : G.run x (t+1) = ((v,.inl (some c)),fun _ => p) := by
          simpa only [sparsePredictionStep,ite_eq_left hcond,hV,Bool.toNat_false,Nat.add_zero] using hNext
        have hP₁ : sparseSelectorSource P x (i+1) = sparseSelectorSource P x i := by
          have hm' : i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-sparseSelectorMisses P x i)) := hm
          unfold sparseSelectorSource
          rw [sparseSelectorMisses,ite_eq_left hm']
          have H := sparseSelectorMisses_le_pair P x i
          omega
        have H := sparseSelector_run_next x (t+1) p (v,.inl (some c)) hEven
        change G.run x ((t+1)+1) = ((v,.inr (x (2*sparseSelectorSource P x (i+1)))),
          fun _ => 2*sparseSelectorSource P x (i+1)+1)
        simpa only [sparsePredictionStep,hP₁,Bool.toNat_false,Nat.add_zero,c,p] using H
      · have hcond : ¬ (u.val = 0 ∧ x t ≠ c) := hm
        have hEven : G.run x (t+1) = ((v,.inl none),fun _ => p+1) := by
          simpa only [sparsePredictionStep,ite_eq_right hcond,hV,Bool.toNat_true] using hNext
        have hP₁ : sparseSelectorSource P x (i+1) = sparseSelectorSource P x i+1 := by
          have hm' : ¬ (i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-sparseSelectorMisses P x i))) := hm
          unfold sparseSelectorSource
          rw [sparseSelectorMisses,ite_eq_right hm',Nat.add_zero]
          have H := sparseSelectorMisses_le_pair P x i
          omega
        have H := sparseSelector_run_next x (t+1) (p+1) (v,.inl none) hEven
        change G.run x ((t+1)+1) = ((v,.inr (x (2*sparseSelectorSource P x (i+1)))),
          fun _ => 2*sparseSelectorSource P x (i+1)+1)
        have haddr : p+1 = 2*(sparseSelectorSource P x i+1) := by unfold p; ring
        simpa only [sparsePredictionStep,hP₁,haddr,Bool.toNat_true] using H

private theorem sparseSelector_even_control (P : ℕ) (hP : 0 < P) (θ : ℚ)
    (hθ : 0 ≤ θ) (hmax : θ ≤ 1) (x : ℕ → Fin 2) (i : ℕ) :
    ∃ r c, (sparseSelectorGambler P hP θ hθ hmax).betState x (2*i) = (r,.inl c) := by
  cases i with
  | zero => exact ⟨_,none,rfl⟩
  | succ i =>
      have ht : 2*(i+1) = (2*i+1)+1 := by omega
      rw [ht,AdaptiveMultiheadGambler.betState,AdaptiveMultiheadGambler.run,
        sparseSelector_odd_run]
      change ∃ r c, (sparsePredictionStep _ _ _).1 = (r,.inl c)
      change ∃ r c, (sparsePredictionStep (sparseControlPeriod hP i,.inr (x (2*sparseSelectorSource P x i)))
        (x (2*sparseSelectorSource P x i+1)) (x (2*i+1))).1 = (r,.inl c)
      simp only [sparsePredictionStep]
      split <;> exact ⟨_,_,rfl⟩

/-- Signed reward at each selected tape position. A tested
prediction gives one on a match and minus one on a mismatch. -/
def sparseSelectorReward (P : ℕ) (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  if n%2 = 1 ∧ (n/2)%P = 0 then
    if x n = x (2*sparseSelectorSource P x (n/2)) then 1 else -1
  else 0

/-- Among tested pairs, each mismatch is one loss instead of
one gain. The sparse lag is therefore determined by the tested
count and the signed output reward. -/
theorem sparseSelectorReward_eq_missCount (P : ℕ) (x : ℕ → Fin 2) (i : ℕ) :
    (∑ n ∈ Finset.range (2*i), sparseSelectorReward P x n) =
      (retained (fun j => j%P = 0) i : ℝ)-2*(sparseSelectorMisses P x i : ℝ) := by
  induction i with
  | zero => simp [retained,sparseSelectorMisses]
  | succ i ih =>
    rw [show 2*(i+1) = (2*i+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      retained_succ,sparseSelectorMisses]
    have hzero : (2*i)%2 ≠ 1 := by omega
    have hone : (2*i+1)%2 = 1 := by omega
    have hdiv : (2*i+1)/2 = i := by omega
    unfold sparseSelectorReward
    rw [ite_eq_right (fun he => hzero he.1),hdiv]
    by_cases h : i%P = 0
    · by_cases he : x (2*i+1) = x (2*sparseSelectorSource P x i)
      · have H : ¬(i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-sparseSelectorMisses P x i))) := fun h' => h'.2 he
        rw [ite_eq_left h,ite_eq_left ⟨hone,h⟩,ite_eq_left he,ite_eq_right H]
        push_cast
        ring
      · have H : i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-sparseSelectorMisses P x i)) := ⟨h,he⟩
        rw [ite_eq_left h,ite_eq_left ⟨hone,h⟩,ite_eq_right he,ite_eq_left H]
        push_cast
        ring
    · have H : ¬(i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-sparseSelectorMisses P x i))) := fun h' => h h'.1
      rw [ite_eq_right h,ite_eq_right (fun h' => h h'.2),ite_eq_right H]
      simp

private theorem sparseSelectorFactor (P : ℕ) (hP : 0 < P) (θ : ℚ)
    (hθ : 0 ≤ θ) (hmax : θ ≤ 1) (x : ℕ → Fin 2) (n : ℕ) :
    let G := sparseSelectorGambler P hP θ hθ hmax
    G.factor (G.betState x n) (x n) = 1+(θ : ℝ)*sparseSelectorReward P x n := by
  intro G
  have he := Nat.mod_add_div n 2
  have hm := Nat.mod_lt n (by decide : 0 < 2)
  by_cases hp : n%2 = 1
  · let i := n/2
    have hn : n = 2*i+1 := by unfold i; omega
    have hs : G.betState x n = (sparseControlPeriod hP i,.inr (x (2*sparseSelectorSource P x i))) := by
      change (G.run x n).1 = _
      rw [hn,sparseSelector_odd_run]
    rw [hs]
    unfold sparseSelectorReward AdaptiveMultiheadGambler.factor
    by_cases hr : i%P = 0 <;> by_cases hx : x n = x (2*sparseSelectorSource P x i) <;>
      norm_num [G,sparseSelectorGambler,sparsePredictionWager,sparseControlPeriod,i,hp,hr,hx] <;> ring
  · have hn : n = 2*(n/2) := by omega
    obtain ⟨r,c,hs⟩ := sparseSelector_even_control P hP θ hθ hmax x (n/2)
    have hstate : G.betState x n = (r,.inl c) := (congrArg (G.betState x) hn).trans hs
    rw [hstate]
    norm_num [G,sparseSelectorGambler,sparsePredictionWager,sparseSelectorReward,
      AdaptiveMultiheadGambler.factor,hp]

private theorem sparseWager_log_lower (v : ℝ) (hv : -(1/2 : ℝ) ≤ v) :
    v-2*v^2 ≤ Real.log (1+v) := by
  have hp : 0 < 1+v := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [inv_eq_one_div,le_sub_comm,div_le_iff₀ hp]
  have H := mul_nonneg (sq_nonneg v) (show 0 ≤ 1+2*v by linarith)
  nlinarith only [H]

/-- A positive signed test density along cofinal prefixes
gives an actual two-head output gambler with dimension loss. -/
theorem sparseSelector_dimension_of_reward (P : ℕ) (hP : 0 < P) (δ : ℚ)
    (hδ : 0 < δ) (hmax : δ ≤ 1) (x : ℕ → Fin 2) (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop)
    (hcorr : ∀ᶠ j in atTop, (δ : ℝ)*(N j : ℝ) ≤ ∑ n ∈ Finset.range (N j), sparseSelectorReward P x n) :
    adim 2 {x} < 1 := by
  let θ : ℚ := δ/4
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθmax : θ ≤ 1 := by unfold θ; linarith
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hmaxR : (δ : ℝ) ≤ 1 := by exact_mod_cast hmax
  have hθR : (θ : ℝ) = (δ : ℝ)/4 := by simp [θ]
  let M := sparseSelectorGambler P hP θ hθ hθmax
  let e := Fintype.equivFin (SparseSelectorControl P)
  let G := reindexAdaptive M e
  have hr (n : ℕ) : |sparseSelectorReward P x n| ≤ 1 := by
    unfold sparseSelectorReward
    split
    · split <;> norm_num
    · norm_num
  have hFactor (n : ℕ) : G.factor (G.betState x n) (x n) =
      1+(θ : ℝ)*sparseSelectorReward P x n := by
    rw [← G.finiteBetState_prefix,AdaptiveMultiheadGambler.finiteBetState]
    change G.factor ((reindexAdaptive M e).wordTrace (prefixList x n)).state (x n) = _
    rw [reindexAdaptive_trace]
    change M.factor (e.symm (e (M.wordTrace (prefixList x n)).state)) (x n) = _
    rw [e.symm_apply_apply,(M.wordTrace_prefix x n).1]
    exact sparseSelectorFactor P hP θ hθ hθmax x n
  have hmargin (n : ℕ) : -(1/2 : ℝ) ≤ (θ : ℝ)*sparseSelectorReward P x n := by
    have H := mul_le_mul_of_nonneg_left (abs_le.mp (hr n)).1 (show 0 ≤ (θ : ℝ) by positivity)
    rw [hθR] at H ⊢
    linarith only [H,hmaxR]
  have hpos (n : ℕ) : 0 < G.factor (G.betState x n) (x n) := by
    rw [hFactor]
    linarith only [hmargin n]
  have hlog (n : ℕ) : (θ : ℝ)*(∑ t ∈ Finset.range n, sparseSelectorReward P x t)-
      2*(θ : ℝ)^2*n ≤ Real.log (G.finiteNormalizedCapital (prefixList x n)) := by
    have hcost : (∑ _t ∈ Finset.range n, 2*(θ : ℝ)^2) = 2*(θ : ℝ)^2*n := by
      simp [nsmul_eq_mul,mul_comm]
    rw [adaptiveTapeLogCapital G x hpos,Finset.mul_sum,← hcost,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro t _
    rw [hFactor]
    refine le_trans ?_ (sparseWager_log_lower _ (hmargin t))
    have hsq : (sparseSelectorReward P x t)^2 ≤ (1 : ℝ)^2 := sq_le_sq.mpr (by simpa using hr t)
    have H := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*(θ : ℝ)^2 by positivity)
    nlinarith only [H]
  apply adim_lt_one_of_adaptiveExponentialGain (by decide) (by decide) G x
  apply exponentialGain_of_log_subsequence _ ((δ : ℝ)^2/8) (by positivity)
  intro k
  obtain ⟨j,hk,hc⟩ := ((hN.eventually (eventually_ge_atTop k)).and hcorr).exists
  refine ⟨N j,hk,adaptiveTapeCapital_pos G x hpos _,le_trans ?_ (hlog (N j))⟩
  have H := mul_le_mul_of_nonneg_left hc (show 0 ≤ (θ : ℝ) by positivity)
  rw [hθR] at H ⊢
  nlinarith only [H]

end
end Agafonov.Algthermo.Heads
