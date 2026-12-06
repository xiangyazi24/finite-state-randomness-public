module
public import Agafonov.Algthermo.AdaptiveStateDensity
public import Agafonov.Algthermo.AdaptiveCapitalRate
public import Agafonov.Algthermo.AffineGambling
@[expose] public section

/-!
# Quantitative density from finite leader trials

The movement cone in *Selection-based multi-head Kamae–Weiss*
(§3.14.5) needs bounds uniform over tapes entering the same closed
class. A quantitative candidate rate and a fixed trial length give
a lower bound on the density of the events forced by matching trials.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped Classical

/-- A uniform lower speed for the trailer gives a uniform lower density of
arrivals at a prescribed side word on every normal tape. -/
theorem trialCandidate_lowerRate {b q : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (x : ℕ → Fin b) (hx : IsNormal x)
    (L K : ℕ) (U : List (Fin b)) (hU : U.length = L+1)
    (a : ℝ) (ha : 0 < a) (hs : ∀ᶠ n : ℕ in atTop, a*(n : ℝ) ≤ G.position x n 0) :
    ∀ᶠ n : ℕ in atTop, a/(4*(b : ℝ)^U.length)*(n : ℝ) ≤
      (retained (trialCandidate G x L K U) n : ℝ) := by
  obtain ⟨N,hN⟩ := hx U 2 (by decide)
  let D := 2*(b : ℝ)^U.length
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt ((2*D*((K : ℝ)+1)+(N : ℝ))/a)
  have heq (n : ℕ) : trailerCandidateCount G x U K n = retained (trialCandidate G x L K U) n := by
    have hp : (fun t => K ≤ t ∧ trailerWordArrival G x U t) = trialCandidate G x L K U := by
      funext t
      apply propext
      simp only [trialCandidate,trailerWordArrival,beq_iff_eq]
      change (K ≤ t ∧ trailerArrival G x t = true ∧
        prefixList (fun j => x (G.position x t 0+j)) U.length = U) ↔ _
      rw [hU]
      rfl
    rw [trailerCandidateCount,hp]
    rfl
  filter_upwards [hs,eventually_ge_atTop J] with n hn hJn
  have hlarge : 2*D*((K : ℝ)+1)+(N : ℝ) ≤ (n : ℝ)*a :=
    (div_le_iff₀ ha).mp (hJ.le.trans (Nat.cast_le.mpr hJn))
  have hposN : N ≤ G.position x n 0 := by
    have hnonneg : 0 ≤ 2*D*((K : ℝ)+1) := by positivity
    have hr : (N : ℝ) ≤ G.position x n 0 := by linarith only [hn,hlarge,hnonneg]
    exact_mod_cast hr
  have hword : (G.position x n 0 : ℝ) ≤ D*(blockCount x U (G.position x n 0) : ℝ) := by
    have hnorm := hN (G.position x n 0) hposN
    have hnat : G.position x n 0 ≤ 2*(b^U.length*blockCount x U (G.position x n 0)) := by omega
    dsimp [D]
    exact (by exact_mod_cast hnat : (G.position x n 0 : ℝ) ≤
      2*((b : ℝ)^U.length*(blockCount x U (G.position x n 0) : ℝ))).trans_eq (by ring)
  have HC := trailerCandidateCount_lower G x U K n
  rw [heq] at HC
  have hcast : (blockCount x U (G.position x n 0) : ℝ) ≤
      1+(K : ℝ)+(retained (trialCandidate G x L K U) n : ℝ) := by exact_mod_cast HC
  have hcap := mul_le_mul_of_nonneg_left hcast hD.le
  rw [show 4*(b : ℝ)^U.length = 2*D by dsimp [D]; ring]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
  have haN : 2*D*((K : ℝ)+1) ≤ a*(n : ℝ) := by
    linarith only [hlarge,Nat.cast_nonneg (α := ℝ) N]
  have hsmall := hn.trans (hword.trans hcap)
  nlinarith only [haN,hsmall]

private theorem eventually_targetRate_of_log_bound {b q : ℕ}
    (hb : 2 ≤ b) (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : DimensionNormal 2 x) (V : ℕ → Prop)
    (A E C : ℝ) (hA : 0 < A) (hE : 0 ≤ E)
    (hpos : ∀ n, 0 < G.finiteNormalizedCapital (prefixList x n))
    (hbound : ∀ᶠ n : ℕ in atTop, A*(n : ℝ)-E*(retained V n : ℝ)+C ≤
      Real.log (G.finiteNormalizedCapital (prefixList x n))) :
    ∀ᶠ n : ℕ in atTop, A/(4*(E+1))*(n : ℝ) ≤ (retained V n : ℝ) := by
  let ε := A/(4*(E+1))
  have hEn : 0 < E+1 := by linarith
  have hε : 0 < ε := div_pos hA (by positivity)
  have hcost : E*ε ≤ A/4 := by
    calc
      _ ≤ (E+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = _ := by dsimp [ε]; field_simp [hEn.ne']
  by_contra hn
  have hfail : ∀ N : ℕ, ∃ n ≥ N, (retained V n : ℝ) < ε*(n : ℝ) := by
    intro N
    by_contra hh
    apply hn
    apply eventually_atTop.mpr
    exact ⟨N,fun n hN => le_of_not_gt (fun hlt => hh ⟨n,hN,hlt⟩)⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp hbound
  obtain ⟨J,hJ⟩ := exists_nat_gt (4*|C|/A)
  have hg : ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)) := by
    apply exponentialGain_of_log_subsequence _ (A/2) (by positivity)
    intro N
    obtain ⟨n,hn,hl⟩ := hfail (max N (max K J))
    have hN : N ≤ n := (le_max_left _ _).trans hn
    have hkn : K ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hjn : J ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have ha := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg n)
    have hb' := mul_le_mul_of_nonneg_left hl.le hE
    have hc : 4*|C| ≤ (n : ℝ)*A :=
      (div_le_iff₀ hA).mp (hJ.le.trans (Nat.cast_le.mpr hjn))
    exact ⟨n,hN,hpos n,by nlinarith only [hK n hkn,ha,hb',hc,neg_abs_le C]⟩
  exact (ne_of_lt (adim_lt_one_of_adaptiveExponentialGain hb (by decide : 0 < 2) G x hg)) hx

/-- A classwise candidate-density bound yields an explicit lower
density of any event forced by the distinguished trial words. -/
theorem trialTarget_lowerRate {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : DimensionNormal 2 x)
    (L K : ℕ) (hK : 0 < K) (hfit : G.position x K 0+(L+1) ≤ K)
    (U : List (Fin b)) (W : Fin q → Fin M → Fin b)
    (V : ℕ → Prop) (δ : ℝ) (hδ : 0 < δ)
    (hcandidate : ∀ᶠ n : ℕ in atTop, δ*(n : ℝ) ≤ (retained (trialCandidate G x L K U) n : ℝ))
    (hword : ∀ t, trialCandidate G x L K U t →
      (∀ j : Fin M, x (t+j.val) = W (G.betState x t) j) → ∃ j ≤ M, V (t+j)) :
    let g := Real.log (trialBalance b M M false : ℝ)
    let e := |Real.log (trialBalance b M M true : ℝ)-g|
    ∀ᶠ n : ℕ in atTop, (δ*g/(M : ℝ))/(4*(2*e+1))*(n : ℝ) ≤ (retained V n : ℝ) := by
  intro g e
  let P := trialCandidate G x L K U
  let p := trialPlan hM W P (G.betState x) x
  let m := trialMemoryRun hM W P (G.betState x) x
  let F := fun t => trialFinishes (p t)
  let B := fun t => trialFails W (p t) (x t)
  let d := Real.log (trialBalance b M M true : ℝ)-g
  have hg : 0 < g := Real.log_pos (by exact_mod_cast trialBalance_good_gt_one hb hM)
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have he : 0 ≤ e := abs_nonneg d
  obtain ⟨r,H,hpos,C,hcap⟩ := exists_trialLogCapital hb hM G x L K hK hfit U W
  have hfail (t : ℕ) (ht : B t) : F t := by
    obtain ⟨z,hz,he',_⟩ := ht
    exact ⟨z,hz,he'⟩
  have hcharge (n : ℕ) : retained B n ≤ 2*retained V (n+1) := by
    apply retained_disjoint_window_charge B V M n hM
    · intro t u htu ht hu
      exact trialCompletion_spacing hM W P (G.betState x) x t u htu (hfail t ht) (hfail u hu)
    · intro t _ ht
      obtain ⟨a,ha,hPa,hw⟩ := trialFails_word hM W P (G.betState x) x t ht
      obtain ⟨j,hj,hv⟩ := hword a hPa hw
      exact ⟨a+j,by omega,by omega,hv⟩
  apply eventually_targetRate_of_log_bound hb H x hx V (δ*g/(M : ℝ)) (2*e)
    (C-g-2*e) (by positivity) (by positivity) hpos
  filter_upwards [hcandidate,eventually_ge_atTop K] with n hn hkn
  have hc := trialCompleted_count_lower hM W P (G.betState x) x n
  have hpr : trialProgress (m n) < M := trialProgress_lt hM _
  have hc' : (retained P n : ℝ) ≤ (M : ℝ)*(retained F n : ℝ)+M := by
    exact_mod_cast (hc.trans (Nat.add_le_add_left hpr.le _))
  have ht : δ*(n : ℝ)/(M : ℝ) ≤ (retained F n : ℝ)+1 := by
    apply (div_le_iff₀ hMR).mpr
    calc
      _ ≤ (M : ℝ)*(retained F n : ℝ)+M := hn.trans hc'
      _ = _ := by ring
  have hvisit : retained V (n+1) ≤ retained V n+1 := by
    rw [retained_succ]
    split <;> omega
  have hbcount : (retained B n : ℝ) ≤ 2*((retained V n : ℝ)+1) := by
    exact_mod_cast (hcharge n).trans (Nat.mul_le_mul_left 2 hvisit)
  have hcost := mul_le_mul_of_nonneg_right hbcount he
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le d) (Nat.cast_nonneg (retained B n))
  have hgood := mul_le_mul_of_nonneg_right ht hg.le
  have hh : C+(retained F n : ℝ)*g+(retained B n : ℝ)*d ≤
      Real.log (H.finiteNormalizedCapital (prefixList x n)) := hcap n hkn
  have heq : δ*g/(M : ℝ)*(n : ℝ) = (δ*(n : ℝ)/(M : ℝ))*g := by ring
  rw [heq]
  change (retained B n : ℝ)*(-e) ≤ (retained B n : ℝ)*d at hneg
  rw [mul_neg] at hneg
  linarith only [hcost,hneg,hgood,hh]

end Agafonov.Algthermo.Heads
