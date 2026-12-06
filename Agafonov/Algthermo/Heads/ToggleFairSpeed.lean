module
public import Agafonov.Algthermo.Heads.ToggleNeutrality
public import Agafonov.Algthermo.Heads.PredictableSignSum
@[expose] public section

/-!
# Uniform fair speed of the toggle

The stopped transport in the restricted blind separator (§2.2)
uses the mean toggle advance of one third. An explicit bounded
phase potential reduces the displacement error to a predictable
signed sum, uniformly over the entrance phase.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators

/-- A physical toggle update written as a finite-word transition. -/
def finiteToggleStep (s : Bool × ℕ) (b : Fin 2) : Bool × ℕ :=
  if b = 1 then (!s.1,s.2) else (false,s.2+(!s.1).toNat)

/-- Finite-word execution gives the same toggle state as the
actual continuation from a reached physical prefix. -/
theorem toggleRun_word (x : ℕ → Fin 2) (N L : ℕ) :
    toggleRun x (N+L) =
      (prefixList (fun i => x (N+i)) L).foldl finiteToggleStep (toggleRun x N) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [show N+(L+1)=N+L+1 by omega,toggleRun,ih,
      AdaptiveMultiheadGambler.prefixList_snoc',List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl

/-- Additive correction for the toggle phase. -/
noncomputable def togglePhasePotential (p : Bool) : ℝ :=
  if p then -(1/3) else 0

private noncomputable def toggleWordDeviation (start : Bool × ℕ) (w : List (Fin 2)) : ℝ :=
  let endState := w.foldl finiteToggleStep start
  (endState.2 : ℝ)-start.2-(w.length : ℝ)/3+
    togglePhasePotential endState.1-togglePhasePotential start.1

private theorem finiteToggle_reward (s : Bool × ℕ) (b : Fin 2) :
    ((finiteToggleStep s b).2 : ℝ)-(s.2 : ℝ)-1/3+
      togglePhasePotential (finiteToggleStep s b).1-togglePhasePotential s.1 =
      (if s.1 then 0 else (2/3 : ℝ))*kernelLetterSign b := by
  rcases s with ⟨p,n⟩
  cases p <;> fin_cases b <;>
    norm_num [finiteToggleStep,togglePhasePotential,kernelLetterSign,Nat.cast_add]

private theorem toggleDeviation_eq_reward (start : Bool × ℕ) (w : List (Fin 2)) :
    toggleWordDeviation start w =
      predictableSignReward (fun u => if (u.foldl finiteToggleStep start).1 then 0 else (2/3 : ℝ)) [] w := by
  let c (u : List (Fin 2)) : ℝ := if (u.foldl finiteToggleStep start).1 then 0 else (2/3)
  have H (u v : List (Fin 2)) :
      toggleWordDeviation start (u++v)-toggleWordDeviation start u =
        predictableSignReward c u v := by
    induction v generalizing u with
    | nil => simp [predictableSignReward]
    | cons a v ih =>
      have hstep : toggleWordDeviation start (u++[a])-toggleWordDeviation start u =
          c u*kernelLetterSign a := by
        unfold toggleWordDeviation c
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
          List.length_singleton,Nat.cast_add,Nat.cast_one]
        have hg := finiteToggle_reward (u.foldl finiteToggleStep start) a
        linarith only [hg]
      have hv := ih (u++[a])
      rw [List.append_assoc,List.singleton_append] at hv
      rw [predictableSignReward]
      linarith only [hstep,hv]
  have hzero : toggleWordDeviation start [] = 0 := by simp [toggleWordDeviation]
  simpa only [List.nil_append,hzero,sub_zero] using H [] w

/-- Upper tail of the centered toggle displacement, uniformly over
either possible phase and every initial physical position. -/
theorem toggleFair_displacement_upper (start : Bool × ℕ) (n : ℕ)
    (hn : 0 < n) (d : ℝ) (hd : 0 < d) :
    Agafonov.wordProb n (fun w =>
      let final := (List.ofFn w).foldl finiteToggleStep start
      d+1/3 < (final.2 : ℝ)-start.2-(n : ℝ)/3) ≤ Real.exp (-d^2/(2*(n : ℝ))) := by
  let c (u : List (Fin 2)) : ℝ := if (u.foldl finiteToggleStep start).1 then 0 else (2/3)
  have H := predictableSignReward_upper_tail c (fun u => by unfold c; split <;> norm_num) n hn d hd
  apply le_trans _ H
  unfold Agafonov.wordProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  obtain ⟨_,h⟩ := Finset.mem_filter.mp hw
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [← toggleDeviation_eq_reward start]
  unfold toggleWordDeviation
  dsimp only [List.length_ofFn]
  cases hphase : ((List.ofFn w).foldl finiteToggleStep start).1 <;>
    cases hstart : start.1 <;> norm_num [hphase,hstart,togglePhasePotential] at * <;> linarith

/-- The lower displacement tail has the same bound as the upper one. -/
theorem toggleFair_displacement_lower (start : Bool × ℕ) (n : ℕ)
    (hn : 0 < n) (d : ℝ) (hd : 0 < d) :
    Agafonov.wordProb n (fun w =>
      let final := (List.ofFn w).foldl finiteToggleStep start
      (final.2 : ℝ)-start.2-(n : ℝ)/3 < -(d+1/3)) ≤ Real.exp (-d^2/(2*(n : ℝ))) := by
  let c (u : List (Fin 2)) : ℝ := if (u.foldl finiteToggleStep start).1 then 0 else (2/3)
  have H := predictableSignReward_upper_tail (fun u => -c u)
    (fun u => by rw [abs_neg]; unfold c; split <;> norm_num) n hn d hd
  apply le_trans _ H
  unfold Agafonov.wordProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  obtain ⟨_,h⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [predictableSignReward_neg,← toggleDeviation_eq_reward start]
  unfold toggleWordDeviation
  dsimp only [List.length_ofFn]
  cases hphase : ((List.ofFn w).foldl finiteToggleStep start).1 <;>
    cases hstart : start.1 <;> norm_num [hphase,hstart,togglePhasePotential] at * <;> linarith

end Agafonov.Algthermo.Heads
