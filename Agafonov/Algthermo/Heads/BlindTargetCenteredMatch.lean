module
public import Agafonov.Algthermo.Heads.BlindFiniteCentering
public import Agafonov.Algthermo.Heads.BlindWrittenPrefix
@[expose] public section

/-!
# Matching the finite centered trace to the physical target

Each primitive target draw is evaluated at the original
physical prefix. The mean of the emitted sign is the copy
probability times the source sign exactly at a permitted
copy request. This does not depend on the realized coin.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

private theorem causalEmitWord_congr_input {A B : Type*} (emit : List B → A → B)
    (x y : ℕ → A) (n : ℕ) (h : ∀ i < n, x i = y i) :
    causalEmitWord emit x n = causalEmitWord emit y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [causalEmitWord,causalEmitWord,ih (fun i hi => h i (by omega)),h n (by omega)]

/-- The target prefix score of the finite experiment equals
the actual physical centered sum through that target cutoff. -/
theorem blindFiniteTargetTrace_matches {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (hH : N/2 ≤ H) (hd : 0 < d) (old : ℕ → Fin 2) (b R : ℕ)
    (coeff : (ℕ → Fin 2) → ℕ → ℝ)
    (hpref : ∀ x y n, (∀ i < n, x i = y i) → coeff x n = coeff y n)
    (z : BlindFiniteStageSample H N d) (n : ℕ) (hn : n ≤ N/2-5) :
    let src := finiteEmissionDraws z.1.2
    let transport := finiteEmissionDraws z.2
    let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
    let pilot := blindTransportPilot old src transport N
    let start := N+N/2+blindTransportCut pilot N
    let slots := (N/2-5)/16
    let x := blindPhysicalWrittenTape k F old src transport input N R
    let C := blindStageCopyTimes k F x start R slots
    toggleRun x start = (false,N+2) →
    blindFiniteTargetTrace k F hH old b R coeff z n =
      ∑ i ∈ Finset.range n, coeff x (start+i)*
        (bitSign (x (start+i))-blindSignedMean ((b : ℝ)/d) x (fun j => (toggleRun x j).2) (fun j => j ∈ C) (start+i)) := by
  intro src transport input pilot start slots x C hstart
  let : Inhabited (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let draw := finiteEmissionDraws z.1.1
  have hstart' : start ≤ 6*N := by have H' := blindTransportCut_le pilot N; unfold start; omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hstart'
  let finite : Fin (N/2) → Fin 2 := fun i => z.1.2 ⟨i.val,i.isLt.trans_le hH⟩
  let choice := blindFiniteTargetChoice slots (blindPrescribedTargetPermit k F e R N) finite
  let c (w : List (Fin 2)) := coeff (blindRecordReplayTape start pilot w) (start+w.length)
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
  obtain ⟨hpilot,hsrc,hwrite⟩ := blindPhysicalWritten_parts k F old src transport input N R
  have hfinite (i : Fin (N/2)) : x (N+i.val) = finite i := by
    have hxsrc : x (N+i.val) = src i.val := hsrc i.val i.isLt
    rw [hxsrc]
    simp only [src,finiteEmissionDraws,dite_eq_left (i.isLt.trans_le hH),finite]
  have he : (fun j => blindBehavioralEntranceAt (F j) x start (6*N) hstart') = e := by
    funext j
    exact blindBehavioralEntrance_prefix_eq (F j) x pilot start _ hstart' hpilot
  have hsrc' : (fun i : Fin (N/2) => src i.val) = finite := by
    funext i
    simp only [src,finiteEmissionDraws,dite_eq_left (i.isLt.trans_le hH),finite]
  have hin (i : ℕ) (hi : i < N/2-5) : input i = blindUniformDraw b (draw i) := by
    simp only [input,draw,finiteEmissionDraws,dite_eq_left hi]
  have hword (j : ℕ) (hj : j ≤ N/2-5) :
      prefixList (fun i => x (start+i)) j = causalEmitWord (blindNoisyStep choice) (fun i => blindUniformDraw b (draw i)) j := by
    rw [hwrite]
    have H' := blindQualifiedTarget_eq_causal (L := N/2) k F e N R slots j src input
    dsimp only at H'
    rw [hsrc'] at H'
    exact H'.trans (causalEmitWord_congr_input _ _ _ _ (fun i hi => hin i (hi.trans_le hj)))
  have hprefix : (List.ofFn z.1.1).take n = prefixList draw n := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_ofFn,prefix_length,min_eq_left hn]
    · intro i hi hi'
      have h : i < N/2-5 := (by rwa [prefix_length] at hi' : i < n).trans_le hn
      simp only [List.getElem_take,List.getElem_ofFn,prefixList,draw,finiteEmissionDraws,dite_eq_left h]
  change (blindCenteredTrace b choice c ((List.ofFn z.1.1).take n)).2 = _
  rw [hprefix,blindCenteredTrace_eq_emit b choice c draw n]
  dsimp only
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  have hwi := (hword i (hi'.le.trans hn)).symm
  have hwi' := hword (i+1) ((Nat.succ_le_of_lt hi').trans hn)
  rw [hwi]
  have hletter : blindNoisyStep choice (prefixList (fun j => x (start+j)) i) (blindUniformDraw b (draw i)) = x (start+i) := by
    rw [causalEmitWord,hwi,AdaptiveMultiheadGambler.prefixList_snoc'] at hwi'
    exact (List.singleton_inj.mp (List.append_cancel_left hwi')).symm
  have hcoeff : c (prefixList (fun j => x (start+j)) i) = coeff x (start+i) := by
    unfold c
    rw [prefix_length]
    exact blindStageCoefficient_restart coeff hpref pilot x start i (fun j hj => (hpilot j hj).symm)
  have hchoice := blindStageTarget_choice_eq k F hF x N start R slots i hstart hstart'
    (by unfold slots; omega) finite hfinite
  change blindFiniteTargetChoice slots (blindPrescribedTargetPermit k F
      (fun j => blindBehavioralEntranceAt (F j) x start (6*N) hstart') R N) finite
      (prefixList (fun j => x (start+j)) i) = _ at hchoice
  rw [he] at hchoice
  change choice (prefixList (fun j => x (start+j)) i) =
    (if start+i ∈ C then some (x (toggleRun x (start+i)).2) else none) at hchoice
  rw [hcoeff,hletter,hchoice]
  unfold blindSignedMean
  by_cases hm : start+i ∈ C
  · simp only [ite_eq_left hm,blindNoisySignMean,Option.elim_some]
  · simp only [ite_eq_right hm,blindNoisySignMean,Option.elim_none]

end
end Agafonov.Algthermo.Heads
