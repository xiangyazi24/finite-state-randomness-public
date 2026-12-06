module
public import Agafonov.Algthermo.Heads.BlindClassAtoms
public import Agafonov.Algthermo.Heads.FiniteClassOccupation
public import Agafonov.Algthermo.QuotaReplayQueue
@[expose] public section

/-!
# Occupation of the erased blind-chain displacement

The relative motion between a blind trailer and the toggle
in the restricted separator (§2.3) has a finite-class prefix
weight representation. The classwise conditional band estimates
apply to the replay driven by fair leader letters.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- The physical relative displacement is the finite-class prefix
weight plus the relative position at the starting cutoff. -/
theorem blindRelativeDisplacement_add {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (N m : ℕ) (C : Finset BlindDriftState)
    (hC : ClosedLetterClass (blindDriftStep k (blindDriftTable F)) C)
    (hstart : blindDriftStateOf F x N ∈ C) :
    (((feedbackRun F x (N+m)).1 : ℤ)-(toggleRun x (N+m)).2) =
      (((feedbackRun F x N).1 : ℤ)-(toggleRun x N).2)+
        finiteClassPrefixWeight (blindDriftStep k (blindDriftTable F))
          (blindDriftIncrementInt (blindDriftTable F)) hC
          ⟨blindDriftStateOf F x N,hstart⟩ (fun i => x (N+i)) m := by
  let move := blindDriftStep k (blindDriftTable F)
  let inc := blindDriftIncrementInt (blindDriftTable F)
  let rel (n : ℕ) := ((feedbackRun F x n).1 : ℤ)-(toggleRun x n).2
  let y (i : ℕ) := x (N+i)
  let s : C := ⟨blindDriftStateOf F x N,hstart⟩
  have hstep (n : ℕ) : rel (n+1) = rel n+inc (blindDriftStateOf F x n) (x n) := by
    have H := blindDriftIncrement_actual F hF x n
    change rel (n+1) = rel n +
      (((blindDriftTable F (blindDriftStateOf F x n).1 (x n)).toNat : ℤ) -
        if x n = 1 then 0 else ((!(blindDriftStateOf F x n).2).toNat : ℤ))
    unfold rel
    by_cases h : x n = 1
    · simp only [blindDriftIncrement,ite_eq_left h,sub_zero] at H ⊢
      exact_mod_cast (show (((feedbackRun F x (n+1)).1 : ℝ)-(toggleRun x (n+1)).2) =
        (((feedbackRun F x n).1 : ℝ)-(toggleRun x n).2)+
          ((blindDriftTable F (blindDriftStateOf F x n).1 (x n)).toNat : ℝ) by linarith only [H])
    · simp only [blindDriftIncrement,ite_eq_right h] at H ⊢
      exact_mod_cast (show (((feedbackRun F x (n+1)).1 : ℝ)-(toggleRun x (n+1)).2) =
        (((feedbackRun F x n).1 : ℝ)-(toggleRun x n).2)+
          (((blindDriftTable F (blindDriftStateOf F x n).1 (x n)).toNat : ℝ)-
            ((!(blindDriftStateOf F x n).2).toNat : ℝ)) by linarith only [H])
  have hstate (m : ℕ) :
      ((prefixList y m).foldl (finiteClassStep move hC) s).val = blindDriftStateOf F x (N+m) := by
    induction m with
    | zero => simp [s]
    | succ m ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',List.foldl_append,Nat.add_succ,blindDriftStateOf_succ F hF]
      change move _ (x (N+m)) = _
      rw [ih]
  change rel (N+m) = rel N+finiteClassPrefixWeight move inc hC s y m
  induction m with
  | zero => simp [finiteClassPrefixWeight,rejoiningPathWeight]
  | succ m ih =>
    rw [Nat.add_succ,hstep,ih,finiteClassPrefixWeight_add]
    change _ = rel N+(finiteClassPrefixWeight move inc hC s y m+
      (inc (((prefixList y m).foldl (finiteClassStep move hC) s).val) (x (N+m))+0))
    rw [hstate]
    simp only [add_zero,add_assoc]

/-- Fair leader replay in any closed erased class has the
stride-row occupation estimate, including classes in which the
physical trailer eventually stays put. -/
theorem blindClass_strideBand_tail (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (C : Finset BlindDriftState) (hC : ClosedLetterClass (blindDriftStep k F) C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : C) (a d w n : ℕ) (y : ℤ) (t : ℝ),
      let κ := (w : ℝ)*B/Real.sqrt ((d : ℝ)+1)
      let hit (z : ℕ → Fin 2) (i : ℕ) :=
        y ≤ finiteClassPrefixWeight (blindDriftStep k F) (blindDriftIncrementInt F) hC s z (a+(i+1)*d) ∧
          finiteClassPrefixWeight (blindDriftStep k F) (blindDriftIncrementInt F) hC s z (a+(i+1)*d) < y+w
      fairRootLaw ℕ {z | 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit z i.val)) : ℝ)} ≤
        ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  apply finiteClassStrideBand_tail (blindDriftStep k F) (blindDriftIncrementInt F) C hC
  rintro ⟨d,V,hV⟩
  apply blindDrift_no_potential k F C hC.1 hC.2.1
  refine ⟨d,V,fun s hs a => ?_⟩
  by_cases h : a = 1 <;>
    simpa [blindDriftIncrement,blindDriftIncrementInt,h] using hV s hs a

private theorem blindDrift_closed_bounded (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (C : Finset BlindDriftState) (hC : ClosedLetterClass (blindDriftStep k F) C)
    (s : BlindDriftState) (hs : s ∈ C) : s.1.length ≤ k := by
  let step := blindDriftStep k F
  have hstep (s : BlindDriftState) (b : Fin 2) : (step s b).1.length ≤ k := by
    simp [step,blindDriftStep]
  have hfold (w : List (Fin 2)) (z : BlindDriftState) (hz : z.1.length ≤ k) :
      (w.foldl step z).1.length ≤ k := by
    induction w generalizing z with
    | nil => exact hz
    | cons b w ih => exact ih _ (hstep z b)
  obtain ⟨w,hw⟩ := hC.2.2 (step s 0) (hC.2.1 s hs 0) s hs
  exact hw ▸ hfold w (step s 0) (hstep s 0)

/-- A single constant works for all closed classes of an erased
blind table, since they are subsets of its finite record space. -/
theorem blindDrift_strideBand_tail_uniform (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ B : ℝ, 0 < B ∧ ∀ (C : Finset BlindDriftState)
      (hC : ClosedLetterClass (blindDriftStep k F) C) (s : C)
      (a d w n : ℕ) (y : ℤ) (t : ℝ),
      let κ := (w : ℝ)*B/Real.sqrt ((d : ℝ)+1)
      let hit (z : ℕ → Fin 2) (i : ℕ) :=
        y ≤ finiteClassPrefixWeight (blindDriftStep k F) (blindDriftIncrementInt F) hC s z (a+(i+1)*d) ∧
          finiteClassPrefixWeight (blindDriftStep k F) (blindDriftIncrementInt F) hC s z (a+(i+1)*d) < y+w
      fairRootLaw ℕ {z | 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit z i.val)) : ℝ)} ≤
        ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  let U := (Finset.univ : Finset (ReplayRegister (Fin 2 × Bool) k × Bool)).image
    (fun q => (q.1.val,q.2) : ReplayRegister (Fin 2 × Bool) k × Bool → BlindDriftState)
  let Cset := U.powerset
  let A (C : Finset BlindDriftState) :=
    if hC : ClosedLetterClass (blindDriftStep k F) C then
      Classical.choose (blindClass_strideBand_tail k F C hC) else 0
  have hA (C : Finset BlindDriftState) : 0 ≤ A C := by
    by_cases hC : ClosedLetterClass (blindDriftStep k F) C
    · simpa only [A,dite_eq_left hC] using (Classical.choose_spec (blindClass_strideBand_tail k F C hC)).1.le
    · simp only [A,dite_eq_right hC,le_refl]
  let B := 1+∑ C ∈ Cset, A C
  have hB : 0 < B := add_pos_of_pos_of_nonneg (by norm_num) (Finset.sum_nonneg (fun C _ => hA C))
  refine ⟨B,hB,?_⟩
  intro C hC s a d w n y t κ hit
  have hmem : C ∈ Cset := by
    apply Finset.mem_powerset.mpr
    rintro ⟨r,phase⟩ hs
    have hr : r.length ≤ k := blindDrift_closed_bounded k F C hC (r,phase) hs
    exact Finset.mem_image.mpr ⟨(⟨r,hr⟩,phase),Finset.mem_univ _,rfl⟩
  have hCA : A C ≤ B := (Finset.single_le_sum (fun Q _ => hA Q) hmem).trans
    (le_add_of_nonneg_left (by norm_num))
  have hbound := (Classical.choose_spec (blindClass_strideBand_tail k F C hC)).2 s a d w n y t
  rw [show Classical.choose (blindClass_strideBand_tail k F C hC) = A C by
    unfold A
    rw [dite_eq_left hC]] at hbound
  apply (measure_mono ?_).trans hbound
  intro x hx
  have hκ : (w : ℝ)*(A C)/Real.sqrt ((d : ℝ)+1) ≤ κ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCA (Nat.cast_nonneg _)) (by positivity)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg n)
  change 2*κ*(n : ℝ)+t ≤ (bandHitCount (fun i : Fin n => decide (hit x i.val)) : ℝ) at hx
  exact (add_le_add ht (le_refl t)).trans hx

end
end Agafonov.Algthermo.Heads
