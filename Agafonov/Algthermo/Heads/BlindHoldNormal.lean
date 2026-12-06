module
public import Agafonov.Algthermo.Heads.BlindReadFootprint
public import Agafonov.Algthermo.Heads.BlindTestRates
public import Agafonov.NivenCounts
public import Agafonov.AdaptiveMultihead
@[expose] public section

/-!
# Ordinary normality from stationary blind record tests

For the restricted blind separator (§2.5), a stationary
trailer sees a fixed letter. Its full prior records retain the
preceding leader word, so the same centered tests give the
ordinary normal word frequencies, including the empty history.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The stationary blind feedback table. -/
def blindHoldTable : FeedbackTable 1 := fun _ _ _ => false

/-- The stationary table does not depend on any trailer letter or record. -/
theorem blindHoldTable_sourceBlind : SourceBlind blindHoldTable := by
  intro u v a a' b h
  rfl

/-- The stationary table's record test for a leader word. -/
def blindHoldWindow (c : Fin 2) (w : List (Fin 2)) : FeedbackWindow w.length :=
  fun i => some ⟨c,w[i.val],false⟩

private theorem blindHold_position (x : ℕ → Fin 2) (n : ℕ) : (feedbackRun blindHoldTable x n).1 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [feedbackRun,blindHoldTable,Bool.toNat_false,Nat.add_zero,ih]

private theorem blindHoldWindow_iff (x : ℕ → Fin 2) (w : List (Fin 2)) (n : ℕ) :
    priorRecords w.length (feedbackRun blindHoldTable x n).2 = blindHoldWindow (x 0) w ↔
      w.length ≤ n ∧ prefixList (fun j => x (n-w.length+j)) w.length = w := by
  by_cases hn : w.length ≤ n
  · have he (i : Fin w.length) : priorRecords w.length (feedbackRun blindHoldTable x n).2 i =
        some ⟨x 0,x (n-w.length+i.val),false⟩ := by
      have H := priorRecords_at blindHoldTable x w.length n hn i
      dsimp only at H
      rw [blindHold_position] at H
      simpa only [blindHoldTable,show n+i.val-w.length = n-w.length+i.val by omega] using H
    constructor
    · intro h
      refine ⟨hn,?_⟩
      calc
        _ = List.ofFn (fun i : Fin w.length => w[i.val]) := by
          apply congrArg List.ofFn
          funext i
          have H := congrFun h i
          rw [he,blindHoldWindow] at H
          exact congrArg FeedbackRecord.leader (Option.some.inj H)
        _ = _ := List.ofFn_getElem
    · rintro ⟨_,h⟩
      funext i
      have H := congrArg (fun l : List (Fin 2) => l[i.val]?) h
      have hl : i.val < (prefixList (fun j => x (n-w.length+j)) w.length).length := by
        simpa only [prefix_length] using i.isLt
      rw [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem i.isLt] at H
      simp only [prefixList,List.getElem_ofFn,Option.some.injEq] at H
      rw [he,blindHoldWindow,H]
  · constructor
    · intro h
      have hi : 0 < w.length := by omega
      let i : Fin w.length := ⟨0,hi⟩
      have H := congrFun h i
      simp [priorRecords,blindHoldWindow,(feedbackPosition 1 blindHoldTable x n).2,i,hn] at H
    · exact fun h => (hn h.1).elim

private theorem blindHoldWindow_count (x : ℕ → Fin 2) (w : List (Fin 2)) (a : Fin 2) (n : ℕ) :
    blindRecordDiscrepancy blindHoldTable (blindHoldWindow (x 0) w) a x (n+w.length) =
      (blockCount x (w++[a]) n : ℝ)-(blockCount x w n : ℝ)/2 := by
  let L := w.length
  let P (i : ℕ) := priorRecords L (feedbackRun blindHoldTable x i).2 = blindHoldWindow (x 0) w
  have hp (i : ℕ) : P i ↔ L ≤ i ∧ prefixList (fun j => x (i-L+j)) L = w := blindHoldWindow_iff x w i
  have hcard (Q : ℕ → Prop) (d : DecidablePred Q)
      (e : DecidablePred (fun i => L ≤ i ∧ Q (i-L))) :
      (@Finset.filter ℕ (fun i => L ≤ i ∧ Q (i-L)) e (Finset.range (n+L))).card =
      (@Finset.filter ℕ Q d (Finset.range n)).card := by
    apply Finset.card_bij (fun i _ => i-L)
    · intro i hi
      obtain ⟨hi,hle,hQ⟩ := Finset.mem_filter.mp hi
      have H := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hQ⟩
    · intro i hi j hj he
      have H := (Finset.mem_filter.mp hi).2.1
      have H' := (Finset.mem_filter.mp hj).2.1
      omega
    · intro j hj
      obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hj
      have H := Finset.mem_range.mp hj
      refine ⟨L+j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.le_add_right _ _,?_⟩,by omega⟩
      simpa only [Nat.add_sub_cancel_left] using hq
  have hword (u : List (Fin 2)) : blockCount x u n =
      ((Finset.range n).filter (fun i => prefixList (fun j => x (i+j)) u.length = u)).card := by
    rw [blockCount_eq_sum,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [blockIndicator]
  have happ (i : ℕ) : prefixList (fun j => x (i+j)) L = w ∧ x (i+L) = a ↔
      prefixList (fun j => x (i+j)) (w++[a]).length = w++[a] := by
    rw [List.length_append,List.length_singleton,AdaptiveMultiheadGambler.prefixList_snoc']
    constructor
    · rintro ⟨h,h'⟩
      rw [h,h']
    · intro h
      exact ⟨(List.append_inj h (prefix_length _ _)).1,List.singleton_inj.mp (List.append_inj h (prefix_length _ _)).2⟩
  unfold blindRecordDiscrepancy
  change (((Finset.range (n+L)).filter (fun i => P i ∧ x i = a)).card : ℝ)-
    ((Finset.range (n+L)).filter P).card/2 = _
  have h₁ : ((Finset.range (n+L)).filter (fun i => P i ∧ x i = a)) =
      ((Finset.range (n+L)).filter (fun i => L ≤ i ∧ prefixList (fun j => x (i-L+j)) (w++[a]).length = w++[a])) := by
    ext i
    simp only [Finset.mem_filter,hp]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨⟨hi,h⟩,ha⟩
      exact ⟨hi,(happ (i-L)).1 ⟨h,by rwa [Nat.sub_add_cancel hi]⟩⟩
    · rintro ⟨hi,h⟩
      obtain ⟨he,ha⟩ := (happ (i-L)).2 h
      exact ⟨⟨hi,he⟩,by rwa [Nat.sub_add_cancel hi] at ha⟩
  have h₂ : ((Finset.range (n+L)).filter P) =
      ((Finset.range (n+L)).filter (fun i => L ≤ i ∧ prefixList (fun j => x (i-L+j)) L = w)) := by
    ext i
    simp only [Finset.mem_filter,hp]
  rw [h₁,h₂,hcard (fun i => prefixList (fun j => x (i+j)) (w++[a]).length = w++[a]) inferInstance,
    hcard (fun i => prefixList (fun j => x (i+j)) L = w) inferInstance,← hword (w++[a]),← hword w]

/-- Vanishing centered tests for the stationary blind table
imply full binary word frequencies. The empty prior window
provides the initial one-letter step of the recursion. -/
theorem blindIsNormal_of_holdRecordRates (x : ℕ → Fin 2)
    (h : ∀ (w : List (Fin 2)) (a : Fin 2), Tendsto
      (fun n => blindRecordDiscrepancy blindHoldTable (blindHoldWindow (x 0) w) a x n/(n : ℝ)) atTop (𝓝 0)) :
    IsNormal x := by
  have hr (w : List (Fin 2)) (a : Fin 2) : Tendsto
      (fun n : ℕ => ((blockCount x (w++[a]) n : ℝ)-(blockCount x w n : ℝ)/2)/(n : ℝ)) atTop (𝓝 0) := by
    let L := w.length
    have he := (h w a).comp (tendsto_add_atTop_nat L)
    have hbase : Tendsto (fun n : ℕ => (L : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrat : Tendsto (fun n : ℕ => ((n+L : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 1) := by
      have H : Tendsto (fun n : ℕ => 1+(L : ℝ)/(n : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hbase
      apply H.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hzero : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      rw [Nat.cast_add,add_div,div_self hzero]
    have H := he.mul hrat
    rw [zero_mul] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hden : ((n+L : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n+L by omega)).ne'
    change blindRecordDiscrepancy blindHoldTable (blindHoldWindow (x 0) w) a x (n+L)/
      ((n+L : ℕ) : ℝ)*(((n+L : ℕ) : ℝ)/(n : ℝ)) = _
    rw [blindHoldWindow_count]
    field_simp [hden,(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  have hfreq (w : List (Fin 2)) :
      Tendsto (fun n : ℕ => (blockCount x w n : ℝ)/(n : ℝ)) atTop (𝓝 ((1/2 : ℝ)^w.length)) := by
    induction w using List.reverseRecOn with
    | nil =>
      apply tendsto_congr' ((eventually_ge_atTop (1 : ℕ)).mono (fun n hn => ?_)) |>.2
      · exact tendsto_const_nhds
      · have h₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        simp [blockCount,prefix_zero,h₀]
    | append_singleton w a ih =>
      have H := (hr w a).add (ih.div_const 2)
      rw [zero_add] at H
      convert H using 1
      · funext n
        rw [sub_div,div_right_comm ((blockCount x w n : ℝ)) (2 : ℝ) (n : ℝ)]
        ring
      · simp only [List.length_append,List.length_singleton,pow_succ]
        ring
  apply isNormal_of_scaled_blockFrequency_tendsto
  intro w
  have he : (2 : ℝ)^w.length*(1/2 : ℝ)^w.length = 1 := by rw [← mul_pow]; norm_num
  simpa only [he,mul_div_assoc,Nat.cast_two] using (hfreq w).const_mul ((2 : ℝ)^w.length)

end
end Agafonov.Algthermo.Heads
