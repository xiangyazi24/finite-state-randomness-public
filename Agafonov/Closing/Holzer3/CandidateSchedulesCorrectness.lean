module
public import Agafonov.Closing.Holzer3.CandidateSchedules
@[expose] public section

/-!
# Soundness of accepting-schedule verification

Holzer (2002), Theorem 8. A wrong candidate can never produce a false
acceptance. A correct accepting prefix survives every displacement
check, and its blocked final outcome remains latched.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Reading slots are exactly the slots of the enlarged reference
stream, while the verification commit uses a different map. -/
theorem candidateRead_apply (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (τ : ℕ) (hτ : τ < (candidateSpec M p).depth w.length)
    (j : Fin k) (hj : τ%(k+1)=j.val) (s : Fin (refB k (q+1))) :
    cwStreamApply (HolzerBPInput w) (cwStreamInstruction (candidateSpec M p) w.length τ) s =
      liftMap (setSlot j (readSlot w.length w (livePosAt p w.length τ))) s := by
  have hbase : τ < (liveScheduleSpec (candidateReadMachine M) p).depth w.length :=
    lt_of_lt_of_le hτ (candidateDepth_le M p _)
  have hneq : τ%(k+1) ≠ k := by rw [hj]; exact Nat.ne_of_lt j.isLt
  have he : cwStreamInstruction (candidateSpec M p) w.length τ =
      cwStreamInstruction (liveScheduleSpec (candidateReadMachine M) p) w.length τ := by
    unfold cwStreamInstruction
    rw [ite_eq_left hτ, ite_eq_left hbase]
    simp [cwStreamDecodeDescriptor, candidateSpec, candidateDescriptor, hneq]
    rfl
  rw [he]
  exact liveApply_read (candidateReadMachine M) p w τ hbase j hj s

/-- Decoding the candidate's commit code gives its verification map. -/
theorem candidateCommitCode_decode (M : HolzerMachine Bool k q) (i : ℕ) :
    cwMapDecodeNat (refB k (q+1)) (candidateCommitCode M i) =
      liftMap (candidateCommitMap M i) := by
  unfold cwMapDecodeNat candidateCommitCode
  rw [dite_eq_left (cwMapEncode _).isLt]
  exact cwMapDecode_encode _

/-- The final slot of a macro checks the supplied displacement code. -/
theorem candidateCommit_apply (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) (ht : t < q*(w.length+2)^k)
    (s : Fin (refB k (q+1))) :
    cwStreamApply (HolzerBPInput w) (cwStreamInstruction (candidateSpec M p) w.length
      ((k+1)*t+k)) s =
      liftMap (candidateCommitMap M (candidateCommitIndex p w.length t)) s := by
  have hτ : (k+1)*t+k < (candidateSpec M p).depth w.length := tau_lt ht le_rfl
  have hmod : ((k+1)*t+k)%(k+1)=k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_self k)
  have hdiv : ((k+1)*t+k)/(k+1)=t := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt (Nat.lt_succ_self k), Nat.zero_add]
  unfold cwStreamInstruction
  rw [ite_eq_left hτ]
  simp [cwStreamDecodeDescriptor, candidateSpec, candidateDescriptor, hmod, hdiv,
    candidateCommitCode_decode, cwStreamApply]

/-- The first j slots read precisely those candidate head positions. -/
theorem candidateReads_fold (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) (ht : t < q*(w.length+2)^k) :
    ∀ j, j ≤ k → ∀ s : Fin (refB k (q+1)),
      (refEquiv k (q+1)).symm (cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w)
          ((k+1)*t) j s) =
      (((refEquiv k (q+1)).symm s).1, fun i => if i.val < j then
        readSlot w.length w (p i w.length t) else ((refEquiv k (q+1)).symm s).2 i) := by
  intro j
  induction j with
  | zero =>
      intro _ s
      simp [cwStreamFoldInterval]
  | succ j ih =>
      intro hj s
      have hjk : j < k := by omega
      have hτ : (k+1)*t+j < (candidateSpec M p).depth w.length := tau_lt ht (by omega)
      have hmod : ((k+1)*t+j) % (k+1) = (⟨j, hjk⟩ : Fin k).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hjk)
      let pre : Fin (refB k (q+1)) :=
        cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w) ((k+1)*t) j s
      have hf : (cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w) ((k+1)*t)
          (j+1) s : Fin (refB k (q+1))) =
          cwStreamApply (HolzerBPInput w)
            (cwStreamInstruction (candidateSpec M p) w.length ((k+1)*t+j)) pre := rfl
      have hr := candidateRead_apply M p w _ hτ ⟨j,hjk⟩ hmod pre
      refine (congrArg (refEquiv k (q+1)).symm (hf.trans hr)).trans ?_
      rw [symm_liftMap]
      have hi' : (refEquiv k (q+1)).symm pre =
          (((refEquiv k (q+1)).symm s).1, fun i => if i.val < j then
            readSlot w.length w (p i w.length t) else ((refEquiv k (q+1)).symm s).2 i) :=
        ih (by omega) s
      rw [hi', livePosAt_slot p w.length t ⟨j,hjk⟩]
      unfold setSlot
      congr 1
      funext i
      by_cases hi : i = ⟨j,hjk⟩
      · subst hi
        simp
      · have hne : i.val ≠ j := fun e => hi (Fin.ext e)
        rw [Function.update_of_ne hi]
        by_cases hlt : i.val < j
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hnot : ¬ i.val < j+1 := by omega
          simp [hlt, hnot]

/-- Buffer filled by a candidate's tuple. -/
def candidateSlots (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) (t : ℕ) :
    Fin k → Fin 4 :=
  fun j => readSlot w.length w (p j w.length t)

/-- A whole macro tests the actual symbols read at the supplied
coordinates and executes its verification commit. -/
theorem candidateCycle_fold (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) (ht : t < q*(w.length+2)^k)
    (s : Fin (refB k (q+1))) :
    (refEquiv k (q+1)).symm (cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w)
        ((k+1)*t) (k+1) s) =
      candidateCommitMap M (candidateCommitIndex p w.length t)
        (((refEquiv k (q+1)).symm s).1, candidateSlots p w t) := by
  let pre : Fin (refB k (q+1)) :=
    cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w) ((k+1)*t) k s
  have hf : (cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w) ((k+1)*t)
      (k+1) s : Fin (refB k (q+1))) =
      cwStreamApply (HolzerBPInput w)
        (cwStreamInstruction (candidateSpec M p) w.length ((k+1)*t+k)) pre := rfl
  have hr := candidateCommit_apply M p w t ht pre
  refine (congrArg (refEquiv k (q+1)).symm (hf.trans hr)).trans ?_
  rw [symm_liftMap]
  have hi : (refEquiv k (q+1)).symm pre =
      (((refEquiv k (q+1)).symm s).1, fun i => if i.val < k then
        readSlot w.length w (p i w.length t) else ((refEquiv k (q+1)).symm s).2 i) :=
    candidateReads_fold M p w t ht k le_rfl s
  rw [hi]
  congr 2
  funext i
  simp [i.isLt, candidateSlots]

/-- Macro-boundary state of the verification stream. -/
def candidateFoldState (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) : RefState k (q+1) :=
  (refEquiv k (q+1)).symm (cwStreamFoldInterval (candidateSpec M p) (HolzerBPInput w)
    0 ((k+1)*t) (candidateSpec M p).start)

/-- The stream initially contains the original initial state and
an unset blocked flag. -/
theorem candidateFoldState_zero (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) :
    candidateFoldState M p w 0 = ((M.start.castSucc,false),fun _ => 0) := by
  simp [candidateFoldState, cwStreamFoldInterval, candidateSpec]

/-- Successive macro boundaries are related by the exact verification
map on the buffered candidate observations. -/
theorem candidateFoldState_succ (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) (t : ℕ)
    (ht : t < q*(w.length+2)^k) :
    candidateFoldState M p w (t+1) =
      candidateCommitMap M (candidateCommitIndex p w.length t)
        ((candidateFoldState M p w t).1, candidateSlots p w t) := by
  unfold candidateFoldState
  rw [Nat.mul_succ, cwStreamFoldInterval_append, Nat.zero_add]
  exact candidateCycle_fold M p w t ht _

/-- A true tuple passes the source bounds and initial-cell checks. -/
theorem candidateBadCount_of_actual (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k q w.length) (hc : HolzerRun (HolzerUniformExecution M) w t c)
    (hp : ∀ j, p j w.length t = HolzerPositions c j) :
    candidateBadCount p w.length t = 0 := by
  apply (candidateBadCount_zero p w.length t).mpr
  intro j
  rw [hp j]
  refine ⟨?_, ?_⟩
  · have hlt := (c.pos j).isLt
    change (c.pos j).val ≤ w.length+1
    omega
  · by_cases hz : t=0
    · right
      subst t
      change c = HolzerInitial M.start at hc
      subst c
      rfl
    · exact Or.inl hz

/-- At a true tuple, the buffer decodes to the real marked observations. -/
theorem candidateSlots_actual (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool)
    (t : ℕ) (c : HolzerConfig k q w.length)
    (hp : ∀ j, p j w.length t = HolzerPositions c j) :
    slotView (candidateSlots p w t) = HolzerObserve w c := by
  have he : candidateSlots p w t =
      fun j => readSlot w.length w (HolzerPositions c j) := by
    funext j
    unfold candidateSlots
    rw [hp j]
  rw [he, slotView_readSlot w.length w (HolzerPositions c) (fun j => by
    have hlt := (c.pos j).isLt
    change (c.pos j).val ≤ w.length+1
    omega)]
  exact (observe_eq_refView c).symm

/-- At a true live tuple, the verification map agrees with the
actual local step exactly when the candidate's displacement passes. -/
theorem candidateCommit_actual (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k q w.length) (hc : HolzerRun (HolzerUniformExecution M) w t c)
    (hp : ∀ j, p j w.length t = HolzerPositions c j) :
    candidateCommitMap M (candidateCommitIndex p w.length t)
      ((c.state.castSucc,false), candidateSlots p w t) =
    match act0 M c.state (HolzerObserve w c) with
    | none => ((c.state.castSucc,true),candidateSlots p w t)
    | some a =>
        if candidateMotionCode p w.length t = packDigits 4 (fun j => dirCode (a.2 j))
        then ((a.1.castSucc,false),candidateSlots p w t)
        else ((Fin.last q,true),candidateSlots p w t) := by
  simp [candidateCommitMap, candidateCommitIndex, candidateBadCount_of_actual M p w t c hc hp,
    candidateMotionCode_lt, c.state.isLt, candidateSlots_actual p w t c hp, candidateReject]
  rfl

/-- A failed initial or source-coordinate validation immediately
latches the extra rejecting state. -/
theorem candidateCommit_invalid (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) (t : ℕ) (r : Fin (q+1))
    (hb : candidateBadCount p w.length t ≠ 0) :
    candidateCommitMap M (candidateCommitIndex p w.length t)
      ((r,false),candidateSlots p w t) =
      ((Fin.last q,true),candidateSlots p w t) := by
  simp [candidateCommitMap, candidateCommitIndex, hb, candidateReject]

/-- A latched state never changes its control or verdict in a later macro. -/
theorem candidateCommit_latched (M : HolzerMachine Bool k q)
    (i : ℕ) (r : Fin (q+1)) (sl : Fin k → Fin 4) :
    candidateCommitMap M i ((r,true),sl) = ((r,true),sl) := by
  simp [candidateCommitMap]

/-- A valid macro state is either an explicit rejection, the result of
a previously blocked real run, or a genuine live run. Only the initial
live boundary may not yet have checked its supplied positions. -/
inductive CandidateValid (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) : RefState k (q+1) → Prop where
  | reject (sl : Fin k → Fin 4) :
      CandidateValid M p w t ((Fin.last q,true),sl)
  | stopped (u : ℕ) (c : HolzerConfig k q w.length) (hu : u < t)
      (hc : HolzerMaximalFinite (HolzerUniformExecution M) w u c) (sl : Fin k → Fin 4) :
      CandidateValid M p w t ((c.state.castSucc,true),sl)
  | live (c : HolzerConfig k q w.length)
      (hc : HolzerRun (HolzerUniformExecution M) w t c)
      (hp : t=0 ∨ ∀ j, p j w.length t = HolzerPositions c j) (sl : Fin k → Fin 4) :
      CandidateValid M p w t ((c.state.castSucc,false),sl)

/-- The guard tests make every macro preserve the real-run witness
or latch an explicit rejection. -/
theorem candidateMacro_valid (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) (s : RefState k (q+1))
    (hs : CandidateValid M p w t s) :
    CandidateValid M p w (t+1) (candidateCommitMap M (candidateCommitIndex p w.length t)
      (s.1,candidateSlots p w t)) := by
  cases hs with
  | reject sl =>
      rw [candidateCommit_latched]
      exact .reject _
  | stopped u c hu hc sl =>
      rw [candidateCommit_latched]
      exact .stopped u c (by omega) hc _
  | live c hc hp sl =>
      by_cases hb : candidateBadCount p w.length t = 0
      · have hpos : ∀ j, p j w.length t = HolzerPositions c j := by
          rcases hp with hz | he
          · subst t
            change c = HolzerInitial M.start at hc
            subst c
            intro j
            have hj := ((candidateBadCount_zero p w.length 0).mp hb j).2
            change p j w.length 0 = 1
            simpa using hj
          · exact he
        rw [candidateCommit_actual M p w t c hc hpos]
        cases ha : act0 M c.state (HolzerObserve w c) with
        | none =>
            have hbl : HolzerBlocked (HolzerUniformExecution M) w t c := by
              intro d hs
              obtain ⟨a,δ,hδ,hl⟩ := hs
              have hδ' : M.instruction = δ := Option.some.inj hδ
              subst δ
              rw [act0_eq_some M hd hl.1] at ha
              cases ha
            exact .stopped t c (Nat.lt_succ_self _) ⟨hc,hbl⟩ _
        | some a =>
            change CandidateValid M p w (t+1)
              (if candidateMotionCode p w.length t = packDigits 4 (fun j => dirCode (a.2 j))
                then ((a.1.castSucc,false),candidateSlots p w t)
                else ((Fin.last q,true),candidateSlots p w t))
            by_cases hm : candidateMotionCode p w.length t =
                packDigits 4 (fun j => dirCode (a.2 j))
            · rw [ite_eq_left hm]
              obtain ⟨d,hls,hds,_⟩ := exists_localStep M w c (act0_enabled M ha)
              have hrun : HolzerRun (HolzerUniformExecution M) w (t+1) d :=
                ⟨c,hc,a,M.instruction,rfl,hls⟩
              have hn : ∀ j, p j w.length (t+1) = HolzerPositions d j := by
                intro j
                have hj := ((candidateMotionCode_iff p w.length t a.2).mp hm j).2
                rw [hpos j] at hj
                have hs := hls.2.2 j
                change (HolzerPositions d j : ℤ) = (HolzerPositions c j : ℤ) +
                  HolzerOffset (a.2 j) at hs
                omega
              rw [← hds]
              exact .live d hrun (Or.inr hn) _
            · rw [ite_eq_right hm]
              exact .reject _
      · rw [candidateCommit_invalid M p w t _ hb]
        exact .reject _

/-- Every reached macro state has the real-run witness invariant. -/
theorem candidateFold_valid (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) :
    ∀ t, t ≤ q*(w.length+2)^k → CandidateValid M p w t (candidateFoldState M p w t) := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [candidateFoldState_zero]
      exact CandidateValid.live (M := M) (p := p) (w := w) (t := 0)
        (HolzerInitial M.start) (by rfl) (Or.inl rfl) _
  | succ t ih =>
      intro ht
      rw [candidateFoldState_succ M p w t (by omega)]
      exact candidateMacro_valid M hd p w t _ (ih (by omega))

/-- Acceptance by a candidate implies an actual blocked final run,
even if no supplied positions are correct on other inputs. -/
theorem candidateSpec_sound (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (ha : cwStreamAccepts (candidateSpec M p) w) :
    w ∈ HolzerUniformLanguage M := by
  let N := q*(w.length+2)^k
  have hv := candidateFold_valid M hd p w N le_rfl
  have he : (candidateFoldState M p w N).1.2=true ∧
      ∃ r ∈ M.final, (candidateFoldState M p w N).1.1=r.castSucc := by
    unfold cwStreamAccepts at ha
    exact (Finset.mem_filter.mp ha).2
  generalize hstate : candidateFoldState M p w N = s at hv he
  cases hv with
  | reject sl =>
      obtain ⟨r,_,hr⟩ := he.2
      have hval := congrArg Fin.val hr
      have hlt := r.isLt
      change q = r.val at hval
      omega
  | stopped u c hu hc sl =>
      obtain ⟨r,hr,heq⟩ := he.2
      have hcr : c.state=r := (Fin.castSucc_injective _) heq
      exact ⟨u,c,hc,hcr.symm ▸ hr⟩
  | live c hc hp sl =>
      exact (Bool.false_ne_true he.1).elim

/-- Correct positions on every prefix through time t keep the
verification stream live and at the true state at that time. -/
theorem candidateFold_live (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) : ∀ t, t ≤ q*(w.length+2)^k →
      ∀ c : HolzerConfig k q w.length, HolzerRun (HolzerUniformExecution M) w t c →
      (∀ u (d : HolzerConfig k q w.length), u ≤ t →
        HolzerRun (HolzerUniformExecution M) w u d →
        ∀ j, p j w.length u = HolzerPositions d j) →
      (candidateFoldState M p w t).1 = (c.state.castSucc,false) := by
  intro t
  induction t with
  | zero =>
      intro _ c hc _
      change c = HolzerInitial M.start at hc
      subst c
      rw [candidateFoldState_zero]
      rfl
  | succ t ih =>
      intro ht c hc hp
      obtain ⟨d,hr,a,δ,hδ,hls⟩ := hc
      have hδ' : M.instruction = δ := Option.some.inj hδ
      subst δ
      have hdpos := hp t d (by omega) hr
      have hrun : HolzerRun (HolzerUniformExecution M) w (t+1) c :=
        ⟨d,hr,a,M.instruction,rfl,hls⟩
      have hcpos := hp (t+1) c le_rfl hrun
      have hm : candidateMotionCode p w.length t = packDigits 4 (fun j => dirCode (a.2 j)) := by
        apply (candidateMotionCode_iff p w.length t a.2).mpr
        intro j
        rw [hdpos j, hcpos j]
        refine ⟨?_, hls.2.2 j⟩
        have hlt := (c.pos j).isLt
        change (c.pos j).val ≤ w.length+1
        omega
      rw [candidateFoldState_succ M p w t (by omega),
        ih (by omega) d hr (fun u e hu he => hp u e (by omega) he),
        candidateCommit_actual M p w t d hr hdpos, act0_eq_some M hd hls.1]
      simp [hm,hls.2.1]

/-- Once the candidate has a latched verdict, its control and flag
remain unchanged through the remaining macro-steps. -/
theorem candidateFold_latched (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (w : List Bool) (t : ℕ) (r : Fin (q+1))
    (h : (candidateFoldState M p w t).1 = (r,true)) :
    ∀ m, t+m ≤ q*(w.length+2)^k →
      (candidateFoldState M p w (t+m)).1 = (r,true) := by
  intro m
  induction m with
  | zero =>
      intro _
      exact h
  | succ m ih =>
      intro hm
      rw [Nat.add_succ t m, candidateFoldState_succ M p w (t+m) (by omega),
        ih (by omega), candidateCommit_latched]

/-- A candidate correct on all prefixes of a particular accepting
computation accepts that word. -/
theorem candidateSpec_complete_of_prefix (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (T : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerMaximalFinite (HolzerUniformExecution M) w T c) (hfin : c.state ∈ M.final)
    (hpos : ∀ t (d : HolzerConfig k q w.length), t ≤ T →
      HolzerRun (HolzerUniformExecution M) w t d →
      ∀ j, p j w.length t = HolzerPositions d j) :
    cwStreamAccepts (candidateSpec M p) w := by
  have hbl := (blocked_iff_ref M hd w hc.1).mp hc.2
  obtain ⟨u,hu,hbu⟩ := blocked_small M w.length w ⟨T,hbl⟩
  have hnb := (ref_of_run M hd w T c hc.1).2.2
  have hT : T < q*(w.length+2)^k := by
    have hle : T ≤ u := Nat.le_of_not_gt (fun h => hnb u h hbu)
    omega
  have hlive := candidateFold_live M hd p w T hT.le c hc.1 hpos
  have hn : act0 M c.state (HolzerObserve w c) = none := by
    have hr := ref_of_run M hd w T c hc.1
    rw [observe_eq_refView, hr.1, hr.2.1]
    exact hbl
  have hstop : (candidateFoldState M p w (T+1)).1 = (c.state.castSucc,true) := by
    rw [candidateFoldState_succ M p w T hT, hlive,
      candidateCommit_actual M p w T c hc.1 (hpos T c le_rfl hc.1), hn]
  let N := q*(w.length+2)^k
  have h := candidateFold_latched M p w (T+1) c.state.castSucc hstop
    (N-(T+1)) (by omega)
  rw [Nat.add_sub_cancel' hT] at h
  unfold cwStreamAccepts
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change (candidateFoldState M p w N).1.2=true ∧
    ∃ r ∈ M.final, (candidateFoldState M p w N).1.1=r.castSucc
  rw [h]
  exact ⟨rfl,c.state,hfin,rfl⟩

/-- Coverage of every accepting computation gives completeness on
the entire language. -/
theorem candidateSpec_complete (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (hp : CandidateCoversAccepting M p) (w : List Bool)
    (ha : w ∈ HolzerUniformLanguage M) : cwStreamAccepts (candidateSpec M p) w := by
  obtain ⟨T,c,hc,hfin⟩ := ha
  exact candidateSpec_complete_of_prefix M hd p w T c hc hfin (hp w T c hc hfin)

/-- A single indexed candidate covering only accepting computations
already suffices for L-uniform NC¹. No common schedule is required on
rejecting words and no data-independence assumption is used here. -/
theorem candidateSchedule_uniformNC (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (hi : ∀ j, HolzerIndexedBinary (p j)) (hp : CandidateCoversAccepting M p) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  rw [holzerUniformNC_eq_cwStream]
  exact ⟨candidateSpec M p, candidateSpec_indexable M p hi,
    fun w => ⟨candidateSpec_complete M hd p hp w, candidateSpec_sound M hd p w⟩⟩

end

end Agafonov.Closing.Holzer3
