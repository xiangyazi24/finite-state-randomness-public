module
public import Agafonov.Closing.Holzer3.LiveSchedule
public import Agafonov.Holzer.UniformTheoremEight
@[expose] public section

/-!
# Correctness of streams driven by live head schedules

Holzer (2002), Theorem 8. A live-prefix schedule gives a uniform
constant-width stream provided the schedule is logspace-indexed.
After a block, the later schedule entries can be arbitrary: the
finite-control verdict is absorbing.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Decoding a map code recovers the constructed state map. -/
theorem decode_liveMapCode (M : HolzerMachine Bool k q) (i : ℕ) :
    cwMapDecodeNat (refB k q) (liveMapCode M i) = liftMap (liveIdxMap M i) := by
  unfold cwMapDecodeNat liveMapCode
  rw [dite_eq_left (cwMapEncode _).isLt]
  exact cwMapDecode_encode _

/-- Reading at a marker is a constant state map. -/
theorem liveInstr_const (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (n τ : ℕ)
    (hτ : τ < (liveScheduleSpec M p).depth n) (h : tagOf n (livePosAt p n τ) = 0) :
    cwStreamInstruction (liveScheduleSpec M p) n τ =
      .constMap (liftMap (liveIdxMap M
        (4 * (τ % (k+1)) + cat0Of n (livePosAt p n τ)))) := by
  unfold cwStreamInstruction
  rw [ite_eq_left hτ]
  simp [cwStreamDecodeDescriptor, liveScheduleSpec, h, decode_liveMapCode]

/-- Reading at an input position queries the corresponding input bit. -/
theorem liveInstr_query (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (n τ : ℕ)
    (hτ : τ < (liveScheduleSpec M p).depth n)
    (h : tagOf n (livePosAt p n τ) = 1) (ha : addrOf n (livePosAt p n τ) < n) :
    cwStreamInstruction (liveScheduleSpec M p) n τ =
      .queryMap ⟨addrOf n (livePosAt p n τ), ha⟩
        (liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat0Of n (livePosAt p n τ))))
        (liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat1Of n (livePosAt p n τ)))) := by
  unfold cwStreamInstruction
  rw [ite_eq_left hτ]
  simp [cwStreamDecodeDescriptor, liveScheduleSpec, h, ha, decode_liveMapCode]

/-- The reading slots retain the original symbol maps. -/
theorem liveIdxMap_slot (M : HolzerMachine Bool k q) (j : Fin k) {c : ℕ}
    (hc : c < 4) : liveIdxMap M (4 * j.val + c) = setSlot j (catSlot c) := by
  have hj := j.isLt
  unfold liveIdxMap
  rw [ite_eq_right (by omega), idxMap_slot M j hc]

/-- The commit slot uses the guarded state update. -/
theorem liveIdxMap_apply (M : HolzerMachine Bool k q) :
    liveIdxMap M (4*k) = liveApplyMap M := by
  simp [liveIdxMap]

/-- Reads are sound for every supplied numerical position, whether the
machine is still live or has already blocked. -/
theorem liveApply_read (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (τ : ℕ) (hτ : τ < (liveScheduleSpec M p).depth w.length)
    (j : Fin k) (hj : τ % (k+1) = j.val) (s : Fin (refB k q)) :
    cwStreamApply (HolzerBPInput w) (cwStreamInstruction (liveScheduleSpec M p) w.length τ) s =
      liftMap (setSlot j (readSlot w.length w (livePosAt p w.length τ))) s := by
  let a := livePosAt p w.length τ
  by_cases h0 : a = 0
  · have htag : tagOf w.length a = 0 := by simp [tagOf, zInd, h0]
    rw [liveInstr_const M p w.length τ hτ htag]
    have hc : cat0Of w.length a = 0 := by simp [cat0Of, zInd, h0]
    show liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat0Of w.length a)) s = _
    rw [hj, hc, liveIdxMap_slot M j (c := 0) (by omega)]
    change liftMap (setSlot j (catSlot 0)) s = liftMap (setSlot j (readSlot w.length w a)) s
    simp [readSlot, h0, catSlot]
  · by_cases hl : a < w.length+1
    · have htag : tagOf w.length a = 1 := by simp [tagOf, zInd, lInd, h0, hl]
      have ha' : addrOf w.length a = a - 1 := by simp [addrOf, htag]
      have ha : addrOf w.length a < w.length := by omega
      rw [liveInstr_query M p w.length τ hτ htag ha]
      have hc0 : cat0Of w.length a = 2 := by simp [cat0Of, zInd, lInd, h0, hl]
      have hc1 : cat1Of w.length a = 3 := by simp [cat1Of, zInd, lInd, h0, hl]
      show (if HolzerBPInput w ⟨addrOf w.length a, ha⟩ = true then
          liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat1Of w.length a)) s
        else liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat0Of w.length a)) s) =
          liftMap (setSlot j (readSlot w.length w a)) s
      rw [hj, hc0, hc1, liveIdxMap_slot M j (c := 2) (by omega),
        liveIdxMap_slot M j (c := 3) (by omega)]
      have hx : HolzerBPInput w ⟨addrOf w.length a, ha⟩ = w.getD (a - 1) false := by
        rw [← ha', getD_of_lt w _ ha]
        rfl
      rw [hx]
      have e : readSlot w.length w a = if w.getD (a - 1) false = true then 1 else 2 := by
        have hl' : ¬ w.length+1 ≤ a := by omega
        unfold readSlot
        simp [h0, hl']
      rw [e]
      cases w.getD (a - 1) false <;> simp [catSlot]
    · have htag : tagOf w.length a = 0 := by simp [tagOf, zInd, lInd, h0, hl]
      rw [liveInstr_const M p w.length τ hτ htag]
      have hc : cat0Of w.length a = 1 := by simp [cat0Of, zInd, lInd, h0, hl]
      show liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat0Of w.length a)) s =
        liftMap (setSlot j (readSlot w.length w a)) s
      rw [hj, hc, liveIdxMap_slot M j (by omega)]
      have hl' : w.length+1 ≤ a := by omega
      simp [readSlot, h0, hl', catSlot]

/-- The commit instruction has no input address. -/
theorem livePosAt_commit (p : Fin k → ℕ → ℕ → ℕ) (n τ : ℕ)
    (hj : τ % (k+1) = k) : livePosAt p n τ = 0 := by
  unfold livePosAt
  apply Finset.sum_eq_zero
  intro j _
  have h : τ % (k+1) ≠ j.val := by
    rw [hj]
    exact Nat.ne_of_gt j.isLt
  rw [ite_eq_right h, Nat.zero_mul]

/-- The commit instruction carries out the guarded transition. -/
theorem liveApply_commit (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (τ : ℕ) (hτ : τ < (liveScheduleSpec M p).depth w.length)
    (hj : τ % (k+1) = k) (s : Fin (refB k q)) :
    cwStreamApply (HolzerBPInput w) (cwStreamInstruction (liveScheduleSpec M p) w.length τ) s =
      liftMap (liveApplyMap M) s := by
  have hp := livePosAt_commit p w.length τ hj
  have htag : tagOf w.length (livePosAt p w.length τ) = 0 := by
    rw [hp]
    simp [tagOf, zInd]
  rw [liveInstr_const M p w.length τ hτ htag]
  have hc : cat0Of w.length (livePosAt p w.length τ) = 0 := by
    rw [hp]
    simp [cat0Of, zInd]
  show liftMap (liveIdxMap M (4 * (τ % (k+1)) + cat0Of w.length (livePosAt p w.length τ))) s = _
  rw [hj, hc, Nat.add_zero, liveIdxMap_apply]

/-- Micro-instruction j reads the corresponding scheduled head. -/
theorem livePosAt_slot (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) (j : Fin k) :
    livePosAt p n ((k+1)*t+j.val) = p j n t := by
  have e1 : ((k+1)*t+j.val) % (k+1) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.isLt)
  have e2 : ((k+1)*t+j.val) / (k+1) = t := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt j.isLt), Nat.zero_add]
  unfold livePosAt
  simp only [e1, e2]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, Nat.one_mul]
  · intro h _ hne
    have hne' : j.val ≠ h.val := fun e => hne (Fin.ext e).symm
    rw [ite_eq_right hne', Nat.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Reading the first j slots updates precisely their stored symbols. -/
theorem liveReads_fold (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) (ht : t < q*(w.length+2)^k) :
    ∀ j, j ≤ k → ∀ s : Fin (refB k q),
      (refEquiv k q).symm (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w)
          ((k+1)*t) j s) =
      (((refEquiv k q).symm s).1, fun i => if i.val < j then
        readSlot w.length w (p i w.length t) else ((refEquiv k q).symm s).2 i) := by
  intro j
  induction j with
  | zero =>
      intro _ s
      simp [cwStreamFoldInterval]
  | succ j ih =>
      intro hj s
      have hjk : j < k := by omega
      have hτ : (k+1)*t+j < (liveScheduleSpec M p).depth w.length := tau_lt ht (by omega)
      have hmod : ((k+1)*t+j) % (k+1) = (⟨j, hjk⟩ : Fin k).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hjk)
      let pre : Fin (refB k q) :=
        cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t) j s
      have hf : (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t)
          (j+1) s : Fin (refB k q)) =
          cwStreamApply (HolzerBPInput w)
            (cwStreamInstruction (liveScheduleSpec M p) w.length ((k+1)*t+j)) pre := rfl
      have hr := liveApply_read M p w _ hτ ⟨j,hjk⟩ hmod pre
      refine (congrArg (refEquiv k q).symm (hf.trans hr)).trans ?_
      rw [symm_liftMap]
      have hi' : (refEquiv k q).symm pre =
          (((refEquiv k q).symm s).1, fun i => if i.val < j then
            readSlot w.length w (p i w.length t) else ((refEquiv k q).symm s).2 i) :=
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

/-- The full macro reads the supplied positions and applies the
guarded finite-control update. -/
theorem liveCycle_fold (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (w : List Bool) (t : ℕ) (ht : t < q*(w.length+2)^k)
    (s : Fin (refB k q)) :
    (refEquiv k q).symm (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w)
        ((k+1)*t) (k+1) s) =
      liveApplyMap M (((refEquiv k q).symm s).1,
        fun i => readSlot w.length w (p i w.length t)) := by
  have hτ : (k+1)*t+k < (liveScheduleSpec M p).depth w.length := tau_lt ht le_rfl
  have hmod : ((k+1)*t+k) % (k+1) = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_self k)
  let pre : Fin (refB k q) :=
    cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t) k s
  have hf : (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t)
      (k+1) s : Fin (refB k q)) =
      cwStreamApply (HolzerBPInput w)
        (cwStreamInstruction (liveScheduleSpec M p) w.length ((k+1)*t+k)) pre := rfl
  have hr := liveApply_commit M p w _ hτ hmod pre
  refine (congrArg (refEquiv k q).symm (hf.trans hr)).trans ?_
  rw [symm_liftMap]
  have hi : (refEquiv k q).symm pre =
      (((refEquiv k q).symm s).1, fun i => if i.val < k then
        readSlot w.length w (p i w.length t) else ((refEquiv k q).symm s).2 i) :=
    liveReads_fold M p w t ht k le_rfl s
  rw [hi]
  congr 2
  funext i
  simp [i.isLt]

/-- The stream state is the padded real control state with a flag
indicating that blocking has already occurred. Unlike positions after
a block, this invariant is maintained unchanged by every later macro. -/
theorem liveFold_invariant (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (hp : LiveScheduleCorrect M p) (w : List Bool) :
    ∀ t, t ≤ q*(w.length+2)^k →
      ∃ (sl : Fin k → Fin 4) (hb : Bool),
        (refEquiv k q).symm (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) 0
          ((k+1)*t) (liveScheduleSpec M p).start) =
            (((refRun M w.length w t).1, hb), sl) ∧
        (hb = true ↔ ∃ s < t, RefBlocked M w.length w s) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨fun _ => 0, false, ?_, ?_⟩
      · simp [cwStreamFoldInterval, liveScheduleSpec, refRun_zero, refInit]
      · simp
  | succ t ih =>
      intro ht
      obtain ⟨sl,hb,hfold,hflag⟩ := ih (by omega)
      have hlt : t < q*(w.length+2)^k := by omega
      have hsplit : cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) 0
          ((k+1)*(t+1)) (liveScheduleSpec M p).start =
          cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t)
            (k+1) (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) 0
              ((k+1)*t) (liveScheduleSpec M p).start) := by
        have h := cwStreamFoldInterval_append (liveScheduleSpec M p) (HolzerBPInput w)
          0 ((k+1)*t) (k+1) (liveScheduleSpec M p).start
        rw [Nat.zero_add] at h
        rw [Nat.mul_succ]
        exact h
      rw [hsplit]
      have hc : (refEquiv k q).symm
          (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t) (k+1)
            (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) 0 ((k+1)*t)
              (liveScheduleSpec M p).start)) =
            liveApplyMap M (((refEquiv k q).symm (cwStreamFoldInterval (liveScheduleSpec M p)
              (HolzerBPInput w) 0 ((k+1)*t) (liveScheduleSpec M p).start)).1,
              fun i => readSlot w.length w (p i w.length t)) :=
        liveCycle_fold M p w t hlt _
      rw [hc, hfold]
      let slots := fun i => readSlot w.length w (p i w.length t)
      cases hb with
      | true =>
          have hblocked := hflag.mp rfl
          obtain ⟨u,hu,hbu⟩ := hblocked
          have hh := refRun_frozen M hbu (t-u)
          rw [Nat.add_sub_cancel' hu.le] at hh
          have hnext := refRun_blocked_step M hh.2
          refine ⟨slots, true, ?_, ?_⟩
          · rw [hnext]
            simp [liveApplyMap, slots]
          · exact ⟨fun _ => ⟨u, by omega, hbu⟩, fun _ => rfl⟩
      | false =>
          have hnb : ∀ s < t, ¬ RefBlocked M w.length w s := by
            intro s hs hbs
            exact Bool.false_ne_true (hflag.mpr ⟨s,hs,hbs⟩)
          obtain ⟨c,hc,_,hpos⟩ := run_of_ref M w t hnb
          have he : (fun i => p i w.length t) = (refRun M w.length w t).2 := by
            funext i
            rw [hp w t c hlt hc i, hpos]
          have hview : slotView slots = refView w.length w (refRun M w.length w t).2 := by
            dsimp [slots]
            have hre : (fun i => readSlot w.length w (p i w.length t)) =
                fun i => readSlot w.length w ((refRun M w.length w t).2 i) := by
              funext i
              rw [congrFun he i]
            rw [hre]
            exact slotView_readSlot w.length w (refRun M w.length w t).2
              (refRun_pos_le M w.length w t)
          cases hact : act0 M (refRun M w.length w t).1
              (refView w.length w (refRun M w.length w t).2) with
          | none =>
              refine ⟨slots, true, ?_, ?_⟩
              · change liveApplyMap M (((refRun M w.length w t).1, false), slots) =
                  (((refRun M w.length w (t+1)).1, true), slots)
                simp only [liveApplyMap, Bool.false_eq_true, ite_false, applyMap, hview, hact]
                rw [refRun_succ]
                simp only [refStep, hact]
              · have hbl : RefBlocked M w.length w t := hact
                exact ⟨fun _ => ⟨t, Nat.lt_succ_self t, hbl⟩, fun _ => rfl⟩
          | some a =>
              refine ⟨slots, false, ?_, ?_⟩
              · change liveApplyMap M (((refRun M w.length w t).1, false), slots) =
                  (((refRun M w.length w (t+1)).1, false), slots)
                simp only [liveApplyMap, Bool.false_eq_true, ite_false, applyMap, hview, hact]
                rw [refRun_succ]
                simp only [refStep, hact]
              · constructor
                · intro h
                  exact (Bool.false_ne_true h).elim
                · rintro ⟨s,hs,hbs⟩
                  have heq : s = t := by
                    by_cases h : s < t
                    · exact (hnb s h hbs).elim
                    · omega
                  subst s
                  unfold RefBlocked at hbs
                  rw [hact] at hbs
                  cases hbs

/-- The stream recognizes blocked-final acceptance, including rejection
of every diverging input. -/
theorem liveScheduleSpec_correct (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (hp : LiveScheduleCorrect M p) (w : List Bool) :
    w ∈ HolzerUniformLanguage M ↔ cwStreamAccepts (liveScheduleSpec M p) w := by
  show HolzerUniformAccepts M w ↔ _
  rw [accepts_iff_ref M hdet w]
  obtain ⟨sl,hb,hfold,hflag⟩ := liveFold_invariant M p hp w
    (q*(w.length+2)^k) le_rfl
  unfold cwStreamAccepts
  have hdepth : (liveScheduleSpec M p).depth w.length = (k+1)*(q*(w.length+2)^k) := rfl
  rw [hdepth]
  have hmem : ∀ σ, σ ∈ (liveScheduleSpec M p).accepting ↔
      ((refEquiv k q).symm σ).1.2 = true ∧ ((refEquiv k q).symm σ).1.1 ∈ M.final := by
    intro σ
    let τ : Fin (refB k q) := σ
    have h : τ ∈ (Finset.univ.filter (fun u : Fin (refB k q) =>
        ((refEquiv k q).symm u).1.2 = true ∧ ((refEquiv k q).symm u).1.1 ∈ M.final)) ↔
        ((refEquiv k q).symm τ).1.2 = true ∧ ((refEquiv k q).symm τ).1.1 ∈ M.final := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rw [hmem, hfold]
  show _ ↔ hb = true ∧ _
  rw [hflag]

/-- A deterministic defined-time machine with logspace-indexed live
head positions has an L-uniform logarithmic-depth Boolean formula
family. The original stream labels are independent of the actual word;
the formula-label graph follows from the uniform stream equivalence. -/
theorem liveSchedule_uniformNC (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (p : Fin k → ℕ → ℕ → ℕ)
    (hp : LiveScheduleCorrect M p) (hindex : ∀ j, HolzerIndexedBinary (p j)) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  rw [holzerUniformNC_eq_cwStream]
  exact ⟨liveScheduleSpec M p, liveScheduleSpec_indexable M p hindex,
    fun w => liveScheduleSpec_correct M hdet p hp w⟩

end

end Agafonov.Closing.Holzer3
