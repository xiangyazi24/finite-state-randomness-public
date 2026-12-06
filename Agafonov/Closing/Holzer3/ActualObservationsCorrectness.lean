module
public import Agafonov.Closing.Holzer3.ActualObservations
public import Agafonov.Closing.Holzer3.LiveScheduleCorrectness
public import Agafonov.Holzer.UniformTheoremEight
@[expose] public section

/-!
# Correctness of the actual-observation product stream

Holzer (2002), Theorem 8. The product stream evaluates each parameterized
observation block independently on the actual word, then commits one
simulated transition. A blocked final verdict is absorbing. Only the
suppliers of the observation blocks remain a hypothesis.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Transporting a map is conjugation by the finite-state equivalence. -/
theorem observationSymm_liftMap {b : ℕ} (f : ObservationState q b → ObservationState q b)
    (s : Fin (observationWidth q b)) :
    (observationEquiv q b).symm (liftObservationMap f s) =
      f ((observationEquiv q b).symm s) := by
  simp [liftObservationMap]

/-- The read code decodes to the lifted supplier map. -/
theorem observationReadCode_decode (b c : ℕ) :
    cwMapDecodeNat (observationWidth q b) (observationReadCode (q := q) b c) =
      liftObservationMap (q := q) (observationReadMap (cwMapDecodeNat b c)) := by
  unfold observationReadCode cwMapDecodeNat
  rw [dite_eq_left (cwMapEncode _).isLt]
  exact cwMapDecode_encode _

/-- The commit code decodes to the guarded commit map. -/
theorem observationCommitCode_decode (M : HolzerMachine Bool k q) (S : ActualObservationStream k) :
    cwMapDecodeNat (observationWidth q S.stream.b) (observationCommitCode M S) =
      liftObservationMap (observationCommitMap M S) := by
  unfold observationCommitCode cwMapDecodeNat
  rw [dite_eq_left (cwMapEncode _).isLt]
  exact cwMapDecode_encode _

/-- Quotient and remainder at a macro slot are the macro number and the
within-macro slot. -/
theorem observationMacro_div_mod (B t j : ℕ) (hj : j ≤ B) :
    ((B+1)*t+j)/(B+1) = t ∧ ((B+1)*t+j)%(B+1) = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos B),
      Nat.div_eq_of_lt (by omega : j < B+1), Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

/-- Every slot of a macro with index below the configuration bound lies
within the product stream. -/
theorem observationMacro_lt (S : ActualObservationStream k) (n t j : ℕ)
    (ht : t < q*(n+2)^k) (hj : j ≤ S.blockLength n) :
    (S.blockLength n+1)*t+j < observationDepth S q n := by
  unfold observationDepth
  calc
    _ < (S.blockLength n+1)*t+(S.blockLength n+1) :=
      Nat.add_lt_add_left (by omega) _
    _ = (S.blockLength n+1)*(t+1) := by rw [Nat.mul_succ]
    _ ≤ (S.blockLength n+1)*(q*(n+2)^k) :=
      Nat.mul_le_mul_left _ (by omega)

/-- During a read slot, the product step applies the corresponding
supplier instruction to its working state and preserves the outer
control. -/
theorem observationRead_apply (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    {n : ℕ} (x : Fin n → Bool) (t j : ℕ)
    (ht : t < q*(n+2)^k) (hj : j < S.blockLength n)
    (s : Fin (observationWidth q S.stream.b)) :
    (observationEquiv q S.stream.b).symm
      (cwStreamApply x (cwStreamInstruction (observationProductSpec M S hf) n
        ((S.blockLength n+1)*t+j)) s) =
      (((observationEquiv q S.stream.b).symm s).1,
        cwStreamApply x (cwStreamInstruction S.stream n (S.blockLength n*t+j))
          ((observationEquiv q S.stream.b).symm s).2) := by
  have hdm := observationMacro_div_mod (S.blockLength n) t j hj.le
  have hc : ¬ observationCommitSlot S n ((S.blockLength n+1)*t+j) := by
    unfold observationCommitSlot
    rw [hdm.2]
    exact Nat.ne_of_lt hj
  have hs : observationSlot S n ((S.blockLength n+1)*t+j) = S.blockLength n*t+j := by
    simp only [observationSlot, hdm.1, hdm.2]
  have hlt : (S.blockLength n+1)*t+j < (observationProductSpec M S hf).depth n :=
    observationMacro_lt S n t j ht hj.le
  have hinner := observationSlot_lt S hf n _ hlt hc
  rw [hs] at hinner
  have hdesc := S.stream.descriptor_valid n (S.blockLength n*t+j) hinner
  simp only [cwStreamInstruction, ite_eq_left hlt, ite_eq_left hinner]
  obtain h | h := hdesc
  · simp [cwStreamDecodeDescriptor, observationProductSpec, observationDescriptor, hc, hs,
      h.1, observationReadCode_decode, cwStreamApply, observationSymm_liftMap,
      observationReadMap]
  · simp [cwStreamDecodeDescriptor, observationProductSpec, observationDescriptor,
      hc, hs, h.1, h.2.1, observationReadCode_decode, cwStreamApply]
    split <;> simp [observationSymm_liftMap, observationReadMap]

/-- The last slot of a macro performs the guarded commit, resetting the
supplier to its fixed starting state. -/
theorem observationCommit_apply (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    {n : ℕ} (x : Fin n → Bool) (t : ℕ) (ht : t < q*(n+2)^k)
    (s : Fin (observationWidth q S.stream.b)) :
    (observationEquiv q S.stream.b).symm
      (cwStreamApply x (cwStreamInstruction (observationProductSpec M S hf) n
        ((S.blockLength n+1)*t+S.blockLength n)) s) =
      observationCommitMap M S ((observationEquiv q S.stream.b).symm s) := by
  have hdm := observationMacro_div_mod (S.blockLength n) t (S.blockLength n) le_rfl
  have hc : observationCommitSlot S n ((S.blockLength n+1)*t+S.blockLength n) := by
    exact hdm.2
  have hlt : (S.blockLength n+1)*t+S.blockLength n <
      (observationProductSpec M S hf).depth n :=
    observationMacro_lt S n t (S.blockLength n) ht le_rfl
  unfold cwStreamInstruction
  rw [ite_eq_left hlt]
  simp [cwStreamDecodeDescriptor, observationProductSpec, observationDescriptor,
    hc, observationCommitCode_decode, cwStreamApply, observationSymm_liftMap]

/-- Folding the read prefix of a macro folds exactly the corresponding
supplier block without changing the outer control. -/
theorem observationReads_fold (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    {n : ℕ} (x : Fin n → Bool) (t : ℕ) (ht : t < q*(n+2)^k) :
    ∀ j, j ≤ S.blockLength n → ∀ s : Fin (observationWidth q S.stream.b),
      (observationEquiv q S.stream.b).symm
        (cwStreamFoldInterval (observationProductSpec M S hf) x
          ((S.blockLength n+1)*t) j s) =
          (((observationEquiv q S.stream.b).symm s).1,
            cwStreamFoldInterval S.stream x (S.blockLength n*t) j
              ((observationEquiv q S.stream.b).symm s).2) := by
  intro j
  induction j with
  | zero =>
      intro _ s
      simp [cwStreamFoldInterval]
  | succ j ih =>
      intro hj s
      simp only [cwStreamFoldInterval]
      exact (observationRead_apply M S hf x t j ht (by omega)
        (cwStreamFoldInterval (observationProductSpec M S hf) x ((S.blockLength n+1)*t) j s)).trans
        (congrArg (fun u : ObservationState q S.stream.b =>
          (u.1, cwStreamApply x (cwStreamInstruction S.stream n (S.blockLength n*t+j)) u.2))
          (ih (by omega) s))

/-- Folding a whole macro performs one independently evaluated
observation block followed by the commit. -/
theorem observationMacro_fold (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    {n : ℕ} (x : Fin n → Bool) (t : ℕ) (ht : t < q*(n+2)^k)
    (s : Fin (observationWidth q S.stream.b)) :
      (observationEquiv q S.stream.b).symm
        (cwStreamFoldInterval (observationProductSpec M S hf) x
          ((S.blockLength n+1)*t) (S.blockLength n+1) s) =
          observationCommitMap M S
            (((observationEquiv q S.stream.b).symm s).1,
              cwStreamFoldInterval S.stream x (S.blockLength n*t) (S.blockLength n)
                ((observationEquiv q S.stream.b).symm s).2) := by
  let pre : Fin (observationWidth q S.stream.b) :=
    cwStreamFoldInterval (observationProductSpec M S hf) x ((S.blockLength n+1)*t)
      (S.blockLength n) s
  have hstep : (cwStreamFoldInterval (observationProductSpec M S hf) x
      ((S.blockLength n+1)*t) (S.blockLength n+1) s : Fin (observationWidth q S.stream.b)) =
      cwStreamApply x (cwStreamInstruction (observationProductSpec M S hf) n
        ((S.blockLength n+1)*t+S.blockLength n)) pre := rfl
  refine (congrArg (observationEquiv q S.stream.b).symm hstep).trans ?_
  exact (observationCommit_apply M S hf x t ht pre).trans
    (congrArg (observationCommitMap M S)
      (observationReads_fold M S hf x t ht (S.blockLength n) le_rfl s))

/-- After t macro-steps, the simulated control equals the padded actual
control, the supplier is reset, and the blocked flag is precisely the
existence of an earlier block. -/
theorem observationFold_invariant (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    (hp : ActualObservationCorrect M S) (w : List Bool) :
    ∀ t, t ≤ q*(w.length+2)^k →
      ∃ hb : Bool,
        (observationEquiv q S.stream.b).symm
          (cwStreamFoldInterval (observationProductSpec M S hf) (HolzerBPInput w) 0
            ((S.blockLength w.length+1)*t) (observationProductSpec M S hf).start) =
          (((refRun M w.length w t).1, hb), S.stream.start) ∧
        (hb = true ↔ ∃ s < t, RefBlocked M w.length w s) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨false, ?_, ?_⟩
      · simp [cwStreamFoldInterval, observationProductSpec, refRun_zero, refInit]
      · simp
  | succ t ih =>
      intro ht
      obtain ⟨hb,hfold,hflag⟩ := ih (by omega)
      have hlt : t < q*(w.length+2)^k := by omega
      let P := observationProductSpec M S hf
      let B := S.blockLength w.length
      have hsplit : cwStreamFoldInterval P (HolzerBPInput w) 0 ((B+1)*(t+1)) P.start =
          cwStreamFoldInterval P (HolzerBPInput w) ((B+1)*t) (B+1)
            (cwStreamFoldInterval P (HolzerBPInput w) 0 ((B+1)*t) P.start) := by
        have he := cwStreamFoldInterval_append P (HolzerBPInput w) 0 ((B+1)*t) (B+1) P.start
        rw [Nat.zero_add] at he
        rw [Nat.mul_succ]
        exact he
      dsimp only [P, B] at hsplit
      rw [hsplit]
      have hc : (observationEquiv q S.stream.b).symm
          (cwStreamFoldInterval (observationProductSpec M S hf) (HolzerBPInput w)
            ((S.blockLength w.length+1)*t) (S.blockLength w.length+1)
            (cwStreamFoldInterval (observationProductSpec M S hf) (HolzerBPInput w) 0
              ((S.blockLength w.length+1)*t) (observationProductSpec M S hf).start)) =
          observationCommitMap M S
            (((observationEquiv q S.stream.b).symm
              (cwStreamFoldInterval (observationProductSpec M S hf) (HolzerBPInput w) 0
                ((S.blockLength w.length+1)*t) (observationProductSpec M S hf).start)).1,
              cwStreamFoldInterval S.stream (HolzerBPInput w)
                (S.blockLength w.length*t) (S.blockLength w.length)
                ((observationEquiv q S.stream.b).symm
                  (cwStreamFoldInterval (observationProductSpec M S hf) (HolzerBPInput w) 0
                    ((S.blockLength w.length+1)*t) (observationProductSpec M S hf).start)).2) :=
        observationMacro_fold M S hf (HolzerBPInput w) t hlt _
      rw [hc, hfold]
      let z := cwStreamFoldInterval S.stream (HolzerBPInput w)
        (S.blockLength w.length*t) (S.blockLength w.length) S.stream.start
      cases hb with
      | true =>
          obtain ⟨u,hu,hbu⟩ := hflag.mp rfl
          have hh := refRun_frozen M hbu (t-u)
          rw [Nat.add_sub_cancel' hu.le] at hh
          have hn := refRun_blocked_step M hh.2
          refine ⟨true, ?_, ?_⟩
          · rw [hn]
            simp [observationCommitMap]
          · exact ⟨fun _ => ⟨u, by omega, hbu⟩, fun _ => rfl⟩
      | false =>
          have hnb : ∀ s < t, ¬ RefBlocked M w.length w s := by
            intro s hs hbs
            exact Bool.false_ne_true (hflag.mpr ⟨s,hs,hbs⟩)
          obtain ⟨c,hc,_,hpos⟩ := run_of_ref M w t hnb
          have hview : S.decode z = refView w.length w (refRun M w.length w t).2 := by
            have he := hp w t c hlt hc
            rw [observe_eq_refView, hpos] at he
            exact he
          cases ha : act0 M (refRun M w.length w t).1
              (refView w.length w (refRun M w.length w t).2) with
          | none =>
              refine ⟨true, ?_, ?_⟩
              · change observationCommitMap M S (((refRun M w.length w t).1,false),z) =
                  (((refRun M w.length w (t+1)).1,true),S.stream.start)
                simp only [observationCommitMap, Bool.false_eq_true, ite_false, hview, ha]
                rw [refRun_succ]
                simp only [refStep, ha]
              · have hbl : RefBlocked M w.length w t := ha
                exact ⟨fun _ => ⟨t, Nat.lt_succ_self t, hbl⟩, fun _ => rfl⟩
          | some a =>
              refine ⟨false, ?_, ?_⟩
              · change observationCommitMap M S (((refRun M w.length w t).1,false),z) =
                  (((refRun M w.length w (t+1)).1,false),S.stream.start)
                simp only [observationCommitMap, Bool.false_eq_true, ite_false, hview, ha]
                rw [refRun_succ]
                simp only [refStep, ha]
              · constructor
                · intro h
                  exact (Bool.false_ne_true h).elim
                · rintro ⟨s,hs,hbs⟩
                  have he : s=t := by
                    by_cases h : s < t
                    · exact (hnb s h hbs).elim
                    · omega
                  subst s
                  unfold RefBlocked at hbs
                  rw [ha] at hbs
                  cases hbs

/-- The product stream recognizes exactly blocked-final acceptance. -/
theorem observationProductSpec_correct (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (S : ActualObservationStream k)
    (hf : ActualObservationFits S q) (hp : ActualObservationCorrect M S)
    (w : List Bool) :
    w ∈ HolzerUniformLanguage M ↔ cwStreamAccepts (observationProductSpec M S hf) w := by
  show HolzerUniformAccepts M w ↔ _
  rw [accepts_iff_ref M hd w]
  obtain ⟨hb,hfold,hflag⟩ := observationFold_invariant M S hf hp w
    (q*(w.length+2)^k) le_rfl
  unfold cwStreamAccepts
  have hdepth : (observationProductSpec M S hf).depth w.length =
      (S.blockLength w.length+1)*(q*(w.length+2)^k) := rfl
  rw [hdepth]
  have hmem : ∀ σ, σ ∈ (observationProductSpec M S hf).accepting ↔
      ((observationEquiv q S.stream.b).symm σ).1.2 = true ∧
        ((observationEquiv q S.stream.b).symm σ).1.1 ∈ M.final := by
    intro σ
    let τ : Fin (observationWidth q S.stream.b) := σ
    have h : τ ∈ (Finset.univ.filter (fun u : Fin (observationWidth q S.stream.b) =>
        ((observationEquiv q S.stream.b).symm u).1.2 = true ∧
          ((observationEquiv q S.stream.b).symm u).1.1 ∈ M.final)) ↔
        ((observationEquiv q S.stream.b).symm τ).1.2 = true ∧
          ((observationEquiv q S.stream.b).symm τ).1.1 ∈ M.final := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rw [hmem, hfold]
  show _ ↔ hb = true ∧ _
  rw [hflag]

/-- A uniform actual-input observation supplier suffices for membership
in L-uniform NC¹, without any length-only schedule hypothesis. -/
theorem actualObservations_uniformNC (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (S : ActualObservationStream k)
    (hf : ActualObservationFits S q) (hi : ActualObservationIndexed S)
    (hp : ActualObservationCorrect M S) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  rw [holzerUniformNC_eq_cwStream]
  exact ⟨observationProductSpec M S hf, observationProductSpec_indexable M S hf hi,
    fun w => observationProductSpec_correct M hd S hf hp w⟩


/-- The commit of the scheduled stream retains all buffered symbols,
including at a block and after a previously latched block. -/
theorem liveApplyMap_slots (M : HolzerMachine Bool k q) (s : RefState k q) :
    (liveApplyMap M s).2 = s.2 := by
  unfold liveApplyMap
  split
  · rfl
  · unfold applyMap
    split <;> rfl

/-- A scheduled macro can also be used solely as an observation
block, reading its symbol buffer rather than its simulated control. -/
def scheduleObservationStream (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) : ActualObservationStream k where
  stream := liveScheduleSpec M p
  blockLength := fun _ => k+1
  decode := fun s => slotView ((refEquiv k q).symm s).2

/-- The scheduled stream contains exactly the required number of
observation blocks. -/
theorem scheduleObservation_fits (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) :
    ActualObservationFits (scheduleObservationStream M p) q := by
  intro n
  exact le_rfl

/-- The observation-block length is constant and the descriptors of the
scheduled stream are indexed whenever the position supplier is indexed. -/
theorem scheduleObservation_indexed (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (hi : ∀ j, HolzerIndexedBinary (p j)) :
    ActualObservationIndexed (scheduleObservationStream M p) :=
  ⟨liveScheduleSpec_indexable M p hi, lindexed_of_regComp (RegComp.const 1 (k+1))⟩

/-- A live-position supplier produces correct actual observations, even
when a queried configuration is terminal. This witnesses that the
actual-observation contract includes scheduled simulations. -/
theorem scheduleObservation_correct (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (hp : LiveScheduleCorrect M p) :
    ActualObservationCorrect M (scheduleObservationStream M p) := by
  intro w t c ht hc
  change slotView ((refEquiv k q).symm
    (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w)
      ((k+1)*t) (k+1) (liveScheduleSpec M p).start)).2 = HolzerObserve w c
  have hcyc : (refEquiv k q).symm
      (cwStreamFoldInterval (liveScheduleSpec M p) (HolzerBPInput w) ((k+1)*t) (k+1)
        (liveScheduleSpec M p).start) =
      liveApplyMap M (((refEquiv k q).symm (liveScheduleSpec M p).start).1,
        fun i => readSlot w.length w (p i w.length t)) :=
    liveCycle_fold M p w t ht _
  rw [hcyc, liveApplyMap_slots]
  have he : (fun i => readSlot w.length w (p i w.length t)) =
      fun i => readSlot w.length w (HolzerPositions c i) := by
    funext i
    rw [hp w t c ht hc i]
  rw [he, slotView_readSlot w.length w (HolzerPositions c) (fun i => by
    have hlt := (c.pos i).isLt
    change (c.pos i).val ≤ w.length+1
    omega)]
  exact (observe_eq_refView c).symm

/-- Every full-trajectory deterministic machine has the actual-observation
supplier obtained by the tally reference simulation. -/
theorem actualObservation_of_full (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (hF : HolzerF (HolzerUniformExecution M)) :
    ∃ S : ActualObservationStream k, ActualObservationFits S q ∧
      ActualObservationIndexed S ∧ ActualObservationCorrect M S := by
  let p (j : Fin k) (n t : ℕ) := curN q n (iterN M n t) j.val
  refine ⟨scheduleObservationStream M p, scheduleObservation_fits M p,
    scheduleObservation_indexed M p (fun j => ?_), scheduleObservation_correct M p ?_⟩
  · exact lindexed_of_regComp (regComp_curN (RegComp.coord 2 0) (regComp_iterN M) j.val)
  · intro w t c _ hc j
    have hpos := congrFun (ref_positions_eq M hd hF (w := List.replicate w.length false)
      (v := w) (by simp) t) j
    simp only [List.length_replicate] at hpos
    have hr := congrFun (ref_of_run M hd w t c hc).2.1 j
    exact (curN_iterN M w.length t j).trans (hpos.trans hr.symm)

/-- Precisely the L-uniform NC¹ languages have a deterministic
defined-time recognizer with a jointly indexed actual-observation
supplier. This characterization is a statement about languages;
it does not claim that every recognizer has such a supplier. -/
theorem uniformNC_iff_actualObservation (A : Set (List Bool)) :
    A ∈ HolzerUniformNCClass ↔
    ∃ k q, 0 < k ∧ ∃ M : HolzerMachine Bool k q,
      HolzerDeterministic M.instruction ∧ HolzerP (HolzerUniformExecution M) ∧
      (∃ S : ActualObservationStream k, ActualObservationFits S q ∧
        ActualObservationIndexed S ∧ ActualObservationCorrect M S) ∧
      HolzerUniformLanguage M = A := by
  constructor
  · intro h
    rw [(holzerTheoremEight_holds .full (Or.inl rfl)).2] at h
    obtain ⟨k,hk,_,_,_,q,M,hd,_,hF,hA⟩ := h
    exact ⟨k,q,hk,M,hd rfl,HolzerF_implies_P hF,
      actualObservation_of_full M (hd rfl) hF,hA⟩
  · rintro ⟨_,_,_,M,hd,_,⟨S,hf,hi,hp⟩,rfl⟩
    exact actualObservations_uniformNC M hd S hf hi hp

end

end Agafonov.Closing.Holzer3
