module
public import Agafonov.Closing.Holzer2.BussEdgeNumberStages
@[expose] public section

/-!
# Set up the dyadic edge oracle workspace

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Save the length ruler and prepare the index and mirror tapes for
successive coordinate observations.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

variable {k q t : ℕ}

private theorem edgeSetup_single (S : BussStage (BussEdgeMemory k q) 1 t)
    (w : List Bool) (candidate : Option Bool) (time steps : ℕ)
    (before after : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (z : HolzerLogtimeConfig S.routine.toMachine)
    (hr : bussContinue S.routine.toMachine w time (some (bussStageEntry S candidate before)) steps = some z)
    (hb : holzerLogtimeAction S.routine.toMachine w (time + steps) z = none)
    (he : bussStageExit S before.data z = after) :
    BussStagesRun w candidate [S] time before (steps + 1) after := by
  subst after
  exact BussStagesRun.cons hr hb (BussStagesRun.nil _ _)

/-- Move a tape head by the width supplied by the saved ruler. -/
def edgeSavedRulerMove (T : BussEdgePlacement k t) (C : ℕ) (dst : Fin (t + 2)) (d : Move) :
    BussStage (BussEdgeMemory k q) 1 t :=
  edgeOrdinaryStage (bussMountedRulerMove T.savedRuler C dst d)

/-- The saved ruler determines the exact duration and endpoint of that movement. -/
theorem edgeSavedRulerMove_run (T : BussEdgePlacement k t) (C e : ℕ)
    (dst : Fin (t + 2)) (dir : Move) (hd₀ : dst ≠ 0) (hds : dst ≠ T.savedRuler)
    (w : List Bool) (time : ℕ) (candidate : Option Bool) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hh : before.heads T.savedRuler = e + 1) (hc : before.cells T.savedRuler = bussRulerIndexTape e) :
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data, Function.update before.heads dst (bussRulerMovePosition dir (e + C) (before.heads dst)),
        before.cells⟩
    BussStagesRun w candidate [edgeSavedRulerMove T C dst dir] time before (2 * e + C + 6) after := by
  let S := edgeSavedRulerMove (q := q) T C dst dir
  let z : HolzerLogtimeConfig S.routine.toMachine :=
    bussMountedRulerMoveExit T.savedRuler C dst dir before.heads before.cells e
  obtain ⟨hr, hb⟩ := bussMountedRulerMove_run T.savedRuler C dst dir hd₀ hds w time e before.heads before.cells hh hc
  exact edgeSetup_single S w candidate time (2 * e + C + 5) before _ z hr hb rfl

/-- Move a selected tape head one cell left while retaining its symbol. -/
def edgeStepLeftAction (dst : Fin (t + 2)) (seen : Fin (t + 2) → Option (Bool ⊕ Fin 1))
    (j : Fin (t + 2)) : Option (Bool ⊕ Fin 1) × Move :=
  (seen j, if j = dst then .left else .stay)

/-- The single action has the corresponding head update and preserves tape contents. -/
theorem edgeStepLeft_run (dst : Fin (t + 2)) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (before : BussStagePlacement (BussEdgeMemory k q) 1 t) :
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data, Function.update before.heads dst (before.heads dst - 1), before.cells⟩
    BussStagesRun w candidate [bussSingleAction (edgeStepLeftAction dst)] time before 2 after := by
  let S := bussSingleAction (α := BussEdgeMemory k q) (edgeStepLeftAction dst)
  let z := bussSingleActionExit (edgeStepLeftAction dst) before
  obtain ⟨hr, hb⟩ := bussSingleAction_run (edgeStepLeftAction dst) before w time candidate
  have hhead : z.head = Function.update before.heads dst (before.heads dst - 1) := by
    funext i
    by_cases hi : i = dst <;> simp [z, bussSingleActionExit, edgeStepLeftAction, Move.apply, hi]
  have hcells : z.cells = before.cells := by
    funext i
    exact Function.update_eq_self _ _
  have hlast : bussStageExit S before.data z =
      ⟨before.data, Function.update before.heads dst (before.heads dst - 1), before.cells⟩ := by
    change (⟨before.data, z.head, z.cells⟩ : BussStagePlacement (BussEdgeMemory k q) 1 t) = _
    rw [hhead, hcells]
  exact edgeSetup_single S w candidate time 1 before _ z hr hb hlast

def edgePrepareMirrors (T : BussEdgePlacement k t) : BussStage (BussEdgeMemory k q) 1 t :=
  bussSingleAction (fun seen i =>
    (if i = T.copyMirror ∨ i = T.queryMirror then some (.inr 0) else seen i, .stay))

def edgeResetIndex (T : BussEdgePlacement k t) : BussStage (BussEdgeMemory k q) 1 t :=
  let E := (Equiv.swap (0 : Fin (t + 2)) T.savedRuler).toEmbedding
  let F := BussRoutine.ofMachine (bussRulerMove 1 T.savedRuler .left)
  edgeOrdinaryStage (F.embedTapes E)

private theorem edgeResetIndex_run (T : BussEdgePlacement k t) (e : ℕ) (w : List Bool)
    (candidate : Option Bool) (time : ℕ) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hn : T.savedRuler ≠ 0) (h₀ : before.heads 0 = e + 1)
    (hh : before.heads T.savedRuler = e + 1) (hc : before.cells T.savedRuler = bussRulerIndexTape e) :
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t := ⟨before.data, Function.update before.heads 0 0, before.cells⟩
    BussStagesRun w candidate [edgeResetIndex T] time before (2 * e + 7) after := by
  let swap := Equiv.swap (0 : Fin (t + 2)) T.savedRuler
  let E := swap.toEmbedding
  let F : BussRoutine 1 t (bussRulerMove 1 T.savedRuler .left).control :=
    BussRoutine.ofMachine (bussRulerMove 1 T.savedRuler .left)
  let S := edgeResetIndex (q := q) T
  let heads := fun i => before.heads (E i)
  let cells := fun i => before.cells (E i)
  let first : HolzerLogtimeConfig F.toMachine := bussRulerMoveEntry 1 T.savedRuler .left heads cells
  let last : HolzerLogtimeConfig F.toMachine := bussRulerMoveExit 1 T.savedRuler .left heads cells e
  let v : HolzerLogtimeConfig S.routine.toMachine := bussTapeEmbedConfig F E first before.heads before.cells
  let z : HolzerLogtimeConfig S.routine.toMachine := bussTapeEmbedConfig F E last before.heads before.cells
  have hzero : E 0 = T.savedRuler := Equiv.swap_apply_left _ _
  have hdst : E T.savedRuler = 0 := Equiv.swap_apply_right _ _
  have he : ∀ i, heads i = before.heads (E i) := fun _ => rfl
  have hi : v = bussStageEntry S candidate before := by
    apply bussConfig_eq
    · rfl
    · funext j
      let i := swap.symm j
      have hij : E i = j := Equiv.apply_symm_apply swap j
      change (bussTapeEmbedConfig F E first before.heads before.cells).head j = before.heads j
      rw [← hij, (bussTapeEmbedConfig_image F E first before.heads before.cells i).1]
      exact he i
    · funext j
      let i := swap.symm j
      have hij : E i = j := Equiv.apply_symm_apply swap j
      change (bussTapeEmbedConfig F E first before.heads before.cells).cells j = before.cells j
      rw [← hij, (bussTapeEmbedConfig_image F E first before.heads before.cells i).2]
      rfl
  have hd : heads 0 = e + 1 := (congrArg before.heads hzero).trans hh
  have hcell : cells 0 = bussRulerIndexTape e := (congrArg before.cells hzero).trans hc
  have hr : bussContinue F.toMachine w time (some first) (2 * e + 1 + 5) = some last :=
    bussRulerMove_run 1 T.savedRuler .left w e heads cells hcell time hn hd
  have hstop : holzerLogtimeAction F.toMachine w (time + (2 * e + 1 + 5)) last = none :=
    bussRulerMove_exit_blocked 1 T.savedRuler .left w e heads cells (time + (2 * e + 1 + 5))
  have hr' := bussTapeEmbed_continue_of_query F E (Or.inr fun _ => rfl) w time (2 * e + 1 + 5)
    (some first) before.heads before.cells
  change _ = (bussContinue F.toMachine w time (some first) (2 * e + 1 + 5)).map _ at hr'
  rw [hr] at hr'
  have hb := (bussTapeEmbed_blocked_of_query F E (Or.inr fun _ => rfl) w (time + (2 * e + 1 + 5))
    last before.heads before.cells).mpr hstop
  have hz : bussStageExit S before.data z = ⟨before.data, Function.update before.heads 0 0, before.cells⟩ := by
    change (⟨before.data, z.head, z.cells⟩ : BussStagePlacement (BussEdgeMemory k q) 1 t) = _
    congr 1
    · funext j
      let i := swap.symm j
      have hij : E i = j := Equiv.apply_symm_apply swap j
      change (bussTapeEmbedConfig F E last before.heads before.cells).head j = Function.update before.heads 0 0 j
      rw [← hij, (bussTapeEmbedConfig_image F E last before.heads before.cells i).1]
      change Function.update heads T.savedRuler (heads T.savedRuler - (e + 1)) i =
        Function.update before.heads 0 0 (E i)
      by_cases hs : i = T.savedRuler
      · rw [hs, hdst]
        simp only [Function.update_self]
        change before.heads (E T.savedRuler) - (e + 1) = 0
        rw [hdst, h₀, Nat.sub_self]
      · have hn' : E i ≠ 0 := fun h => hs (E.injective (h.trans hdst.symm))
        rw [Function.update_of_ne hs, Function.update_of_ne hn']
    · funext j
      let i := swap.symm j
      have hij : E i = j := Equiv.apply_symm_apply swap j
      change (bussTapeEmbedConfig F E last before.heads before.cells).cells j = before.cells j
      rw [← hij, (bussTapeEmbedConfig_image F E last before.heads before.cells i).2]
      rfl
  have hrun : bussContinue S.routine.toMachine w time (some (bussStageEntry S candidate before))
      (2 * e + 1 + 5) = some z := by
    change bussContinue S.routine.toMachine w time (some v) (2 * e + 1 + 5) = some z at hr'
    rw [hi] at hr'
    exact hr'
  exact edgeSetup_single S w candidate time (2 * e + 1 + 5) before _ z hrun hb hz

/-- Reserve the input index for probes while keeping a ruler and
the two origin mirrors on separate tapes. -/
def bussEdgeSetupStages (T : BussEdgePlacement k t) : List (BussStage (BussEdgeMemory k q) 1 t) :=
  [edgeOrdinaryStage (bussRulerSave T.savedRuler), edgeResetIndex T, edgePrepareMirrors T]

/-- Set up the reusable oracle workspace in linear ruler time. -/
theorem bussEdgeSetupStages_run (T : BussEdgePlacement k t) (e : ℕ) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hs : T.savedRuler ≠ 0) (hc₀ : T.copyMirror ≠ 0) (hq₀ : T.queryMirror ≠ 0)
    (hcs : T.copyMirror ≠ T.savedRuler) (hqs : T.queryMirror ≠ T.savedRuler)
    (hh : before.heads 0 = e + 1) (hc : before.cells 0 = bussRulerIndexTape e)
    (hsHead : before.heads T.savedRuler = 0) (hsCells : before.cells T.savedRuler = fun _ => none)
    (hcHead : before.heads T.copyMirror = 0) (hcCells : before.cells T.copyMirror = fun _ => none)
    (hqHead : before.heads T.queryMirror = 0) (hqCells : before.cells T.queryMirror = fun _ => none) :
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data,
        fun i => if i = 0 then 0 else if i = T.savedRuler then e + 1 else before.heads i,
        fun i => if i = T.savedRuler then bussRulerIndexTape e
          else if i = T.copyMirror ∨ i = T.queryMirror then bussRulerMirrorTape else before.cells i⟩
    BussStagesRun w candidate (bussEdgeSetupStages T) time before (4 * e + 14) after := by
  let S := edgeOrdinaryStage (k := k) (q := q) (bussRulerSave T.savedRuler)
  let a := 2 * e + 5
  let b := 2 * e + 7
  let z := bussRulerSaveExit T.savedRuler before.heads before.cells e
  let first := bussStageExit S before.data z
  have hr := bussRulerSave_run T.savedRuler hs w e before.heads before.cells hc time hh hsHead hsCells
  have hb := bussRulerSave_exit_blocked T.savedRuler w (time + (2 * e + 4)) before.heads before.cells e
  have hf : BussStagesRun w candidate [S] time before a first :=
    edgeSetup_single S w candidate time (2 * e + 4) before first z hr hb rfl
  obtain ⟨h₀, hd, hz₀, hds, hframe, hcframe⟩ :=
    bussRulerSave_exit_tapes T.savedRuler hs before.heads before.cells e
  let next : BussStagePlacement (BussEdgeMemory k q) 1 t := ⟨first.data, Function.update first.heads 0 0, first.cells⟩
  have hn : BussStagesRun w candidate [edgeResetIndex T] (time + a) first b next :=
    edgeResetIndex_run T e w candidate (time + a) first hs h₀ hd hds
  let A : BussStage (BussEdgeMemory k q) 1 t := edgePrepareMirrors T
  let act (seen : Fin (t + 2) → Option (Bool ⊕ Fin 1)) (i : Fin (t + 2)) :
      Option (Bool ⊕ Fin 1) × Move :=
    (if i = T.copyMirror ∨ i = T.queryMirror then some (.inr 0) else seen i, Move.stay)
  let last : HolzerLogtimeConfig A.routine.toMachine := bussSingleActionExit act next
  obtain ⟨hsingle, hblocked⟩ := bussSingleAction_run act next w (time + a + b) candidate
  have hmirror (j : Fin (t + 2)) (hj : j = T.copyMirror ∨ j = T.queryMirror) :
      next.heads j = 0 ∧ next.cells j = fun _ => none := by
    rcases hj with rfl | rfl
    · exact ⟨(Function.update_of_ne hc₀ _ _).trans ((hframe _ hc₀ hcs).trans hcHead),
        (hcframe _ hcs).trans hcCells⟩
    · exact ⟨(Function.update_of_ne hq₀ _ _).trans ((hframe _ hq₀ hqs).trans hqHead),
        (hcframe _ hqs).trans hqCells⟩
  have ht : bussStageExit A next.data last =
      ⟨before.data,
        fun i => if i = 0 then 0 else if i = T.savedRuler then e + 1 else before.heads i,
        fun i => if i = T.savedRuler then bussRulerIndexTape e
          else if i = T.copyMirror ∨ i = T.queryMirror then bussRulerMirrorTape else before.cells i⟩ := by
    change (⟨before.data, next.heads, last.cells⟩ : BussStagePlacement (BussEdgeMemory k q) 1 t) = _
    congr 1
    · funext i
      change Function.update z.head 0 0 i =
        (if i = 0 then 0 else if i = T.savedRuler then e + 1 else before.heads i)
      by_cases h : i = 0
      · rw [ite_eq_left h, h, Function.update_self]
      · rw [Function.update_of_ne h, ite_eq_right h]
        by_cases hs' : i = T.savedRuler
        · rw [ite_eq_left hs', hs']
          exact hd
        · rw [ite_eq_right hs']
          exact hframe i h hs'
    · funext i
      by_cases h : i = T.savedRuler
      · subst i
        have hm : ¬ (T.savedRuler = T.copyMirror ∨ T.savedRuler = T.queryMirror) :=
          fun h => h.elim (fun h => hcs h.symm) (fun h => hqs h.symm)
        change Function.update (next.cells T.savedRuler) (next.heads T.savedRuler)
          (if T.savedRuler = T.copyMirror ∨ T.savedRuler = T.queryMirror then some (.inr 0)
            else next.cells T.savedRuler (next.heads T.savedRuler)) = _
        rw [ite_eq_right hm, Function.update_eq_self, ite_eq_left rfl]
        exact hds
      · change Function.update (next.cells i) (next.heads i)
          (if i = T.copyMirror ∨ i = T.queryMirror then some (.inr 0)
            else next.cells i (next.heads i)) = _
        by_cases hm : i = T.copyMirror ∨ i = T.queryMirror
        · obtain ⟨hp, hs'⟩ := hmirror i hm
          simp only [ite_eq_left hm, ite_eq_right h, hp, hs']
          funext j
          by_cases hj : j = 0 <;> simp [hj, bussRulerMirrorTape]
        · simp only [ite_eq_right h, ite_eq_right hm, Function.update_eq_self]
          exact hcframe i h
  let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨before.data,
      fun i => if i = 0 then 0 else if i = T.savedRuler then e + 1 else before.heads i,
      fun i => if i = T.savedRuler then bussRulerIndexTape e
        else if i = T.copyMirror ∨ i = T.queryMirror then bussRulerMirrorTape else before.cells i⟩
  have hf' : BussStagesRun w candidate [A] (time + a + b) next 2 after :=
    edgeSetup_single A w candidate (time + a + b) 1 next after last hsingle hblocked ht
  have htail : BussStagesRun w candidate [A] (time + (a + b)) next 2 after := by
    rw [← Nat.add_assoc]
    exact hf'
  change BussStagesRun w candidate (bussEdgeSetupStages T) time before (4 * e + 14) after
  rw [show 4 * e + 14 = a + b + 2 by dsimp [a, b]; omega]
  exact (hf.append hn).append htail



end

end Agafonov.Closing.Holzer2
