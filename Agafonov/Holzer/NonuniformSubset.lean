import Agafonov.Holzer.SubsetKernel

/-!
# Deterministic simulation of length-indexed instruction lists

Holzer (2002), Lemma 3. The subset execution preserves each real
prefix and has no real prefix without a represented source prefix.
Blocking, padding and common finite duration are then transferred
using this exact representation.
-/

namespace Agafonov.Holzer

noncomputable def holzerSubsetExecution {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) : HolzerExecution α k (HolzerSubsetSize q) :=
  ⟨(holzerSubsetCode q) {E.start},
    fun n t => (E.instructionAt n t).map holzerSubsetInstruction⟩

/-- Every subset step from a represented configuration maintains
the exact source reachability invariant. -/
theorem holzerSubsetStep_rep {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (d d' : HolzerConfig k (HolzerSubsetSize q) w.length)
    (hr : HolzerSubsetRep E w t ((holzerSubsetCode q).symm d.state) d.pos)
    (hs : HolzerStep (holzerSubsetExecution E) w t d d') :
    HolzerSubsetRep E w (t+1) ((holzerSubsetCode q).symm d'.state) d'.pos := by
  obtain ⟨a, η, hη, ha, hstate, hmove⟩ := hs
  change (E.instructionAt w.length t).map holzerSubsetInstruction = some η at hη
  obtain ⟨δ,hδ,hδeq⟩ := Option.map_eq_some_iff.mp hη
  subst η
  obtain ⟨htarget,hm⟩ := (holzerSubsetInstruction_enabled δ d.state
    (HolzerObserve w d) a).mp ha
  have hdecode : (holzerSubsetCode q).symm d'.state =
      holzerSubsetTargets δ ((holzerSubsetCode q).symm d.state) (HolzerObserve w d) :=
    (congrArg (holzerSubsetCode q).symm (hstate.trans htarget)).trans
      ((holzerSubsetCode q).symm_apply_apply _)
  rw [hdecode]
  exact holzerSubsetRep_step hr δ hδ a.2 hm hmove

/-- Every source step has a corresponding deterministic subset step,
when its source time is represented. -/
theorem holzerSubsetStep_lift {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hP : HolzerP E) (w : List α) (t : ℕ)
    (d : HolzerConfig k (HolzerSubsetSize q) w.length)
    (c c' : HolzerConfig k q w.length)
    (hrep : HolzerSubsetRep E w t ((holzerSubsetCode q).symm d.state) d.pos)
    (hc : HolzerRun E w t c) (hs : HolzerStep E w t c c') :
    ∃ d', HolzerStep (holzerSubsetExecution E) w t d d' ∧ c'.pos = d'.pos := by
  obtain ⟨a,δ,hδ,ha,_,hm⟩ := hs
  obtain ⟨hmem,hcp⟩ := (hrep.2 c).mp hc
  have hen : HolzerEnabled δ c.state (HolzerObserve w d) a := by
    rw [← holzerObserve_pos w c d hcp]
    exact ha
  have hmotion := holzerSubsetRep_motion hrep hP δ hδ c.state hmem a hen
  let b : HolzerAction k (HolzerSubsetSize q) :=
    ((holzerSubsetCode q) (holzerSubsetTargets δ ((holzerSubsetCode q).symm d.state)
      (HolzerObserve w d)), a.2)
  have hb : HolzerEnabled (holzerSubsetInstruction δ) d.state (HolzerObserve w d) b :=
    (holzerSubsetInstruction_enabled δ d.state _ b).mpr ⟨rfl,hmotion⟩
  let d' : HolzerConfig k (HolzerSubsetSize q) w.length := ⟨b.1,c'.pos⟩
  have hslot : (holzerSubsetExecution E).instructionAt w.length t =
      some (holzerSubsetInstruction δ) := by
    change (E.instructionAt w.length t).map holzerSubsetInstruction = _
    rw [hδ]
    rfl
  refine ⟨d', ⟨b, holzerSubsetInstruction δ, hslot, hb, rfl, ?_⟩, rfl⟩
  intro i
  change Int.ofNat (c'.pos i).val = Int.ofNat (d.pos i).val + HolzerOffset (a.2 i)
  rw [← hcp]
  exact hm i

theorem holzerSubsetRun_rep {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (d : HolzerConfig k (HolzerSubsetSize q) w.length)
    (hr : HolzerRun (holzerSubsetExecution E) w t d) :
    HolzerSubsetRep E w t ((holzerSubsetCode q).symm d.state) d.pos := by
  induction t generalizing d with
  | zero =>
      change d = HolzerInitial (holzerSubsetExecution E).start at hr
      subst d
      change HolzerSubsetRep E w 0
        ((holzerSubsetCode q).symm ((holzerSubsetCode q) {E.start}))
        (HolzerInitial (k := k) (n := w.length) E.start).pos
      rw [(holzerSubsetCode q).symm_apply_apply]
      exact holzerSubsetRep_initial E w
  | succ t ih =>
      obtain ⟨c,hc,hs⟩ := hr
      exact holzerSubsetStep_rep E w t c d (ih c hc) hs

theorem holzerSubsetRun_exists {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hP : HolzerP E) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length) (hc : HolzerRun E w t c) :
    ∃ d, HolzerRun (holzerSubsetExecution E) w t d ∧ c.pos = d.pos := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial E.start at hc
      subst c
      exact ⟨HolzerInitial (holzerSubsetExecution E).start,rfl,rfl⟩
  | succ t ih =>
      obtain ⟨c₀,hc₀,hs⟩ := hc
      obtain ⟨d,hd,_⟩ := ih c₀ hc₀
      obtain ⟨d',hd',he⟩ := holzerSubsetStep_lift E hP w t d c₀ c
        (holzerSubsetRun_rep E w t d hd) hc₀ hs
      exact ⟨d',⟨d,hd,hd'⟩,he⟩

/-- If the represented subset is blocked, every represented source
configuration is blocked. -/
theorem holzerSubsetBlocked_source {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hP : HolzerP E) (w : List α) (t : ℕ)
    (d : HolzerConfig k (HolzerSubsetSize q) w.length)
    (hd : HolzerMaximalFinite (holzerSubsetExecution E) w t d)
    (c : HolzerConfig k q w.length) (hc : HolzerRun E w t c) :
    HolzerBlocked E w t c := by
  intro c' hs
  obtain ⟨d',hd',_⟩ := holzerSubsetStep_lift E hP w t d c c'
    (holzerSubsetRun_rep E w t d hd.1) hc hs
  exact hd.2 d' hd'

/-- Padded reachability of a subset execution is witnessed by
padded reachability of the source with equal numerical positions. -/
theorem holzerSubsetPadded_transfer {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hP : HolzerP E) (w : List α) (t : ℕ)
    (d : HolzerConfig k (HolzerSubsetSize q) w.length)
    (hd : HolzerPaddedReach (holzerSubsetExecution E) w t d) :
    ∃ c, HolzerPaddedReach E w t c ∧ HolzerPositions c = HolzerPositions d := by
  rcases hd with hr | ⟨s,hst,hs⟩
  · have hrp := holzerSubsetRun_rep E w t d hr
    obtain ⟨c,hc⟩ := hrp.1
    refine ⟨c,Or.inl hc,?_⟩
    exact congrArg (fun p : Fin k → Fin (w.length + 2) => fun i => (p i).val)
      ((hrp.2 c).mp hc).2
  · have hrp := holzerSubsetRun_rep E w s d hs.1
    obtain ⟨c,hc⟩ := hrp.1
    refine ⟨c,Or.inr ⟨s,hst,hc,holzerSubsetBlocked_source E hP w s d hs c hc⟩,?_⟩
    exact congrArg (fun p : Fin k → Fin (w.length + 2) => fun i => (p i).val)
      ((hrp.2 c).mp hc).2

theorem holzerSubsetExecution_P {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hP : HolzerP E) :
    HolzerP (holzerSubsetExecution E) := by
  intro w v hlen t d e hd he
  have hrd := holzerSubsetRun_rep E w t d hd
  have hre := holzerSubsetRun_rep E v t e he
  obtain ⟨c,hc⟩ := hrd.1
  obtain ⟨b,hb⟩ := hre.1
  have hp : HolzerPositions c = HolzerPositions d :=
    congrArg (fun p : Fin k → Fin (w.length + 2) => fun i => (p i).val)
      ((hrd.2 c).mp hc).2
  have hq : HolzerPositions b = HolzerPositions e :=
    congrArg (fun p : Fin k → Fin (v.length + 2) => fun i => (p i).val)
      ((hre.2 b).mp hb).2
  exact hp.symm.trans ((hP w v hlen t c b hc hb).trans hq)

theorem holzerSubsetExecution_F {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hF : HolzerF E) :
    HolzerF (holzerSubsetExecution E) := by
  intro w v hlen t d e hd he
  have hP := HolzerF_implies_P hF
  obtain ⟨c,hc,hp⟩ := holzerSubsetPadded_transfer E hP w t d hd
  obtain ⟨b,hb,hq⟩ := holzerSubsetPadded_transfer E hP v t e he
  exact hp.symm.trans ((hF w v hlen t c b hc hb).trans hq)

theorem holzerSubsetExecution_U {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (hU : HolzerU E) :
    HolzerU (holzerSubsetExecution E) := by
  refine ⟨holzerSubsetExecution_P E hU.1,?_⟩
  intro n
  obtain ⟨T,hT⟩ := hU.2 n
  refine ⟨T,?_⟩
  intro w hw
  obtain ⟨⟨c,hc⟩,hbound⟩ := hT w hw
  obtain ⟨d,hd,_⟩ := holzerSubsetRun_exists E hU.1 w T c hc
  refine ⟨⟨d,hd⟩,?_⟩
  intro t e he
  obtain ⟨z,hz⟩ := (holzerSubsetRun_rep E w t e he).1
  refine ⟨(hbound t z hz).1,?_⟩
  constructor
  · intro hb
    exact (hbound t z hz).2.mp
      (holzerSubsetBlocked_source E hU.1 w t e ⟨he,hb⟩ z hz)
  · intro ht e' hs
    have hr : HolzerRun (holzerSubsetExecution E) w (t+1) e' := ⟨e,he,hs⟩
    obtain ⟨z',hz'⟩ := (holzerSubsetRun_rep E w (t+1) e' hr).1
    have hle := (hbound (t+1) z' hz').1
    omega

/-- The instruction-list simulation retains exactly the original
number of slots at each input length. -/
noncomputable def holzerNuSubset {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) :
    HolzerNonuniformMachine α k (HolzerSubsetSize q) where
  start := (holzerSubsetCode q) {M.start}
  final := by
    classical
    exact Finset.univ.filter (fun s => ∃ z ∈ (holzerSubsetCode q).symm s, z ∈ M.final)
  program := fun n => (M.program n).map holzerSubsetInstruction
  polynomial := by
    obtain ⟨C,d,hC,hb⟩ := M.polynomial
    refine ⟨C,d,hC,?_⟩
    intro n
    rw [List.length_map]
    exact hb n

private theorem holzerNuSubset_execution {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) :
    HolzerNonuniformExecution (holzerNuSubset M) =
      holzerSubsetExecution (HolzerNonuniformExecution M) := by
  have he : (fun (n t : ℕ) => ((M.program n).map holzerSubsetInstruction)[t]?) =
      (fun (n t : ℕ) => ((M.program n)[t]?).map holzerSubsetInstruction) := by
    funext n t
    exact List.getElem?_map
  change HolzerExecution.mk ((holzerSubsetCode q) {M.start})
      (fun n t => ((M.program n).map holzerSubsetInstruction)[t]?) =
    HolzerExecution.mk ((holzerSubsetCode q) {M.start})
      (fun n t => ((M.program n)[t]?).map holzerSubsetInstruction)
  rw [he]

private theorem holzerNuSubset_terminal_mem {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) (s : Fin (HolzerSubsetSize q)) :
    s ∈ (holzerNuSubset M).final ↔ ∃ z ∈ (holzerSubsetCode q).symm s, z ∈ M.final := by
  classical
  change s ∈ Finset.univ.filter (fun u =>
    ∃ z ∈ (holzerSubsetCode q).symm u, z ∈ M.final) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem holzerNuSubset_accepts {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (w : List α) :
    HolzerNonuniformAccepts (holzerNuSubset M) w ↔ HolzerNonuniformAccepts M w := by
  let E := HolzerNonuniformExecution M
  let T := (M.program w.length).length
  have hlen : ((holzerNuSubset M).program w.length).length = T := List.length_map _
  unfold HolzerNonuniformAccepts
  rw [hlen, holzerNuSubset_execution]
  constructor
  · rintro ⟨d,hd,hf⟩
    have hrep := holzerSubsetRun_rep E w T d hd
    obtain ⟨z,hz,hzf⟩ := (holzerNuSubset_terminal_mem M d.state).mp hf
    exact ⟨⟨z,d.pos⟩,holzerSubsetRep_run hrep hz,hzf⟩
  · rintro ⟨c,hc,hf⟩
    obtain ⟨d,hd,_⟩ := holzerSubsetRun_exists E hP w T c hc
    have hrep := holzerSubsetRun_rep E w T d hd
    exact ⟨d,hd,(holzerNuSubset_terminal_mem M d.state).mpr
      ⟨c.state,((hrep.2 c).mp hc).1,hf⟩⟩

/-- Lemma 3 for the nonuniform instruction model, in each of
the three trajectory conventions. -/
theorem holzerNuSubsetClaim_holds {α : Type} {k q : ℕ}
    (mode : HolzerTrajectory) (M : HolzerNonuniformMachine α k q) :
    HolzerNuSubsetClaim mode M := by
  intro h
  have hP : HolzerP (HolzerNonuniformExecution M) := by
    cases mode with
    | definedTime => exact h
    | full => exact HolzerF_implies_P h
    | synchronized => exact h.1.1
  refine ⟨HolzerSubsetSize q,holzerNuSubset M,?_,?_,?_,?_⟩
  · intro n δ hδ
    change δ ∈ (M.program n).map holzerSubsetInstruction at hδ
    obtain ⟨η,_,rfl⟩ := List.mem_map.mp hδ
    exact holzerSubsetInstruction_deterministic η
  · cases mode with
    | definedTime =>
        change HolzerP (HolzerNonuniformExecution (holzerNuSubset M))
        rw [holzerNuSubset_execution]
        exact holzerSubsetExecution_P _ hP
    | full =>
        change HolzerF (HolzerNonuniformExecution (holzerNuSubset M))
        rw [holzerNuSubset_execution]
        exact holzerSubsetExecution_F _ h
    | synchronized =>
        change HolzerNuU M at h
        change HolzerNuU (holzerNuSubset M)
        refine ⟨?_,?_⟩
        · rw [holzerNuSubset_execution]
          exact holzerSubsetExecution_U _ h.1
        · intro w t d hd
          rw [holzerNuSubset_execution] at hd
          have hrep := holzerSubsetRun_rep (HolzerNonuniformExecution M) w t d hd.1
          obtain ⟨c,hc⟩ := hrep.1
          have hb := holzerSubsetBlocked_source (HolzerNonuniformExecution M) hP
            w t d hd c hc
          have ht := h.2 w t c ⟨hc,hb⟩
          change t = ((M.program w.length).map holzerSubsetInstruction).length
          rw [List.length_map]
          exact ht
  · intro hW n δ hδ
    change δ ∈ (M.program n).map holzerSubsetInstruction at hδ
    obtain ⟨η,hη,rfl⟩ := List.mem_map.mp hδ
    exact holzerSubsetInstruction_oneWay η (hW n η hη)
  · apply Set.ext
    intro w
    exact holzerNuSubset_accepts M hP w

/-- The nonuniform part of Corollary 4 follows from the corresponding
same-head subset construction. -/
theorem holzerNuDiClass_eq (α : Type) (k : ℕ) (mode : HolzerTrajectory) (oneWay : Bool) :
    HolzerNuDiClass α k true oneWay mode =
      HolzerNuDiClass α k false oneWay mode := by
  apply Set.Subset.antisymm (HolzerNuDi_det_subset α k oneWay mode)
  intro L hL
  obtain ⟨hf,hn,hk,q,M,_,hw,hi,hl⟩ := hL
  obtain ⟨r,D,hd,hdi,how,he⟩ := holzerNuSubsetClaim_holds mode M hi
  exact ⟨hf,hn,hk,r,D,fun _ => hd,fun hw' => how (hw hw'),hdi,he.trans hl⟩

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerSubsetStep_rep
#print axioms Agafonov.Holzer.holzerSubsetStep_lift
#print axioms Agafonov.Holzer.holzerSubsetRun_rep
#print axioms Agafonov.Holzer.holzerSubsetRun_exists
#print axioms Agafonov.Holzer.holzerSubsetBlocked_source
#print axioms Agafonov.Holzer.holzerSubsetPadded_transfer
#print axioms Agafonov.Holzer.holzerSubsetExecution_P
#print axioms Agafonov.Holzer.holzerSubsetExecution_F
#print axioms Agafonov.Holzer.holzerSubsetExecution_U
#print axioms Agafonov.Holzer.holzerNuSubsetClaim_holds
#print axioms Agafonov.Holzer.holzerNuDiClass_eq
