module
public import Agafonov.Closing.Holzer2.BussEdgeSetupStages
@[expose] public section

/-!
# Execute the dyadic graph edge program

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Combine the slot readers and oracle workspace with the coordinate
observations and paired position tests.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

variable {k q t : ℕ}

def edgeOneInitial (_ : Option Bool) : Fin 3 × Fin 3 := (0, 1)

/-- Store whether one coordinate equals the initial position. -/
def bussEdgeSetOne (data : BussEdgeMemory k q) (side : Fin 2) (i : Fin k) (one : Bool) :
    BussEdgeMemory k q :=
  let newSide := Function.update (data.2.atOne side) i one
  (data.1, { data.2 with atOne := Function.update data.2.atOne side newSide })

def edgeOneStage (T : BussEdgePlacement k t) (side : Fin 2) (i : Fin k) :
    BussStage (BussEdgeMemory k q) 1 t :=
  let F := bussBitScan (T.position side i) edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false)
  ⟨F.toMachine.control, F, fun b _ => F.start b, fun data s =>
    let one := decide (((bussBitScanCode (Fin 3 × Fin 3)).symm s).2.1.val = 1)
    bussEdgeSetOne data side i one⟩

private theorem edgeOneStage_run (T : BussEdgePlacement k t) (side : Fin 2) (i : Fin k)
    (w bits : List Bool) (time : ℕ) (candidate : Option Bool) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hh : before.heads (T.position side i) = 0)
    (hc : before.cells (T.position side i) = fun p => bits[p]?.map Sum.inl) :
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨bussEdgeSetOne before.data side i (decide (bussLowValue bits = 1)),
        Function.update before.heads (T.position side i) bits.length, before.cells⟩
    BussStagesRun w candidate [edgeOneStage T side i] time before (bits.length + 2) after := by
  let S := edgeOneStage T (q := q) side i
  let dst := T.position side i
  let start := edgeOneInitial candidate
  let res := bits.foldl (bussFiniteCutoffStep 2) start
  let z := bussBitScanConfig dst edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false)
    before.heads before.cells bits.length true res
  have he : bussStageEntry S candidate before =
      bussBitScanConfig dst edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false)
        before.heads before.cells 0 false start := by
    apply bussConfig_eq
    · rfl
    · change before.heads = Function.update before.heads dst 0
      rw [← hh, Function.update_eq_self]
    · rfl
  have hr : bussContinue S.routine.toMachine w time (some (bussStageEntry S candidate before))
      (bits.length + 1) = some z := by
    rw [he]
    have hx := bussBitScan_continue dst edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false)
      w time bits before.heads before.cells 0 start
      (fun p _ => by simpa only [Nat.zero_add] using congrFun hc p)
    change bussContinue (bussBitScan dst edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false)).toMachine w time (some (bussBitScanConfig dst edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false) before.heads before.cells 0 false start)) (bits.length + 1) = some z
    simpa only [Nat.zero_add, z, res] using hx
  have hb := bussBitScan_blocked dst edgeOneInitial (bussFiniteCutoffStep 2) (fun _ => false)
    w (time + (bits.length + 1)) before.heads before.cells bits.length res
  have hs : bussStageExit S before.data z =
      ⟨bussEdgeSetOne before.data side i (decide (bussLowValue bits = 1)),
        Function.update before.heads dst bits.length, before.cells⟩ := by
    have hd : ((bussBitScanCode (Fin 3 × Fin 3)).symm z.state).2.1.val = min 2 (bussLowValue bits) := by
      rw [bussBitScan_decode]
      exact (bussFiniteCutoff_spec 2 bits).1
    have hcut : min 2 (bussLowValue bits) = 1 ↔ bussLowValue bits = 1 := by omega
    change (⟨bussEdgeSetOne before.data side i (decide (((bussBitScanCode (Fin 3 × Fin 3)).symm z.state).2.1.val = 1)),
        Function.update before.heads dst bits.length, before.cells⟩ : BussStagePlacement (BussEdgeMemory k q) 1 t) = _
    rw [hd]
    simp only [hcut]
  have hrun := BussStagesRun.cons hr hb (BussStagesRun.nil (time + (bits.length + 1) + 1) (bussStageExit S before.data z))
  rw [hs] at hrun
  exact hrun

/-- Store one observation from an input query. -/
def bussEdgeSetProbe (data : BussEdgeMemory k q) (side : Fin 2) (i : Fin k)
    (probe : Option (HolzerTapeSym Bool)) : BussEdgeMemory k q :=
  let newSide := Function.update (data.2.probes side) i probe
  (data.1, { data.2 with probes := Function.update data.2.probes side newSide })

def edgeProbeStage (T : BussEdgePlacement k t) (side : Fin 2) (i : Fin k) :
    BussStage (BussEdgeMemory k q) 1 t :=
  let E := T.probeMap side i
  let F := BussRoutine.ofMachine (bussMountedMarked E)
  ⟨F.toMachine.control, F, fun _ _ => F.start none, fun data s =>
    bussEdgeSetProbe data side i (bussMountedMarkedResult E s)⟩

private theorem edgeProbeStage_run (T : BussEdgePlacement k t) (side : Fin 2) (i : Fin k)
    (w bits : List Bool) (time : ℕ) (candidate : Option Bool) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hzero : T.probeMap side i 0 = 0)
    (hhead₀ : before.heads 0 = 0) (hhead₅ : before.heads (T.probeMap side i 5) = 0)
    (hhead₃ : before.heads (T.probeMap side i 3) = bits.length - 1)
    (hhead₄ : before.heads (T.probeMap side i 4) = bits.length - 1)
    (hne : bits ≠ []) (hsrc : ∀ p < bits.length, before.cells (T.probeMap side i 4) p = bits[p]?.map Sum.inl)
    (hm₃ : before.cells (T.probeMap side i 3) = bussRulerMirrorTape)
    (hm₅ : before.cells (T.probeMap side i 5) = bussRulerMirrorTape)
    (hblank : ∀ p ≥ bits.length, before.cells 0 p = none) :
    let E := T.probeMap side i
    ∃ steps after, steps ≤ 4 * bits.length + 8 ∧
      BussStagesRun w candidate [edgeProbeStage T side i] time before steps after ∧
      after.data = bussEdgeSetProbe before.data side i (Agafonov.Closing.Holzer.markedQuery w (bussLowValue bits)) ∧
      after.heads 0 = 0 ∧ after.heads (E 3) = 0 ∧ after.heads (E 4) = 0 ∧ after.heads (E 5) = 0 ∧
      (∀ p ≥ bits.length, after.cells 0 p = none) ∧ (∀ j, j ≠ 0 → after.cells j = before.cells j) ∧
      (∀ j, (¬ ∃ a, E a = j) → after.heads j = before.heads j) := by
  let E := T.probeMap side i
  let S := edgeProbeStage T (q := q) side i
  obtain ⟨steps, z, hb, hrun, hstop, hresult, hframe⟩ :=
    bussMountedMarked_run E hzero w bits time before.heads before.cells hhead₀ hhead₅ hhead₃ hhead₄
      hne hsrc hm₃ hm₅ hblank
  let after := bussStageExit S before.data z
  refine ⟨steps + 1, after, by omega, ?_, ?_, hframe.indexHead, hframe.copyMirrorHead,
    hframe.sourceHead, hframe.mirrorHead, hframe.indexBlank, hframe.otherCells, hframe.outsideHeads⟩
  · exact BussStagesRun.cons hrun hstop (BussStagesRun.nil _ _)
  · exact congrArg (bussEdgeSetProbe before.data side i) hresult

/-- Store the comparison of one coordinate pair. -/
def bussEdgeSetComparison (data : BussEdgeMemory k q) (i : Fin k) (comparison : BussComparison) :
    BussEdgeMemory k q :=
  (data.1, { data.2 with comparisons := Function.update data.2.comparisons i comparison })

/-- Compare one pair of copied coordinate words. -/
def bussEdgeCompareStage (T : BussEdgePlacement k t) (i : Fin k) : BussStage (BussEdgeMemory k q) 1 t :=
  let E := T.compareMap i
  let F := bussMountedComparison E
  ⟨F.toMachine.control, F, fun _ _ => F.start none, fun data s =>
    let comparison := (bussMountedComparisonRead s).getD bussComparisonStart
    bussEdgeSetComparison data i comparison⟩

/-- The paired digit scan returns the exact comparison fold and leaves its tapes intact. -/
theorem bussEdgeCompareStage_run (T : BussEdgePlacement k t) (i : Fin k) (w : List Bool)
    (time : ℕ) (candidate : Option Bool) (pairs : List (Bool × Bool))
    (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (h₄ : before.heads (T.compareMap i 4) = 0) (h₅ : before.heads (T.compareMap i 5) = 0)
    (hc₄ : before.cells (T.compareMap i 4) = fun p => pairs[p]?.map (fun a => Sum.inl a.1))
    (hc₅ : before.cells (T.compareMap i 5) = fun p => pairs[p]?.map (fun a => Sum.inl a.2)) :
    let E := T.compareMap i
    ∃ after, BussStagesRun w candidate [bussEdgeCompareStage T i] time before (pairs.length + 2) after ∧
      after.data = bussEdgeSetComparison before.data i (pairs.foldl bussComparisonStep bussComparisonStart) ∧
      after.heads (E 4) = pairs.length ∧ after.heads (E 5) = pairs.length ∧
      (∀ j, j ≠ E 4 → j ≠ E 5 → after.heads j = before.heads j) ∧ after.cells = before.cells := by
  let E := T.compareMap i
  let S := bussEdgeCompareStage T (q := q) i
  let z := bussMountedComparisonExit E before.heads before.cells pairs
  obtain ⟨hrun, hstop⟩ := bussMountedComparison_run E w time before.heads before.cells pairs h₄ h₅ hc₄ hc₅
  obtain ⟨hh₄, hh₅, hh, hc⟩ := bussMountedComparisonExit_tapes E before.heads before.cells pairs
  refine ⟨bussStageExit S before.data z, ?_, ?_, hh₄, hh₅, hh, hc⟩
  · exact BussStagesRun.cons hrun hstop (BussStagesRun.nil _ _)
  · change bussEdgeSetComparison before.data i ((bussMountedComparisonRead z.state).getD bussComparisonStart) = _
    rw [bussMountedComparisonExit_read]
    rfl

/-- Read the position-one flag and marked query for one copied coordinate. -/
def bussEdgeObservePosition (T : BussEdgePlacement k t) (side : Fin 2) (i : Fin k) :
    List (BussStage (BussEdgeMemory k q) 1 t) :=
  let dst := T.position side i
  [edgeSavedRulerMove T 2 dst .left,
    edgeOneStage T side i,
    bussSingleAction (edgeStepLeftAction dst),
    edgeSavedRulerMove T 1 T.copyMirror .right,
    edgeProbeStage T side i]

/-- Read one marked coordinate and retain its position-one flag, within linear ruler time. -/
theorem bussEdgeObservePosition_run (T : BussEdgePlacement k t) (side : Fin 2) (i : Fin k)
    (w bits : List Bool) (e time : ℕ) (candidate : Option Bool)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hlen : bits.length = e + 2) (hzero : T.probeMap side i 0 = 0)
    (h₃ : T.probeMap side i 3 = T.copyMirror) (h₄ : T.probeMap side i 4 = T.position side i)
    (h₅ : T.probeMap side i 5 = T.queryMirror)
    (hdr : T.position side i ≠ T.savedRuler) (hmr : T.copyMirror ≠ T.savedRuler)
    (hh : before.heads T.savedRuler = e + 1) (hc : before.cells T.savedRuler = bussRulerIndexTape e)
    (hd : before.heads (T.position side i) = bits.length)
    (hbits : before.cells (T.position side i) = fun p => bits[p]?.map Sum.inl)
    (hindex : before.heads 0 = 0) (hcm : before.heads T.copyMirror = 0)
    (hqm : before.heads T.queryMirror = 0)
    (hcmCells : before.cells T.copyMirror = bussRulerMirrorTape)
    (hqmCells : before.cells T.queryMirror = bussRulerMirrorTape)
    (hblank : ∀ p ≥ bits.length, before.cells 0 p = none) :
    let E := T.probeMap side i
    ∃ steps after, steps ≤ 9 * e + 37 ∧
      BussStagesRun w candidate (bussEdgeObservePosition T side i) time before steps after ∧
      after.data = bussEdgeSetProbe (bussEdgeSetOne before.data side i (decide (bussLowValue bits = 1))) side i
        (Agafonov.Closing.Holzer.markedQuery w (bussLowValue bits)) ∧
      after.heads 0 = 0 ∧ after.heads T.copyMirror = 0 ∧ after.heads (T.position side i) = 0 ∧
      after.heads T.queryMirror = 0 ∧ (∀ p ≥ bits.length, after.cells 0 p = none) ∧
      (∀ j, j ≠ 0 → after.cells j = before.cells j) ∧
      (∀ j, (¬ ∃ a, E a = j) → after.heads j = before.heads j) := by
  let E := T.probeMap side i
  let dst := T.position side i
  let cm := T.copyMirror
  let qm := T.queryMirror
  have hne (a b : Fin 6) (h : a ≠ b) : E a ≠ E b := fun he => h (E.injective he)
  have hd₀ : dst ≠ 0 := by change T.position side i ≠ 0; rw [← h₄, ← hzero]; exact hne 4 0 (by decide)
  have hm₀ : cm ≠ 0 := by change T.copyMirror ≠ 0; rw [← h₃, ← hzero]; exact hne 3 0 (by decide)
  have hdm : dst ≠ cm := by change T.position side i ≠ T.copyMirror; rw [← h₄, ← h₃]; exact hne 4 3 (by decide)
  have hdq : dst ≠ qm := by change T.position side i ≠ T.queryMirror; rw [← h₄, ← h₅]; exact hne 4 5 (by decide)
  have hmq : cm ≠ qm := by change T.copyMirror ≠ T.queryMirror; rw [← h₃, ← h₅]; exact hne 3 5 (by decide)
  let a := 2 * e + 2 + 6
  let b := bits.length + 2
  let c := 2 * e + 1 + 6
  let v₁ : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨before.data, Function.update before.heads dst 0, before.cells⟩
  have h₁ : BussStagesRun w candidate [edgeSavedRulerMove T 2 dst .left] time before a v₁ := by
    have h := edgeSavedRulerMove_run T 2 e dst .left hd₀ hdr w time candidate before hh hc
    have hpos : bussRulerMovePosition .left (e + 2) (before.heads dst) = 0 := by
      change before.heads (T.position side i) - (e + 2) = 0
      rw [hd, hlen, Nat.sub_self]
    simpa only [v₁, a, hpos] using h
  have h₂ := edgeOneStage_run T side i w bits (time + a) candidate v₁
    (Function.update_self _ _ _) hbits
  let v₂ : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨bussEdgeSetOne before.data side i (decide (bussLowValue bits = 1)),
      Function.update v₁.heads dst bits.length, before.cells⟩
  have h₂' : BussStagesRun w candidate [edgeOneStage T side i] (time + a) v₁ b v₂ := h₂
  let v₃ : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨v₂.data, Function.update v₂.heads dst (bits.length - 1), before.cells⟩
  have h₃' : BussStagesRun w candidate [bussSingleAction (edgeStepLeftAction dst)] (time + a + b) v₂ 2 v₃ := by
    have h := edgeStepLeft_run dst w (time + a + b) candidate v₂
    simpa only [v₃, v₂, Function.update_self] using h
  have horizon (j : Fin (t + 2)) (h : j ≠ dst) : v₃.heads j = before.heads j := by
    simp only [v₃, v₂, v₁, Function.update_of_ne h]
  let v₄ : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨v₃.data, Function.update v₃.heads cm (e + 1), before.cells⟩
  have h₄' : BussStagesRun w candidate [edgeSavedRulerMove T 1 cm .right] (time + a + b + 2) v₃ c v₄ := by
    have h := edgeSavedRulerMove_run T 1 e cm .right hm₀ hmr w (time + a + b + 2) candidate v₃
      ((horizon _ hdr.symm).trans hh) hc
    have hpos : bussRulerMovePosition .right (e + 1) (v₃.heads cm) = e + 1 := by
      change v₃.heads cm + (e + 1) = e + 1
      rw [horizon _ hdm.symm]
      change before.heads T.copyMirror + (e + 1) = e + 1
      rw [hcm, Nat.zero_add]
    simpa only [v₄, c, hpos] using h
  have hz : before.cells dst = fun p => bits[p]?.map Sum.inl := hbits
  have hc₀ : v₄.heads 0 = 0 := by rw [show v₄.heads 0 = v₃.heads 0 from Function.update_of_ne hm₀.symm _ _,
      horizon _ hd₀.symm, hindex]
  have hquery : v₄.heads (E 5) = 0 := by
    rw [h₅]
    change Function.update v₃.heads cm (e + 1) qm = 0
    rw [Function.update_of_ne hmq.symm, horizon _ hdq.symm, hqm]
  have hcopy : v₄.heads (E 3) = bits.length - 1 := by
    rw [h₃]
    change Function.update v₃.heads cm (e + 1) cm = bits.length - 1
    rw [Function.update_self, hlen]
    omega
  have hr : v₄.heads (E 4) = bits.length - 1 := by
    rw [h₄]
    change Function.update (Function.update v₂.heads dst (bits.length - 1)) cm (e + 1) dst = _
    rw [Function.update_of_ne hdm, Function.update_self]
  have hread (p : ℕ) (_ : p < bits.length) : v₄.cells (E 4) p = bits[p]?.map Sum.inl := by rw [h₄]; exact congrFun hz p
  obtain ⟨d, out, htime, h₅', hdata, hi₀, hi₃, hi₄, hi₅, hb, ht, hrest⟩ :=
    edgeProbeStage_run T side i w bits (time + a + b + 2 + c) candidate v₄ hzero hc₀ hquery hcopy hr
      (by intro he; simp [he] at hlen) hread (by rw [h₃]; exact hcmCells) (by rw [h₅]; exact hqmCells) hblank
  refine ⟨a + b + 2 + c + d, out, by dsimp [a, b, c]; omega, ?_, hdata, hi₀, ?_, ?_, ?_, hb, ht, ?_⟩
  · have h₄₅ := h₄'.append (by simpa only [Nat.add_assoc] using h₅')
    have h₃₄₅ := h₃'.append (by simpa only [Nat.add_assoc] using h₄₅)
    have h₂₃₄₅ := h₂'.append (by simpa only [Nat.add_assoc] using h₃₄₅)
    have hall := h₁.append h₂₃₄₅
    simpa only [bussEdgeObservePosition, List.singleton_append, Nat.add_assoc] using hall
  · rwa [h₃] at hi₃
  · rwa [h₄] at hi₄
  · rwa [h₅] at hi₅
  · intro j hj
    have hj₃ : j ≠ cm := fun he => hj ⟨3, h₃.trans he.symm⟩
    have hj₄ : j ≠ dst := fun he => hj ⟨4, h₄.trans he.symm⟩
    rw [hrest j hj]
    change Function.update v₃.heads cm (e + 1) j = before.heads j
    rw [Function.update_of_ne hj₃, horizon _ hj₄]

/-- The finite sequence that decodes both slots, evaluates the
coordinate observations and compares each pair. -/
def bussEdgeStages (T : BussEdgePlacement k t) (q : ℕ) : List (BussStage (BussEdgeMemory k q) 1 t) :=
  bussEdgeNumberStages T q ++
  bussEdgePayloadStages T q 0 ++ bussEdgePayloadStages T q 1 ++
  bussEdgeSetupStages T ++
  (List.finRange k).flatMap (fun i => bussEdgeObservePosition T 0 i ++ bussEdgeObservePosition T 1 i ++ [bussEdgeCompareStage T i])

/-- The numbered edge program executes the selected tape operations and
accepts exactly when its retained indicator bit equals the candidate. -/
def bussEdgeProgram (T : BussEdgePlacement k t) (M : HolzerMachine Bool k q) (det : Bool)
    (seed : BussEdgeMemory k q) : BussStageSequence (BussEdgeMemory k q) 1 t :=
  bussStageSequence seed (fun data => bussEdgeDataAccept M det data.2) (bussEdgeStages T q)



end

end Agafonov.Closing.Holzer2
