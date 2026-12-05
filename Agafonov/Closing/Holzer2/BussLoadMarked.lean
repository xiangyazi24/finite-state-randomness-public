import Agafonov.Closing.Holzer2.BussIndexLoad
import Agafonov.Closing.Holzer2.BussMarkedMachine
import Agafonov.Closing.Holzer2.BussFieldValue
import Agafonov.Closing.Holzer2.BussControlResume
import Agafonov.Closing.Holzer2.BussTapeEmbed

/-!
# Marked access from a little-endian position field

Holzer (2002), Lemma 7. Load the index in oracle order, then run
the two-predecessor probe with the newly aligned origin mirror.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private def loadMarkMap : Fin 4 ↪ Fin 6 where
  toFun := ![0, 1, 2, 5]
  inj' := by decide

private abbrev fieldProbe := BussRoutine.ofMachine bussMarkedMachine
private abbrev mountedProbe := fieldProbe.embedTapes loadMarkMap
private def probeStart (candidate : Option Bool) (_ : Fin 3) := mountedProbe.start candidate

/-- Copy a field from the source tape and query its marked position. -/
def bussLoadMarked : HolzerLogtimeMachine :=
  bussControlCompose bussIndexLoad mountedProbe probeStart

/-- Enter the composed lookup with both stages' scratch heads
in the placement required by the index copy. -/
def bussLoadMarkedEntry (heads : Fin 6 → ℕ)
    (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (bits : List Bool) :
    HolzerLogtimeConfig bussLoadMarked :=
  bussControlComposeLeft bussIndexLoad mountedProbe probeStart none (bussIndexLoadEntry heads cells bits)

/-- The last control carries the marked result as one of five cases. -/
def bussLoadMarkedResult (s : Fin bussLoadMarked.control) : Option (HolzerTapeSym Bool) :=
  (bussControlComposeRightState bussIndexLoad mountedProbe probeStart s).bind
    (fun q => bussMarkedResult (⟨q, fun _ => 0, fun _ _ => none⟩ : HolzerLogtimeConfig bussMarkedMachine))

private theorem loadMark_config_eq {M : HolzerLogtimeMachine} {a b : HolzerLogtimeConfig M}
    (hs : a.state = b.state) (hh : a.head = b.head) (hc : a.cells = b.cells) : a = b := by
  cases a
  cases b
  cases hs
  cases hh
  cases hc
  rfl

private theorem loadMarkResult_right (v : HolzerLogtimeConfig bussMarkedMachine)
    (heads : Fin 6 → ℕ) (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) :
    bussLoadMarkedResult
        (bussControlComposeRight bussIndexLoad mountedProbe probeStart none
          (bussTapeEmbedConfig fieldProbe loadMarkMap v heads cells)).state =
      bussMarkedResult v := by
  unfold bussLoadMarkedResult
  rw [bussControlComposeRightState_config, Option.bind_some]
  rfl

/-- The mounted lookup leaves the index and its new mirror at the
origin, retains the contents of the other tapes, and keeps the suffix blank. -/
structure BussLoadMarkedFrame (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (width : ℕ)
    (z : HolzerLogtimeConfig bussLoadMarked) : Prop where
  indexHead : z.head 0 = 0
  mirrorHead : z.head 5 = 0
  copyMirrorHead : z.head 3 = 0
  sourceHead : z.head 4 = 0
  otherCells : ∀ i, i ≠ 0 → z.cells i = cells i
  indexBlank : ∀ p ≥ width, z.cells 0 p = none

/-- The combined physical execution uses at most four steps per
coordinate bit plus fixed overhead. The result records the exact marked
read and the tape contents and head positions required at exit. -/
theorem bussLoadMarked_run_frame (w bits : List Bool) (time : ℕ) (heads : Fin 6 → ℕ)
    (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (hne : bits ≠ [])
    (hsrc : ∀ p < bits.length, cells 4 p = bits[p]?.map Sum.inl)
    (hmirror₃ : cells 3 = bussRulerMirrorTape) (hmirror₅ : cells 5 = bussRulerMirrorTape)
    (hblank : ∀ p ≥ bits.length, cells 0 p = none) :
    ∃ steps z, steps ≤ 4 * bits.length + 7 ∧
      bussContinue bussLoadMarked w time (some (bussLoadMarkedEntry heads cells bits)) steps = some z ∧
      holzerLogtimeAction bussLoadMarked w (time + steps) z = none ∧
      bussLoadMarkedResult z.state =
        Agafonov.Closing.Holzer.markedQuery w (bussLowValue bits) ∧
      BussLoadMarkedFrame cells bits.length z := by
  let a := bits.length + 1
  let copied := bussIndexLoadExit heads cells bits
  let entry := bussControlRestart mountedProbe probeStart none copied
  let narrow : HolzerLogtimeConfig bussMarkedMachine := bussTapeProject fieldProbe loadMarkMap entry
  let idle : HolzerLogtimeConfig bussDecrement := ⟨bussDecrement.start none, narrow.head, narrow.cells⟩
  have hm := bussIndexLoad_exit_tapes heads cells bits
  obtain ⟨hh₀, hh₅, hh₃, hh₄, hcell₀, hother⟩ := hm
  have hentry : narrow = bussMarkedEntry idle bits.reverse := by
    apply loadMark_config_eq
    · rfl
    · funext i
      fin_cases i
      · change copied.head 0 = bits.reverse.length - 1
        rw [List.length_reverse]
        exact hh₀
      · rfl
      · rfl
      · change copied.head 5 = bits.reverse.length - 1
        rw [List.length_reverse]
        exact hh₅
    · funext i
      fin_cases i
      · exact hcell₀
      · rfl
      · rfl
      · exact (hother 5 (by decide)).trans hmirror₅
  have hne' : bits.reverse ≠ [] := by simpa using hne
  obtain ⟨b, v, htime, hrun, hstop, hv, hframe⟩ :=
    bussMarkedMachine_run_frame w bits.reverse (time + a + 1) idle hne'
  let v' := bussTapeEmbedConfig fieldProbe loadMarkMap v entry.head entry.cells
  have htail : bussContinue mountedProbe.toMachine w (time + a + 1) (some entry) b = some v' := by
    have h := bussTapeEmbed_continue_project fieldProbe loadMarkMap rfl
      w (time + a + 1) b entry
    change bussContinue mountedProbe.toMachine w (time + a + 1) (some entry) b =
      (bussContinue bussMarkedMachine w (time + a + 1) (some narrow) b).map
        (fun z => bussTapeEmbedConfig fieldProbe loadMarkMap z entry.head entry.cells) at h
    rw [hentry, hrun] at h
    exact h
  have hblocked : holzerLogtimeAction mountedProbe.toMachine w (time + a + 1 + b) v' = none :=
    (bussTapeEmbed_blocked fieldProbe loadMarkMap rfl w _ v entry.head entry.cells).mpr hstop
  have hload := bussIndexLoad_continue w time heads cells bits hne hsrc hmirror₃ hblank
  have hloadStop := bussIndexLoad_exit_blocked w (time + a) heads cells bits
  have hfull := bussControlCompose_continue bussIndexLoad mountedProbe probeStart w none time a b
    (bussIndexLoadEntry heads cells bits) copied v' hload hloadStop htail
  let out : HolzerLogtimeConfig bussLoadMarked :=
    bussControlComposeRight bussIndexLoad mountedProbe probeStart none v'
  refine ⟨a + 1 + b, out, ?_, hfull, ?_, ?_, ?_⟩
  · rw [List.length_reverse] at htime
    dsimp [a]
    omega
  · have h := bussControlComposeRight_blocked bussIndexLoad mountedProbe probeStart w none _ v' hblocked
    change holzerLogtimeAction (bussControlCompose bussIndexLoad mountedProbe probeStart)
      w (time + (a + 1 + b)) (bussControlComposeRight bussIndexLoad mountedProbe probeStart none v') = none
    rw [show time + (a + 1 + b) = time + a + 1 + b by omega]
    exact h
  · change bussLoadMarkedResult
        (bussControlComposeRight bussIndexLoad mountedProbe probeStart none
          (bussTapeEmbedConfig fieldProbe loadMarkMap v entry.head entry.cells)).state = _
    rw [loadMarkResult_right, bussLowValue_reverse]
    exact hv
  · have htracks (i : Fin 4) :
        out.head (loadMarkMap i) = v.head i ∧ out.cells (loadMarkMap i) = v.cells i :=
      bussTapeEmbedConfig_image fieldProbe loadMarkMap v entry.head entry.cells i
    have ho₃ : ¬ ∃ i, loadMarkMap i = 3 := by decide
    have ho₄ : ¬ ∃ i, loadMarkMap i = 4 := by decide
    have eh₃ : out.head 3 = copied.head 3 :=
      (bussTapeEmbedConfig_outside fieldProbe loadMarkMap v entry.head entry.cells 3 ho₃).1
    have eh₄ : out.head 4 = copied.head 4 :=
      (bussTapeEmbedConfig_outside fieldProbe loadMarkMap v entry.head entry.cells 4 ho₄).1
    refine ⟨(htracks 0).1.trans hframe.indexHead, (htracks 3).1.trans hframe.mirrorHead,
      eh₃.trans hh₃, eh₄.trans hh₄, ?_, ?_⟩
    · intro i hi
      by_cases hselected : ∃ j, loadMarkMap j = i
      · obtain ⟨j, rfl⟩ := hselected
        fin_cases j
        · exact (hi rfl).elim
        · have hidle : idle.cells 1 = cells 1 := hother 1 (by decide)
          exact (htracks 1).2.trans (hframe.firstCells.trans hidle)
        · have hidle : idle.cells 2 = cells 2 := hother 2 (by decide)
          exact (htracks 2).2.trans (hframe.secondCells.trans hidle)
        · exact (htracks 3).2.trans (hframe.mirrorCells.trans hmirror₅.symm)
      · have hu := (bussTapeEmbedConfig_outside fieldProbe loadMarkMap v
          entry.head entry.cells i hselected).2
        exact hu.trans (hother i hi)
    · intro p hp
      obtain ⟨remaining, hlen, hindex⟩ := hframe.index
      have hpos : remaining.length ≤ p := by
        rw [hlen, List.length_reverse]
        exact hp
      have hzero : out.cells 0 = v.cells 0 := (htracks 0).2
      calc
        out.cells 0 p = v.cells 0 p := congrFun hzero p
        _ = remaining[p]?.map Sum.inl := congrFun hindex p
        _ = none := by
          rewrite [List.getElem?_eq_none_iff.mpr hpos]
          rfl

/-- The combined lookup returns the same marked observation as the
numerical position of the supplied little-endian field. -/
theorem bussLoadMarked_run (w bits : List Bool) (time : ℕ) (heads : Fin 6 → ℕ)
    (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (hne : bits ≠ [])
    (hsrc : ∀ p < bits.length, cells 4 p = bits[p]?.map Sum.inl)
    (hmirror₃ : cells 3 = bussRulerMirrorTape) (hmirror₅ : cells 5 = bussRulerMirrorTape)
    (hblank : ∀ p ≥ bits.length, cells 0 p = none) :
    ∃ steps z, steps ≤ 4 * bits.length + 7 ∧
      bussContinue bussLoadMarked w time (some (bussLoadMarkedEntry heads cells bits)) steps = some z ∧
      holzerLogtimeAction bussLoadMarked w (time + steps) z = none ∧
      bussLoadMarkedResult z.state =
        Agafonov.Closing.Holzer.markedQuery w (bussLowValue bits) := by
  obtain ⟨steps, z, htime, hrun, hstop, hresult, _⟩ :=
    bussLoadMarked_run_frame w bits time heads cells hne hsrc hmirror₃ hmirror₅ hblank
  exact ⟨steps, z, htime, hrun, hstop, hresult⟩


end

end Agafonov.Closing.Holzer2
