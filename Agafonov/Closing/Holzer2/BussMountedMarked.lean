module
public import Agafonov.Closing.Holzer2.BussLoadMarked
@[expose] public section

/-!
# Mounted marked-input lookups

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. The lookup
acts on selected tapes of a larger machine and shares its query tape.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

variable {t : ℕ}

abbrev mountedMarkedRoutine : BussRoutine 1 4 bussLoadMarked.control :=
  BussRoutine.ofMachine bussLoadMarked

/-- Install the marked lookup on the selected tapes. -/
abbrev bussMountedMarked (E : Fin 6 ↪ Fin (t + 2)) : HolzerLogtimeMachine :=
  (mountedMarkedRoutine.embedTapes E).toMachine

/-- Enter the lookup with the caller's actual heads and cells. -/
def bussMountedMarkedEntry (E : Fin 6 ↪ Fin (t + 2)) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussMountedMarked E) :=
  ⟨bussLoadMarked.start none, heads, cells⟩

/-- The ambient lookup has the same finite result as its local routine. -/
def bussMountedMarkedResult (E : Fin 6 ↪ Fin (t + 2))
    (s : Fin (bussMountedMarked E).control) : Option (HolzerTapeSym Bool) :=
  bussLoadMarkedResult s

/-- The mounted lookup resets the query and new mirror heads and
preserves all non-index tape contents. -/
structure BussMountedMarkedFrame (E : Fin 6 ↪ Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) (width : ℕ)
    (z : HolzerLogtimeConfig (bussMountedMarked E)) : Prop where
  indexHead : z.head 0 = 0
  mirrorHead : z.head (E 5) = 0
  copyMirrorHead : z.head (E 3) = 0
  sourceHead : z.head (E 4) = 0
  outsideHeads : ∀ i, (¬ ∃ j, E j = i) → z.head i = heads i
  otherCells : ∀ i, i ≠ 0 → z.cells i = cells i
  indexBlank : ∀ p ≥ width, z.cells 0 p = none

private theorem mountedMarkedConfig_eq {M : HolzerLogtimeMachine} {z v : HolzerLogtimeConfig M}
    (hs : z.state = v.state) (hh : z.head = v.head) (hc : z.cells = v.cells) : z = v := by
  cases z
  cases v
  cases hs
  cases hh
  cases hc
  rfl

private theorem mountedMarked_project (E : Fin 6 ↪ Fin (t + 2)) (hzero : E 0 = 0)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (bits : List Bool) (hhead₀ : heads 0 = 0) (hhead₅ : heads (E 5) = 0)
    (hhead₃ : heads (E 3) = bits.length - 1) (hhead₄ : heads (E 4) = bits.length - 1) :
    bussTapeProject mountedMarkedRoutine E (bussMountedMarkedEntry E heads cells) =
      bussLoadMarkedEntry (fun i => heads (E i)) (fun i => cells (E i)) bits := by
  refine mountedMarkedConfig_eq ?_ ?_ ?_
  · rfl
  · change (fun i : Fin 6 => heads (E i)) =
      (bussLoadMarkedEntry (fun i => heads (E i)) (fun i => cells (E i)) bits).head
    funext i
    fin_cases i
    · exact (congrArg heads hzero).trans hhead₀
    · rfl
    · rfl
    · exact hhead₃
    · exact hhead₄
    · exact hhead₅
  · change (fun i : Fin 6 => cells (E i)) =
      (bussLoadMarkedEntry (fun i => heads (E i)) (fun i => cells (E i)) bits).cells
    funext i
    fin_cases i <;> rfl

/-- The mounted lookup executes the local timed run at the same absolute
times. It returns the marked observation, preserves every non-index tape,
and leaves the index blank from the original width onward. -/
theorem bussMountedMarked_run (E : Fin 6 ↪ Fin (t + 2)) (hzero : E 0 = 0)
    (w bits : List Bool) (time : ℕ) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hhead₀ : heads 0 = 0) (hhead₅ : heads (E 5) = 0)
    (hhead₃ : heads (E 3) = bits.length - 1) (hhead₄ : heads (E 4) = bits.length - 1)
    (hne : bits ≠ []) (hsrc : ∀ p < bits.length, cells (E 4) p = bits[p]?.map Sum.inl)
    (hmirror₃ : cells (E 3) = bussRulerMirrorTape)
    (hmirror₅ : cells (E 5) = bussRulerMirrorTape)
    (hblank : ∀ p ≥ bits.length, cells 0 p = none) :
    ∃ steps z, steps ≤ 4 * bits.length + 7 ∧
      bussContinue (bussMountedMarked E) w time (some (bussMountedMarkedEntry E heads cells))
        steps = some z ∧
      holzerLogtimeAction (bussMountedMarked E) w (time + steps) z = none ∧
      bussMountedMarkedResult E z.state =
        Agafonov.Closing.Holzer.markedQuery w (bussLowValue bits) ∧
      BussMountedMarkedFrame E heads cells bits.length z := by
  let entry := bussMountedMarkedEntry E heads cells
  have hentry := mountedMarked_project E hzero heads cells bits hhead₀ hhead₅ hhead₃ hhead₄
  obtain ⟨steps, v, htime, hrun, hstop, hresult, hframe⟩ :=
    bussLoadMarked_run_frame w bits time (fun i => heads (E i)) (fun i => cells (E i)) hne hsrc
      hmirror₃ hmirror₅ (by simpa only [hzero] using hblank)
  let z := bussTapeEmbedConfig mountedMarkedRoutine E v heads cells
  have hrun' := bussTapeEmbed_continue_project mountedMarkedRoutine E hzero w time steps entry
  have hentry' : bussTapeProject mountedMarkedRoutine E entry =
      bussLoadMarkedEntry (fun i => heads (E i)) (fun i => cells (E i)) bits := hentry
  rw [hentry'] at hrun'
  change _ = (bussContinue bussLoadMarked w time
    (some (bussLoadMarkedEntry (fun i => heads (E i)) (fun i => cells (E i)) bits)) steps).map _ at hrun'
  rw [hrun] at hrun'
  have htracks (i : Fin 6) : z.head (E i) = v.head i ∧ z.cells (E i) = v.cells i :=
    bussTapeEmbedConfig_image mountedMarkedRoutine E v heads cells i
  have hstop' := (bussTapeEmbed_blocked mountedMarkedRoutine E hzero w
    (time + steps) v heads cells).mpr hstop
  refine ⟨steps, z, htime, hrun', hstop', hresult, ?_⟩
  have hz₀ := (htracks 0).1.trans hframe.indexHead
  have hcell₀ := (htracks 0).2
  rw [hzero] at hz₀ hcell₀
  refine ⟨hz₀, (htracks 5).1.trans hframe.mirrorHead, (htracks 3).1.trans hframe.copyMirrorHead,
    (htracks 4).1.trans hframe.sourceHead, ?_, ?_, ?_⟩
  · intro i hi
    exact (bussTapeEmbedConfig_outside mountedMarkedRoutine E v heads cells i hi).1
  · intro i hi
    by_cases hselected : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hselected
      have hj : j ≠ 0 := fun he => hi ((congrArg E he).trans hzero)
      exact (htracks j).2.trans (hframe.otherCells j hj)
    · exact (bussTapeEmbedConfig_outside mountedMarkedRoutine E v
        heads cells i hselected).2
  · intro p hp
    rw [hcell₀]
    exact hframe.indexBlank p hp


end

end Agafonov.Closing.Holzer2
