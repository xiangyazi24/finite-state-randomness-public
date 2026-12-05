import Agafonov.Closing.Holzer2.BussBitScan
import Agafonov.Closing.Holzer2.BussControlResume
import Agafonov.Closing.Holzer2.BussFiniteTests

/-!
# Two finite scans of the dyadic layer fields

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private abbrev LayerLow (H : ℕ) := (Fin 3 × Fin 3) × (Fin H × Fin H)
private abbrev LayerHigh (H : ℕ) := Fin 3 × ((Fin (H + 2) × Fin (H + 2)) × (Fin H × Fin H))
private abbrev LayerHeads := Fin 9 → ℕ
private abbrev LayerCells := Fin 9 → ℕ → Option (Bool ⊕ Fin 1)

private def layerCutoffInitial (cap : ℕ) : Fin (cap + 1) × Fin (cap + 1) :=
  (⟨0, Nat.succ_pos _⟩, ⟨min cap 1, Nat.lt_succ_of_le (min_le_left _ _)⟩)

private def layerLowInitial (H : ℕ) (hH : 0 < H) : LayerLow H :=
  (layerCutoffInitial 2, (⟨0, hH⟩, ⟨1 % H, Nat.mod_lt _ hH⟩))

private def layerLowStep (H : ℕ) (hH : 0 < H) (s : LayerLow H) (b : Bool) : LayerLow H :=
  (bussFiniteCutoffStep 2 s.1 b, bussFiniteResidueStep H hH s.2 b)

private def layerHighInitial {H : ℕ} (s : LayerLow H) : LayerHigh H :=
  (s.1.1, layerCutoffInitial (H + 1), s.2)

private def layerHighStep (H : ℕ) (hH : 0 < H) (s : LayerHigh H) (b : Bool) : LayerHigh H :=
  (s.1, bussFiniteCutoffStep (H + 1) s.2.1 b, bussFiniteResidueStep H hH s.2.2 b)

private abbrev layerLowRoutine (H : ℕ) (hH : 0 < H) :
    BussRoutine 1 7 (Fintype.card (Bool × LayerLow H)) :=
  bussBitScan 7 (fun _ => layerLowInitial H hH) (layerLowStep H hH) (fun _ => false)

private abbrev layerHighRoutine (H : ℕ) (hH : 0 < H) :
    BussRoutine 1 7 (Fintype.card (Bool × LayerHigh H)) :=
  bussBitScan 8 (fun _ => layerHighInitial (layerLowInitial H hH))
    (layerHighStep H hH) (fun _ => false)

private def layerHandoff (H : ℕ) (_ : Option Bool) (s : Fin (Fintype.card (Bool × LayerLow H))) :
    Fin (Fintype.card (Bool × LayerHigh H)) :=
  bussBitScanCode (LayerHigh H) (false, layerHighInitial ((bussBitScanCode (LayerLow H)).symm s).2)

/-- Scan the low and high fields on tapes seven and eight. The second
scan retains the low cutoff and continues the residue at the next place. -/
abbrev bussLayerScan (H : ℕ) (hH : 0 < H) : HolzerLogtimeMachine :=
  bussControlCompose (layerLowRoutine H hH) (layerHighRoutine H hH) (layerHandoff H)

private def layerLowAt (H : ℕ) (hH : 0 < H) (heads : LayerHeads) (cells : LayerCells)
    (pos : ℕ) (halted : Bool) (s : LayerLow H) : HolzerLogtimeConfig (layerLowRoutine H hH).toMachine :=
  bussBitScanConfig 7 (fun _ => layerLowInitial H hH) (layerLowStep H hH) (fun _ => false)
    (Function.update heads 8 0) cells pos halted s

private def layerHighAt (H : ℕ) (hH : 0 < H) (heads : LayerHeads) (cells : LayerCells)
    (pos : ℕ) (halted : Bool) (s : LayerHigh H) : HolzerLogtimeConfig (layerHighRoutine H hH).toMachine :=
  bussBitScanConfig 8 (fun _ => layerHighInitial (layerLowInitial H hH)) (layerHighStep H hH)
    (fun _ => false) heads cells pos halted s

private def layerLowFold (H : ℕ) (hH : 0 < H) (low : List Bool) : LayerLow H :=
  low.foldl (layerLowStep H hH) (layerLowInitial H hH)

private def layerHighFold (H : ℕ) (hH : 0 < H) (low high : List Bool) : LayerHigh H :=
  high.foldl (layerHighStep H hH) (layerHighInitial (layerLowFold H hH low))

/-- Position both field heads at their origins with the low scan ready. -/
def bussLayerScanEntry (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussLayerScan H hH) :=
  bussControlComposeLeft (layerLowRoutine H hH) (layerHighRoutine H hH) (layerHandoff H) candidate
    (layerLowAt H hH heads cells 0 false (layerLowInitial H hH))

/-- The stopped configuration records the two folds, with both field
heads on the blanks after their respective bit sequences. -/
def bussLayerScanExit (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (low high : List Bool) :
    HolzerLogtimeConfig (bussLayerScan H hH) :=
  let z := layerLowAt H hH heads cells low.length true (layerLowFold H hH low)
  bussControlComposeRight (layerLowRoutine H hH) (layerHighRoutine H hH) (layerHandoff H) candidate
    (layerHighAt H hH z.head cells high.length true (layerHighFold H hH low high))

/-- Read the low cutoff, high cutoff, and combined residue after both scans. -/
def bussLayerScanResult (H : ℕ) (hH : 0 < H) (s : Fin (bussLayerScan H hH).control) :
    Option (ℕ × ℕ × ℕ) :=
  (bussControlComposeRightState (layerLowRoutine H hH) (layerHighRoutine H hH) (layerHandoff H) s).bind
    fun q =>
      let r := (bussBitScanCode (LayerHigh H)).symm q
      if r.1 then some (r.2.1.val, r.2.2.1.1.val, r.2.2.2.1.val) else none

private theorem layerRestart (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : LayerHeads) (cells : LayerCells) (low : List Bool) :
    let s := layerLowFold H hH low
    let z := layerLowAt H hH heads cells low.length true s
    bussControlRestart (layerHighRoutine H hH) (layerHandoff H) candidate z =
      layerHighAt H hH z.head cells 0 false (layerHighInitial s) := by
  let s := layerLowFold H hH low
  let z := layerLowAt H hH heads cells low.length true s
  have hz : z.head 8 = 0 := by
    change Function.update (Function.update heads 8 0) 7 low.length (8 : Fin 9) = 0
    rw [Function.update_of_ne (by decide : (8 : Fin 9) ≠ 7), Function.update_self]
  have hh : Function.update z.head 8 0 = z.head := by
    rw [← hz]
    exact Function.update_eq_self _ _
  have hc : layerHandoff H candidate z.state =
      bussBitScanCode (LayerHigh H) (false, layerHighInitial s) := by
    change bussBitScanCode (LayerHigh H)
      (false, layerHighInitial ((bussBitScanCode (LayerLow H)).symm
        (bussBitScanCode (LayerLow H) (true, s))).2) = _
    rw [Equiv.symm_apply_apply]
  change (⟨layerHandoff H candidate z.state, z.head, z.cells⟩ :
      HolzerLogtimeConfig (layerHighRoutine H hH).toMachine) =
    ⟨bussBitScanCode (LayerHigh H) (false, layerHighInitial s), Function.update z.head 8 0, cells⟩
  rewrite [hc, hh]
  rfl

/-- Count both blank reads and the one dispatch between the scans. -/
theorem bussLayerScan_continue (H : ℕ) (hH : 0 < H) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (low high : List Bool)
    (hlo : ∀ k ≤ low.length, cells 7 k = low[k]?.map Sum.inl)
    (hhi : ∀ k ≤ high.length, cells 8 k = high[k]?.map Sum.inl) :
    bussContinue (bussLayerScan H hH) w time (some (bussLayerScanEntry H hH candidate heads cells))
        (low.length + high.length + 3) = some (bussLayerScanExit H hH candidate heads cells low high) := by
  let z₀ := layerLowAt H hH heads cells 0 false (layerLowInitial H hH)
  let z := layerLowAt H hH heads cells low.length true (layerLowFold H hH low)
  let v := layerHighAt H hH z.head cells high.length true (layerHighFold H hH low high)
  have hl : bussContinue (layerLowRoutine H hH).toMachine w time (some z₀) (low.length + 1) =
      some z := by
    have h := bussBitScan_continue (T := 7) 7 (fun _ => layerLowInitial H hH) (layerLowStep H hH)
      (fun _ => false) w time low (Function.update heads 8 0) cells 0 (layerLowInitial H hH)
      (by simpa only [Nat.zero_add] using hlo)
    exact h.trans (congrArg (fun p => some (layerLowAt H hH heads cells p true
      (layerLowFold H hH low))) (Nat.zero_add _))
  have hb : holzerLogtimeAction (layerLowRoutine H hH).toMachine w (time + (low.length + 1)) z =
      none :=
    bussBitScan_blocked (T := 7) 7 (fun _ => layerLowInitial H hH) (layerLowStep H hH)
      (fun _ => false) w (time + (low.length + 1)) (Function.update heads 8 0) cells low.length
      (layerLowFold H hH low)
  have hr : bussContinue (layerHighRoutine H hH).toMachine w (time + (low.length + 1) + 1)
      (some (bussControlRestart (layerHighRoutine H hH) (layerHandoff H) candidate z))
      (high.length + 1) = some v := by
    rw [layerRestart H hH candidate heads cells low]
    have h := bussBitScan_continue (T := 7) 8 (fun _ => layerHighInitial (layerLowInitial H hH))
      (layerHighStep H hH) (fun _ => false) w (time + (low.length + 1) + 1) high z.head cells 0
      (layerHighInitial (layerLowFold H hH low)) (by simpa only [Nat.zero_add] using hhi)
    exact h.trans (congrArg (fun p => some (layerHighAt H hH z.head cells p true
      (layerHighFold H hH low high))) (Nat.zero_add _))
  rw [show low.length + high.length + 3 = (low.length + 1) + 1 + (high.length + 1) by omega]
  exact bussControlCompose_continue (layerLowRoutine H hH) (layerHighRoutine H hH)
    (layerHandoff H) w candidate time (low.length + 1) (high.length + 1) z₀ z v hl hb hr

/-- After the two scans the composite is blocked at every absolute time. -/
theorem bussLayerScanExit_blocked (H : ℕ) (hH : 0 < H) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (low high : List Bool) :
    holzerLogtimeAction (bussLayerScan H hH) w time
      (bussLayerScanExit H hH candidate heads cells low high) = none := by
  let z := layerLowAt H hH heads cells low.length true (layerLowFold H hH low)
  exact bussControlComposeRight_blocked (layerLowRoutine H hH) (layerHighRoutine H hH)
    (layerHandoff H) w candidate time _ (bussBitScan_blocked (T := 7) 8
      (fun _ => layerHighInitial (layerLowInitial H hH)) (layerHighStep H hH) (fun _ => false)
      w time z.head cells high.length (layerHighFold H hH low high))

private theorem layerFoldProject {α β γ : Type} (step : α → β → α) (step' : γ → β → γ)
    (p : α → γ) (hp : ∀ s b, p (step s b) = step' (p s) b) (bits : List β) (s : α) :
    p (bits.foldl step s) = bits.foldl step' (p s) := by
  induction bits generalizing s with
  | nil => rfl
  | cons b bits ih =>
      change p (bits.foldl step (step s b)) = bits.foldl step' (step' (p s) b)
      rw [ih, hp]

private theorem layerHighKeepsLow (H : ℕ) (hH : 0 < H) (bits : List Bool) (s : LayerHigh H) :
    (bits.foldl (layerHighStep H hH) s).1 = s.1 := by
  induction bits generalizing s with
  | nil => rfl
  | cons b bits ih => exact ih (layerHighStep H hH s b)

private theorem layerHighFold_values (H : ℕ) (hH : 0 < H) (low high : List Bool) :
    let r := layerHighFold H hH low high
    r.1.val = min 2 (bussLowValue low) ∧
    r.2.1.1.val = min (H + 1) (bussLowValue high) ∧
    r.2.2.1.val = bussLowValue (low ++ high) % H := by
  let l := layerLowFold H hH low
  let r := layerHighFold H hH low high
  have hlo : l.1 = low.foldl (bussFiniteCutoffStep 2) (layerCutoffInitial 2) :=
    layerFoldProject (layerLowStep H hH) (bussFiniteCutoffStep 2) Prod.fst
      (fun _ _ => rfl) low (layerLowInitial H hH)
  have hkeep : r.1 = l.1.1 :=
    layerHighKeepsLow H hH high (layerHighInitial l)
  have hhi : r.2.1 = high.foldl (bussFiniteCutoffStep (H + 1)) (layerCutoffInitial (H + 1)) :=
    layerFoldProject (layerHighStep H hH) (bussFiniteCutoffStep (H + 1)) (fun s => s.2.1)
      (fun _ _ => rfl) high (layerHighInitial l)
  have hlowRes : l.2 = low.foldl (bussFiniteResidueStep H hH) (layerLowInitial H hH).2 :=
    layerFoldProject (layerLowStep H hH) (bussFiniteResidueStep H hH) Prod.snd
      (fun _ _ => rfl) low (layerLowInitial H hH)
  have hres : r.2.2 =
      (low ++ high).foldl (bussFiniteResidueStep H hH) (layerLowInitial H hH).2 := by
    calc
      _ = high.foldl (bussFiniteResidueStep H hH) l.2 :=
        layerFoldProject (layerHighStep H hH) (bussFiniteResidueStep H hH) (fun s => s.2.2)
          (fun _ _ => rfl) high (layerHighInitial l)
      _ = _ := by rw [List.foldl_append, hlowRes]
  change r.1.val = _ ∧ r.2.1.1.val = _ ∧ r.2.2.1.val = _
  refine ⟨?_, ?_, ?_⟩
  · rw [hkeep, hlo]
    exact (bussFiniteCutoff_spec 2 low).1
  · rw [hhi]
    exact (bussFiniteCutoff_spec (H + 1) high).1
  · rw [hres]
    exact (bussFiniteResidue_spec H hH (low ++ high)).1

/-- Decode both saturated values and the residue of the concatenated
little-endian layer number. -/
theorem bussLayerScanExit_result (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (low high : List Bool) :
    bussLayerScanResult H hH (bussLayerScanExit H hH candidate heads cells low high).state =
      some (min 2 (bussLowValue low), min (H + 1) (bussLowValue high),
        bussLowValue (low ++ high) % H) := by
  obtain ⟨hlo, hhi, hres⟩ := layerHighFold_values H hH low high
  simp only [bussLayerScanResult, bussLayerScanExit, bussControlComposeRightState_config,
    Option.bind_some, layerHighAt, bussBitScan_decode, if_true]
  rw [hlo, hhi, hres]


end

end Agafonov.Closing.Holzer2
