module
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-!
# Fixed-width Buss scans

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. A finite
counter supplies the scan width, so no delimiter read is needed.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

variable {g T : ℕ} {σ : Type} [Fintype σ]

def fixedScanCode (K : ℕ) (σ : Type) [Fintype σ] :
    Fin (K + 1) × σ ≃ Fin (Fintype.card (Fin (K + 1) × σ)) :=
  Fintype.equivFin _

/-- Decode the remaining width and the accumulated fold state. -/
def bussCountedBitScanRead (K : ℕ) (s : Fin (Fintype.card (Fin (K + 1) × σ))) :
    Fin (K + 1) × σ :=
  (fixedScanCode K σ).symm s

def fixedScanPrevious {K : ℕ} (remaining : Fin (K + 1)) : Fin (K + 1) :=
  ⟨remaining.val - 1, (Nat.sub_le _ _).trans_lt remaining.isLt⟩

def fixedScanMoves (tape : Fin (T + 2)) (seen : Fin (T + 2) → Option (Bool ⊕ Fin g)) :
    Fin (T + 2) → Option (Bool ⊕ Fin g) × Move :=
  fun i => (seen i, if i = tape then .right else .stay)

def fixedScanTable (K : ℕ) (tape : Fin (T + 2)) (step : σ → Bool → σ)
    (control : Fin (K + 1) × σ) (seen : Fin (T + 2) → Option (Bool ⊕ Fin g)) :
    Option (Fin (Fintype.card (Fin (K + 1) × σ)) ×
      (Fin (T + 2) → Option (Bool ⊕ Fin g) × Move)) :=
  if control.1.val = 0 then none
  else match seen tape with
    | some (.inl b) =>
      some (fixedScanCode K σ (fixedScanPrevious control.1, step control.2 b), fixedScanMoves tape seen)
    | _ => none

/-- Scan exactly the configured width when the selected tape supplies
that many bits, updating only the accumulator and selected head. -/
abbrev bussCountedBitScan (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) : BussRoutine g T (Fintype.card (Fin (K + 1) × σ)) where
  start := fun candidate => fixedScanCode K σ (⟨K, Nat.lt_succ_self K⟩, initial candidate)
  accept := fun q => decide ((bussCountedBitScanRead K q : Fin (K + 1) × σ).1.val = 0)
  query := fun _ => false
  next := fun q seen _ => fixedScanTable K tape step (bussCountedBitScanRead (σ := σ) K q) seen

/-- Supply the tape file, selected head position, remaining width and
finite accumulator for a continuation of the scan. -/
def bussCountedBitScanConfig (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ)
    (remaining : Fin (K + 1)) (state : σ) :
    HolzerLogtimeConfig (bussCountedBitScan (g := g) K tape initial step).toMachine :=
  ⟨fixedScanCode K σ (remaining, state), Function.update heads tape pos, cells⟩

/-- The configuration's control decodes to the supplied counter and fold. -/
theorem bussCountedBitScan_decode (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ)
    (remaining : Fin (K + 1)) (state : σ) :
    bussCountedBitScanRead K
        (bussCountedBitScanConfig K tape initial step heads cells pos remaining state).state =
      (remaining, state) :=
  (fixedScanCode K σ).symm_apply_apply _

private theorem fixedScanAction (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (w : List Bool) (time : ℕ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ)
    (remaining : Fin (K + 1)) (state : σ) :
    holzerLogtimeAction (bussCountedBitScan (g := g) K tape initial step).toMachine w time
        (bussCountedBitScanConfig K tape initial step heads cells pos remaining state) =
      fixedScanTable K tape step (remaining, state)
        (fun i => cells i (Function.update heads tape pos i)) := by
  simp only [holzerLogtimeAction, BussRoutine.toMachine, bussCountedBitScan, bussCountedBitScanConfig,
    bussCountedBitScanRead, Equiv.symm_apply_apply]

private theorem fixedConfig_eq {M : HolzerLogtimeMachine} {z v : HolzerLogtimeConfig M}
    (hs : z.state = v.state) (hh : z.head = v.head) (hc : z.cells = v.cells) : z = v := by
  cases z
  cases v
  cases hs
  cases hh
  cases hc
  rfl

private theorem fixedScanStep (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (w : List Bool) (time : ℕ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ)
    (remaining : Fin (K + 1)) (state : σ) (b : Bool)
    (hremaining : remaining.val ≠ 0) (hb : cells tape pos = some (.inl b)) :
    bussStep (bussCountedBitScan (g := g) K tape initial step).toMachine w time
        (bussCountedBitScanConfig K tape initial step heads cells pos remaining state) =
      some (bussCountedBitScanConfig K tape initial step heads cells (pos + 1)
        (fixedScanPrevious remaining) (step state b)) := by
  rw [bussStep, fixedScanAction]
  simp only [fixedScanTable, ite_eq_right hremaining, Function.update_self, hb, Option.map_some]
  apply congrArg some
  refine fixedConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    change (if i = tape then Move.right else .stay).apply (Function.update heads tape pos i) =
      Function.update heads tape (pos + 1) i
    by_cases hi : i = tape
    · subst i
      simp only [ite_true, Function.update_self, Move.apply]
    · simp only [ite_eq_right hi, Function.update_of_ne hi, Move.apply]
  · funext i
    exact Function.update_eq_self _ _

private theorem fixedScanFirst {M : HolzerLogtimeMachine} {w : List Bool} {time : ℕ}
    {z z' : HolzerLogtimeConfig M} (h : bussStep M w time z = some z') (steps : ℕ) :
    bussContinue M w time (some z) (steps + 1) =
      bussContinue M w (time + 1) (some z') steps := by
  induction steps with
  | zero => exact h
  | succ steps ih =>
      change (bussContinue M w time (some z) (steps + 1)).bind
          (bussStep M w (time + (steps + 1))) =
        (bussContinue M w (time + 1) (some z') steps).bind (bussStep M w (time + 1 + steps))
      rw [ih, show time + (steps + 1) = time + 1 + steps by omega]

/-- Starting at an arbitrary supported remaining width, one step per
bit produces the fold and reduces the counter to zero. -/
theorem bussCountedBitScan_continue_remaining (K : ℕ) (tape : Fin (T + 2))
    (initial : Option Bool → σ) (step : σ → Bool → σ) (w : List Bool) (time : ℕ)
    (bits : List Bool) (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g))
    (pos : ℕ) (state : σ) (hbound : bits.length ≤ K)
    (hread : ∀ k < bits.length, cells tape (pos + k) = bits[k]?.map Sum.inl) :
    bussContinue (bussCountedBitScan (g := g) K tape initial step).toMachine w time
        (some (bussCountedBitScanConfig K tape initial step heads cells pos
          ⟨bits.length, Nat.lt_succ_of_le hbound⟩ state)) bits.length =
      some (bussCountedBitScanConfig K tape initial step heads cells (pos + bits.length) 0
        (bits.foldl step state)) := by
  induction bits generalizing time pos state with
  | nil => rfl
  | cons b bits ih =>
      have htailBound : bits.length ≤ K := by simp only [List.length_cons] at hbound; omega
      let remaining : Fin (K + 1) := ⟨(b :: bits).length, Nat.lt_succ_of_le hbound⟩
      have hremaining : remaining.val ≠ 0 := by
        change (b :: bits).length ≠ 0
        simp
      have hb : cells tape pos = some (.inl b) := hread 0 (by simp)
      have htail (k : ℕ) (hk : k < bits.length) :
          cells tape (pos + 1 + k) = bits[k]?.map Sum.inl := by
        have h := hread (k + 1) (Nat.succ_lt_succ hk)
        rw [List.getElem?_cons_succ] at h
        rw [show pos + 1 + k = pos + (k + 1) by omega]
        exact h
      have hp : fixedScanPrevious remaining = ⟨bits.length, Nat.lt_succ_of_le htailBound⟩ := by
        apply Fin.ext
        rfl
      have hs := fixedScanStep K tape initial step w time heads cells pos remaining state b
        hremaining hb
      rw [hp] at hs
      change bussContinue (bussCountedBitScan (g := g) K tape initial step).toMachine w time
          (some (bussCountedBitScanConfig K tape initial step heads cells pos remaining state))
          (bits.length + 1) =
        some (bussCountedBitScanConfig K tape initial step heads cells (pos + (bits.length + 1)) 0
          (bits.foldl step (step state b)))
      rw [fixedScanFirst hs, show pos + (bits.length + 1) = pos + 1 + bits.length by omega]
      exact ih (time := time + 1) (pos := pos + 1) (state := step state b) htailBound htail

/-- At full width, the scan ends after exactly the first K bits without
any requirement on the cell following them. -/
theorem bussCountedBitScan_continue (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (w : List Bool) (time : ℕ) (bits : List Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g))
    (pos : ℕ) (state : σ) (hwidth : bits.length = K)
    (hread : ∀ k < K, cells tape (pos + k) = bits[k]?.map Sum.inl) :
    bussContinue (bussCountedBitScan (g := g) K tape initial step).toMachine w time
        (some (bussCountedBitScanConfig K tape initial step heads cells pos
          ⟨K, Nat.lt_succ_self K⟩ state)) K =
      some (bussCountedBitScanConfig K tape initial step heads cells (pos + K) 0
        (bits.foldl step state)) := by
  have h := bussCountedBitScan_continue_remaining K tape initial step w time bits heads cells pos
    state hwidth.le (fun k hk => hread k (by simpa only [hwidth] using hk))
  have hc : (⟨bits.length, Nat.lt_succ_of_le hwidth.le⟩ : Fin (K + 1)) =
      ⟨K, Nat.lt_succ_self K⟩ := Fin.ext hwidth
  rw [hc, hwidth] at h
  exact h

/-- A zero counter blocks at every absolute time, including when
another bit is under the selected head. -/
theorem bussCountedBitScan_blocked (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (w : List Bool) (time : ℕ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (state : σ) :
    holzerLogtimeAction (bussCountedBitScan (g := g) K tape initial step).toMachine w time
      (bussCountedBitScanConfig K tape initial step heads cells pos 0 state) = none := by
  rewrite [fixedScanAction]
  rfl

/-- The explicit configuration assigns the selected position and retains
every other head and all tape contents. -/
theorem bussCountedBitScanConfig_tapes (K : ℕ) (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (step : σ → Bool → σ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ)
    (remaining : Fin (K + 1)) (state : σ) :
    let z := bussCountedBitScanConfig K tape initial step heads cells pos remaining state
    z.cells = cells ∧ z.head tape = pos ∧ ∀ i, i ≠ tape → z.head i = heads i := by
  refine ⟨rfl, ?_, ?_⟩
  · exact Function.update_self _ _ _
  · intro i hi
    exact Function.update_of_ne hi _ _


end

end Agafonov.Closing.Holzer2
