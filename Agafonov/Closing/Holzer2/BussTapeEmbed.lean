module
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-! # Embedding a Buss routine's tapes -/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

variable {g t u c : ℕ}

def tapeRoute {α : Type} (E : Fin (t + 2) ↪ Fin (u + 2))
    (f : Fin (t + 2) → α) (extra : Fin (u + 2) → α) (j : Fin (u + 2)) : α := by
  classical
  exact if h : ∃ i, E i = j then f (Classical.choose h) else extra j

private theorem tapeRoute_image {α : Type} (E : Fin (t + 2) ↪ Fin (u + 2))
    (f : Fin (t + 2) → α) (extra : Fin (u + 2) → α) (i : Fin (t + 2)) :
    tapeRoute E f extra (E i) = f i := by
  have h : ∃ k, E k = E i := ⟨i, rfl⟩
  have hi : Classical.choose h = i := E.injective (Classical.choose_spec h)
  rw [tapeRoute, dite_eq_left h, hi]

private theorem tapeRoute_outside {α : Type} (E : Fin (t + 2) ↪ Fin (u + 2))
    (f : Fin (t + 2) → α) (extra : Fin (u + 2) → α) (j : Fin (u + 2))
    (hj : ¬ ∃ i, E i = j) : tapeRoute E f extra j = extra j := by
  rw [tapeRoute, dite_eq_right hj]

/-- Run a typed routine on selected tapes, leaving the other tapes unchanged. -/
abbrev BussRoutine.embedTapes (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2)) :
    BussRoutine g u c where
  start := F.start
  accept := F.accept
  query := F.query
  next := fun s seen response =>
    (F.next s (fun i => seen (E i)) response).map fun (s', a) =>
      (s', tapeRoute E a (fun j => (seen j, .stay)))

/-- Lift a configuration with supplied heads and contents on unselected tapes. -/
def bussTapeEmbedConfig (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig F.toMachine) (head : Fin (u + 2) → ℕ)
    (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    HolzerLogtimeConfig (F.embedTapes E).toMachine :=
  ⟨z.state, tapeRoute E z.head head, tapeRoute E z.cells cells⟩

/-- An embedded head and tape are inherited from the original configuration. -/
theorem bussTapeEmbedConfig_image (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig F.toMachine) (head : Fin (u + 2) → ℕ)
    (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) (i : Fin (t + 2)) :
    (bussTapeEmbedConfig F E z head cells).head (E i) = z.head i ∧
    (bussTapeEmbedConfig F E z head cells).cells (E i) = z.cells i :=
  ⟨tapeRoute_image E z.head head i, tapeRoute_image E z.cells cells i⟩

/-- An unselected head and tape retain the supplied values. -/
theorem bussTapeEmbedConfig_outside (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig F.toMachine) (head : Fin (u + 2) → ℕ)
    (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) (j : Fin (u + 2))
    (hj : ¬ ∃ i, E i = j) :
    (bussTapeEmbedConfig F E z head cells).head j = head j ∧
    (bussTapeEmbedConfig F E z head cells).cells j = cells j :=
  ⟨tapeRoute_outside E z.head head j hj, tapeRoute_outside E z.cells cells j hj⟩

private theorem tapeConfig_eq {M : HolzerLogtimeMachine} {z v : HolzerLogtimeConfig M}
    (hs : z.state = v.state) (hh : z.head = v.head) (hc : z.cells = v.cells) : z = v := by
  cases z
  cases v
  cases hs
  cases hh
  cases hc
  rfl

private theorem tapeEmbed_action (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (horacle : E 0 = 0 ∨ ∀ s, F.query s = false)
    (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine)
    (head : Fin (u + 2) → ℕ) (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    holzerLogtimeAction (F.embedTapes E).toMachine w time (bussTapeEmbedConfig F E z head cells) =
      (holzerLogtimeAction F.toMachine w time z).map (fun (s, a) =>
        (s, tapeRoute E a (fun j => (cells j (head j), .stay)))) := by
  let v := bussTapeEmbedConfig F E z head cells
  have hseen : (fun i => v.cells (E i) (v.head (E i))) = fun i => z.cells i (z.head i) := by
    funext i
    change tapeRoute E z.cells cells (E i) (tapeRoute E z.head head (E i)) = z.cells i (z.head i)
    simp only [tapeRoute_image]
  have hresponse :
      (if F.query z.state then some w[holzerLogtimeAddress time (v.cells 0)]? else none) =
        (if F.query z.state then some w[holzerLogtimeAddress time (z.cells 0)]? else none) := by
    rcases horacle with hzero | hno
    · have hc := (bussTapeEmbedConfig_image F E z head cells 0).2
      rw [hzero] at hc
      change v.cells 0 = z.cells 0 at hc
      rw [hc]
    · simp only [hno, Bool.false_eq_true, ite_false]
  change (F.next z.state (fun i => v.cells (E i) (v.head (E i)))
    (if F.query z.state then some w[holzerLogtimeAddress time (v.cells 0)]? else none)).map
      (fun (s, a) => (s, tapeRoute E a (fun j => (v.cells j (v.head j), .stay)))) = _
  rewrite [hseen, hresponse]
  change (holzerLogtimeAction F.toMachine w time z).map _ = _
  apply congrArg (fun f => (holzerLogtimeAction F.toMachine w time z).map f)
  funext instruction
  obtain ⟨s, a⟩ := instruction
  apply congrArg (Prod.mk s)
  funext j
  change tapeRoute E a (fun k => (tapeRoute E z.cells cells k (tapeRoute E z.head head k), .stay)) j =
    tapeRoute E a (fun k => (cells k (head k), .stay)) j
  by_cases hj : ∃ i, E i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [tapeRoute_image]
  · simp only [tapeRoute_outside E _ _ j hj]

private theorem tapeEmbed_write (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig F.toMachine) (head : Fin (u + 2) → ℕ)
    (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) (s : Fin c)
    (a : Fin (t + 2) → Option (Bool ⊕ Fin g) × Move) :
    bussWrite (F.embedTapes E).toMachine s (tapeRoute E a (fun j => (cells j (head j), .stay)))
      (bussTapeEmbedConfig F E z head cells) =
      bussTapeEmbedConfig F E (bussWrite F.toMachine s a z) head cells := by
  refine tapeConfig_eq ?_ ?_ ?_
  · rfl
  · funext j
    change (tapeRoute E a (fun j => (cells j (head j), .stay)) j).2.apply
      (tapeRoute E z.head head j) =
      tapeRoute E (fun i => (a i).2.apply (z.head i)) head j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [tapeRoute_image]
    · simp only [tapeRoute_outside E _ _ j hj, Move.apply]
  · funext j
    change Function.update (tapeRoute E z.cells cells j) (tapeRoute E z.head head j)
      (tapeRoute E a (fun j => (cells j (head j), .stay)) j).1 =
      tapeRoute E (fun i => Function.update (z.cells i) (z.head i) (a i).1) cells j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [tapeRoute_image]
    · simp only [tapeRoute_outside E _ _ j hj, Function.update_eq_self]

private theorem tapeEmbed_step (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (horacle : E 0 = 0 ∨ ∀ s, F.query s = false)
    (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine)
    (head : Fin (u + 2) → ℕ) (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    bussStep (F.embedTapes E).toMachine w time (bussTapeEmbedConfig F E z head cells) =
      (bussStep F.toMachine w time z).map (fun v => bussTapeEmbedConfig F E v head cells) := by
  simp only [bussStep, tapeEmbed_action F E horacle]
  cases holzerLogtimeAction F.toMachine w time z with
  | none => rfl
  | some instruction =>
      obtain ⟨s, a⟩ := instruction
      exact congrArg some (tapeEmbed_write F E z head cells s a)

/-- An oracle-free routine may be placed on any distinct tape numbers.
Querying routines use the same physical address tape. -/
theorem bussTapeEmbed_continue_of_query (F : BussRoutine g t c)
    (E : Fin (t + 2) ↪ Fin (u + 2)) (horacle : E 0 = 0 ∨ ∀ s, F.query s = false)
    (w : List Bool) (offset steps : ℕ)
    (initial : Option (HolzerLogtimeConfig F.toMachine))
    (head : Fin (u + 2) → ℕ) (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    bussContinue (F.embedTapes E).toMachine w offset
        (initial.map (fun z => bussTapeEmbedConfig F E z head cells)) steps =
      (bussContinue F.toMachine w offset initial steps).map
        (fun z => bussTapeEmbedConfig F E z head cells) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simp only [bussContinue, ih]
      cases bussContinue F.toMachine w offset initial steps with
      | none => rfl
      | some z => exact tapeEmbed_step F E horacle w (offset + steps) z head cells

/-- A lifted execution takes the original steps at the same absolute
times and carries the unselected heads and tapes through each step. -/
theorem bussTapeEmbed_continue (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (hzero : E 0 = 0) (w : List Bool) (offset steps : ℕ)
    (initial : Option (HolzerLogtimeConfig F.toMachine))
    (head : Fin (u + 2) → ℕ) (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    bussContinue (F.embedTapes E).toMachine w offset
        (initial.map (fun z => bussTapeEmbedConfig F E z head cells)) steps =
      (bussContinue F.toMachine w offset initial steps).map
        (fun z => bussTapeEmbedConfig F E z head cells) :=
  bussTapeEmbed_continue_of_query F E (Or.inl hzero) w offset steps initial head cells

/-- Restrict an ambient configuration to the selected tapes. -/
def bussTapeProject (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig (F.embedTapes E).toMachine) : HolzerLogtimeConfig F.toMachine :=
  ⟨z.state, fun i => z.head (E i), fun i => z.cells (E i)⟩

private theorem tapeEmbed_project (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig (F.embedTapes E).toMachine) :
    bussTapeEmbedConfig F E (bussTapeProject F E z) z.head z.cells = z := by
  refine tapeConfig_eq ?_ ?_ ?_
  · rfl
  · funext j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      exact tapeRoute_image E (fun i => z.head (E i)) z.head i
    · exact tapeRoute_outside E (fun i => z.head (E i)) z.head j hj
  · funext j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      exact tapeRoute_image E (fun i => z.cells (E i)) z.cells i
    · exact tapeRoute_outside E (fun i => z.cells (E i)) z.cells j hj

/-- An arbitrary ambient initial configuration decomposes into the selected
local tapes and the unchanged remaining tapes. -/
theorem bussTapeEmbed_continue_project (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (hzero : E 0 = 0) (w : List Bool) (offset steps : ℕ)
    (initial : HolzerLogtimeConfig (F.embedTapes E).toMachine) :
    bussContinue (F.embedTapes E).toMachine w offset (some initial) steps =
      (bussContinue F.toMachine w offset (some (bussTapeProject F E initial)) steps).map
        (fun z => bussTapeEmbedConfig F E z initial.head initial.cells) := by
  simpa only [Option.map_some, tapeEmbed_project] using
    bussTapeEmbed_continue F E hzero w offset steps (some (bussTapeProject F E initial))
      initial.head initial.cells

/-- A permitted relocation preserves blocking at the given absolute time. -/
theorem bussTapeEmbed_blocked_of_query (F : BussRoutine g t c)
    (E : Fin (t + 2) ↪ Fin (u + 2)) (horacle : E 0 = 0 ∨ ∀ s, F.query s = false)
    (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine)
    (head : Fin (u + 2) → ℕ) (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    holzerLogtimeAction (F.embedTapes E).toMachine w time (bussTapeEmbedConfig F E z head cells) =
        none ↔ holzerLogtimeAction F.toMachine w time z = none := by
  rw [tapeEmbed_action F E horacle]
  cases holzerLogtimeAction F.toMachine w time z <;> simp

/-- Fixing the oracle tape preserves blocking. -/
theorem bussTapeEmbed_blocked (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (hzero : E 0 = 0) (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine)
    (head : Fin (u + 2) → ℕ) (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    holzerLogtimeAction (F.embedTapes E).toMachine w time (bussTapeEmbedConfig F E z head cells) =
        none ↔ holzerLogtimeAction F.toMachine w time z = none :=
  bussTapeEmbed_blocked_of_query F E (Or.inl hzero) w time z head cells

/-- The original and lifted configurations have the same acceptance bit. -/
theorem bussTapeEmbed_accept (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (z : HolzerLogtimeConfig F.toMachine) (head : Fin (u + 2) → ℕ)
    (cells : Fin (u + 2) → ℕ → Option (Bool ⊕ Fin g)) :
    (F.embedTapes E).accept (bussTapeEmbedConfig F E z head cells).state = F.accept z.state :=
  rfl

private theorem tapeEmbed_initial (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (hone : E 1 = 1) (address : List Bool) (candidate : Option Bool) :
    holzerLogtimeInitial (F.embedTapes E).toMachine address candidate =
      bussTapeEmbedConfig F E (holzerLogtimeInitial F.toMachine address candidate)
        (fun _ => 0) (fun _ _ => none) := by
  refine tapeConfig_eq ?_ ?_ ?_
  · rfl
  · funext j
    change 0 = tapeRoute E (fun _ => 0) (fun _ => 0) j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [tapeRoute_image]
    · simp only [tapeRoute_outside E _ _ j hj]
  · funext j p
    change (if j.val = 1 then address[p]?.map Sum.inl else none) =
      tapeRoute (α := ℕ → Option (Bool ⊕ Fin g)) E
        (fun i q => if i.val = 1 then address[q]?.map Sum.inl else none)
        (fun _ _ => none) j p
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      have hindex : (E i).val = 1 ↔ i.val = 1 := by
        constructor
        · intro h
          have hz : E i = 1 := Fin.ext h
          exact congrArg Fin.val (E.injective (hz.trans hone.symm))
        · intro h
          have hz : i = 1 := Fin.ext h
          rw [hz, hone, Fin.val_one]
      simp only [tapeRoute_image, hindex]
    · have hindex : j.val ≠ 1 := by
        intro h
        have hz : j = 1 := Fin.ext h
        exact hj ⟨1, hone.trans hz.symm⟩
      simp only [tapeRoute_outside E _ _ j hj, ite_eq_right hindex]

/-- Fixing the query and supplied-address tapes preserves the complete
run from the standard input configuration. -/
theorem bussTapeEmbed_run (F : BussRoutine g t c) (E : Fin (t + 2) ↪ Fin (u + 2))
    (hzero : E 0 = 0) (hone : E 1 = 1) (w address : List Bool)
    (candidate : Option Bool) (time : ℕ) :
    holzerLogtimeRun (F.embedTapes E).toMachine w address candidate time =
      (holzerLogtimeRun F.toMachine w address candidate time).map (fun z =>
        bussTapeEmbedConfig F E z (fun _ => 0) (fun _ _ => none)) := by
  induction time with
  | zero => exact congrArg some (tapeEmbed_initial F E hone address candidate)
  | succ time ih =>
      simp only [bussRun_succ, ih]
      cases holzerLogtimeRun F.toMachine w address candidate time with
      | none => rfl
      | some z => exact tapeEmbed_step F E (Or.inl hzero) w time z (fun _ => 0) (fun _ _ => none)


end

end Agafonov.Closing.Holzer2
