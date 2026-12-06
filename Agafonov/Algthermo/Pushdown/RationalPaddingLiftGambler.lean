module
public import Agafonov.Algthermo.StorageRun
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# Pushdown control for periodic padding

The phase clock advances on reads only. A padding read preserves the
underlying stack and state, and no silent move is permitted during padding.

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov

open scoped BigOperators Classical

noncomputable section

/-- The finite state encoding pairs a source state with a physical
read phase. -/
def paddingStateCode (G : PushdownGambler) (q : ℕ) :
    (Fin G.states × Fin q) ≃ Fin (Fintype.card (Fin G.states × Fin q)) :=
  Fintype.equivFin _

/-- Increment modulo the physical block length. -/
def paddingPhaseNext {q : ℕ} (hq : 0 < q) (i : Fin q) : Fin q :=
  ⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩

/-- A filler zero has unit probability. -/
def zeroPaddingWager : Wager where
  weight a := if a = 0 then 1 else 0
  nonneg a := by split <;> norm_num
  total := by rw [Fin.sum_univ_two]; norm_num

/-- Source silence is kept only at retained phases. Padding always
takes an ordinary read, including a wrong filler symbol. -/
def paddingTable (G : PushdownGambler) (p q : ℕ) (hq : 0 < q)
    (z : Fin G.states × Fin q) (a : Fin G.symbols) (b : Option Bit) :
    Option (Fin (Fintype.card (Fin G.states × Fin q)) × List (Fin G.symbols)) :=
  if z.2.val < p then
    (G.table z.1 a b).map fun v =>
      (paddingStateCode G q (v.1, if b.isSome then paddingPhaseNext hq z.2 else z.2), v.2)
  else
    b.map fun _ => (paddingStateCode G q (z.1, paddingPhaseNext hq z.2), [a])

/-- Insert the padding phases into an arbitrary timed pushdown gambler. -/
def liftPadGambler (G : PushdownGambler) (p q : ℕ) (hp : 0 < p)
    (hq : 0 < q) : PushdownGambler where
  states := Fintype.card (Fin G.states × Fin q)
  symbols := G.symbols
  start := ⟨paddingStateCode G q (G.start.state, ⟨0, hq⟩), G.start.top, G.start.tail⟩
  table z a b := paddingTable G p q hq ((paddingStateCode G q).symm z) a b
  exclusive := by
    intro z a ha b
    let i := (paddingStateCode G q).symm z
    change (paddingTable G p q hq i a none).isSome = true at ha
    change paddingTable G p q hq i a (some b) = none
    by_cases h : i.2.val < p
    · have hs : (G.table i.1 a none).isSome = true := by
        simpa [paddingTable, h] using ha
      simp [paddingTable, h, G.exclusive i.1 a hs b]
    · simp [paddingTable, h] at ha
  timing := G.timing
  start_late := by
    intro ht
    have hs := G.start_late ht
    change (G.table G.start.state G.start.top none).isSome = false at hs
    change (paddingTable G p q hq ((paddingStateCode G q).symm
      (paddingStateCode G q (G.start.state, ⟨0, hq⟩))) G.start.top none).isSome = false
    simpa [paddingTable, hp] using hs
  bet z a :=
    let i := (paddingStateCode G q).symm z
    if i.2.val < p then G.bet i.1 a else zeroPaddingWager

/-- At a kept phase the lifted table reproduces the source replacement;
only a reading entry changes the phase. -/
theorem liftPadGambler_table_kept (G : PushdownGambler) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (z : Fin G.states) (i : Fin q) (hi : i.val < p)
    (a : Fin G.symbols) (e : Option Bit) :
    (liftPadGambler G p q hp hq).table (paddingStateCode G q (z,i)) a e =
      (G.table z a e).map (fun v =>
        (paddingStateCode G q (v.1, if e.isSome then paddingPhaseNext hq i else i), v.2)) := by
  change paddingTable G p q hq ((paddingStateCode G q).symm (paddingStateCode G q (z,i))) a e = _
  rw [Equiv.symm_apply_apply]
  simp [paddingTable, hi]

/-- A padding phase disables silence and provides a top-preserving
replacement on either reading symbol. -/
theorem liftPadGambler_table_filler (G : PushdownGambler) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (z : Fin G.states) (i : Fin q) (hi : p ≤ i.val)
    (a : Fin G.symbols) (e : Option Bit) :
    (liftPadGambler G p q hp hq).table (paddingStateCode G q (z,i)) a e =
      e.map (fun _ => (paddingStateCode G q (z,paddingPhaseNext hq i), [a])) := by
  change paddingTable G p q hq ((paddingStateCode G q).symm (paddingStateCode G q (z,i))) a e = _
  rw [Equiv.symm_apply_apply]
  simp [paddingTable, Nat.not_lt.mpr hi]

/-- Pads have their fixed filler wager; retained phases use the
underlying source wager at its current state and top. -/
theorem liftPadGambler_bet (G : PushdownGambler) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (z : Fin G.states) (i : Fin q)
    (a : Fin G.symbols) :
    (liftPadGambler G p q hp hq).bet (paddingStateCode G q (z,i)) a =
      if i.val < p then G.bet z a else zeroPaddingWager := by
  change (if ((paddingStateCode G q).symm (paddingStateCode G q (z,i))).2.val < p then
    G.bet ((paddingStateCode G q).symm (paddingStateCode G q (z,i))).1 a else zeroPaddingWager) = _
  rw [Equiv.symm_apply_apply]

end

end Agafonov.Algthermo.Pushdown
