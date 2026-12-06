module
public import Agafonov.Algthermo.StorageGibbs.StackReplay
@[expose] public section

/-!
# Capture clocks in the two-stack predictor

The two-stack construction of Theorem 7.6 of the half-barrier paper
uses each final forward pass to double the capture clock for the
next stage.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- The clock contains n body positions and two terminal tags. -/
def stackClock (n : ℕ) : List ReplayCell :=
  List.replicate n (stackClockCell .body) ++ [stackClockCell .penultimate, stackClockCell .last]

private theorem stackCapture_score (side : Bool) (u : Word) (a b : Bit) (dst : List ReplayCell) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side .capture (stackClock u.length) dst) (u ++ [a,b])
      (stackPassConfig (!side) (.backward .seek)
        ((markReplay dst.head?.isNone (replayCells [] u a b)).reverse ++ dst) []) (u.length+2) := by
  induction u generalizing dst with
  | nil =>
      let c : ReplayCell := ((a,.penultimate,false),dst.head?.isNone)
      let d : ReplayCell := ((b,.last,false),false)
      have ha := stackScore_continue side (p := .capture) (p' := .capture)
        (src := [stackClockCell .penultimate, stackClockCell .last]) (dst := dst)
        (b := a) (added := [c]) (k := 1) rfl (by norm_num [stackPassWager, storageFairWager])
      have hb := stackScore_exchange side (p := .capture) (p' := .backward .seek)
        (src := [stackClockCell .last]) (dst := c :: dst) (b := b) (added := [d])
        (k := 1) rfl (by norm_num [stackPassWager, storageFairWager])
      simpa [c,d,stackClock,replayCells,markReplay] using ha.append hb
  | cons z u ih =>
      let c : ReplayCell := ((z,.body,false),dst.head?.isNone)
      have hz := stackScore_continue side (p := .capture) (p' := .capture)
        (src := stackClockCell .body :: stackClock u.length) (dst := dst)
        (b := z) (added := [c]) (k := 1) rfl (by norm_num [stackPassWager, storageFairWager])
      have hh := hz.append (ih (c::dst))
      have he : (c::dst).head?.isNone = false := rfl
      simp only [he, markReplay_false] at hh
      have hn : 1+(u.length+2) = (z::u).length+2 := by simp only [List.length_cons]; omega
      rw [hn] at hh
      simpa [c, stackClock, replayCells, markReplay, List.replicate_succ, List.reverse_cons,
        List.map_reverse, List.append_assoc] using hh

private theorem stackDoubleRest (side : Bool) (v : List ReplayCell) (z : ReplayCell)
    (hLast : z.1.2.1 = .last) (hBody : ∀ c ∈ v, c.1.2.1 ≠ .last) (dst : List ReplayCell)
    (hne : dst ≠ []) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.forward .doubleClock) (v ++ [z]) dst)
      (v.map (fun c => c.1.1) ++ [z.1.1])
      (stackPassConfig (!side) .capture
        (List.replicate (2*(v.length+1)) (stackClockCell .body) ++ dst) []) 0 := by
  have hDst (l : List ReplayCell) (hl : l ≠ []) : l.head?.isNone = false := by
    cases l <;> simp_all
  let p := ReplayPhase.forward QueueMode.doubleClock
  let pair := [stackClockCell .body, stackClockCell .body]
  induction v generalizing dst with
  | nil =>
      simpa [pair] using stackScore_exchange side (p := p) (p' := .capture)
        (src := [z]) (dst := dst) (b := z.1.1) (added := pair) (k := 0)
        (by simp [p, stackPassStep, hDst dst hne, hLast, pair])
        (by simp [p, stackPassWager, certainWager])
  | cons a v ih =>
      have ha := stackScore_continue side (p := p) (p' := p)
        (src := a :: v ++ [z]) (dst := dst) (b := a.1.1) (added := pair) (k := 0)
        (by simp [p, stackPassStep, hDst dst hne, hBody a (by simp), pair])
        (by simp [p, stackPassWager, certainWager])
      have he : List.replicate (2*(v.length+1)) (stackClockCell .body) ++ pair =
          List.replicate (2*(v.length+1+1)) (stackClockCell .body) := by
        rw [show 2*(v.length+1+1) = 2*(v.length+1)+2 by omega, List.replicate_add]
        rfl
      have hre := ha.append (ih (fun c hc => hBody c (by simp [hc]))
        (pair ++ dst) (by simp [pair]))
      simp only [List.cons_append, List.map_cons, List.length_cons, List.nil_append,
        Nat.zero_add, ← List.append_assoc] at hre ⊢
      simpa only [he] using hre

private theorem stackDoubleForward (side : Bool) (l : List QueueCell) (a b : QueueCell)
    (hA : a.2.1 ≠ .last) (hB : b.2.1 = .last) (hL : ∀ c ∈ l, c.2.1 ≠ .last) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.forward .doubleClock) (markReplay true (a :: l ++ [b])) [])
      ((a :: l ++ [b]).map Prod.fst)
      (stackPassConfig (!side) .capture (stackClock (2*(l.length+1))) []) 0 := by
  let p := ReplayPhase.forward QueueMode.doubleClock
  have ha := stackScore_continue side (p := p) (p' := p)
    (src := (a,true) :: (l.map (·, false) ++ [(b,false)])) (dst := [])
    (b := a.1) (k := 0) (added := [stackClockCell .penultimate, stackClockCell .last])
    (by simp [p, stackPassStep, hA]) (by simp [p, stackPassWager, certainWager])
  have hh (c : ReplayCell) (hc : c ∈ l.map (·, false)) : c.1.2.1 ≠ .last := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hL d hd
  have hb := stackDoubleRest side (l.map (·, false)) (b,false) hB hh
    [stackClockCell .penultimate, stackClockCell .last] (by simp)
  simpa [stackClock, markReplay, List.map_append, List.map_map, Function.comp_def] using ha.append hb

private theorem stackDoublePair (side : Bool) (u : Word) (a b : Bit) :
    let y := u ++ [a,b]
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.backward .doubleClock)
        (backwardCells (u.map (·,.body,true) ++ [(a,.penultimate,true),(b,.last,false)])) [])
      (y.reverse ++ y)
      (stackPassConfig side .capture (stackClock (2*u.length+2)) []) 0 := by
  let v : List QueueCell := u.map (·,.body,true) ++ [(a,.penultimate,true),(b,.last,false)]
  have h1 := stackBackward_replay side .doubleClock (l := v) (by simp [v])
  have hv : v.map Prod.fst = u ++ [a,b] := by simp [v, List.map_map, Function.comp_def]
  have h2 : ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig (!side) (.forward .doubleClock) (markReplay true v) [])
      (v.map Prod.fst) (stackPassConfig side .capture (stackClock (2*u.length+2)) []) 0 := by
    cases u with
    | nil =>
        simpa [v] using stackDoubleForward (!side) [] (a,.penultimate,true)
          (b,.last,false) (show PassTag.penultimate ≠ .last by decide) rfl (by simp)
    | cons x u =>
        have hf : ∀ c ∈ u.map (fun a => (a,PassTag.body,true)) ++ [(a,.penultimate,true)],
            c.2.1 ≠ PassTag.last := by
          intro c hc
          rw [List.mem_append, List.mem_singleton] at hc
          rcases hc with h | rfl
          · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
            exact (show PassTag.body ≠ .last by decide)
          · exact (show PassTag.penultimate ≠ .last by decide)
        let l : List QueueCell := u.map (·,.body,true) ++ [(a,.penultimate,true)]
        have hword : ((x,.body,true) :: l ++ [(b,.last,false)]) = v := by
          simp [l, v, List.append_assoc]
        have hlength : l.length = u.length+1 := by simp [l]
        have hclock : 2*(l.length+1) = 2*(x::u).length+2 := by
          have : (x::u).length = u.length+1 := rfl
          omega
        have hre := stackDoubleForward (!side) l (x,.body,true) (b,.last,false)
          (show PassTag.body ≠ .last by decide) rfl hf
        rw [hword, hclock] at hre
        simpa only [Bool.not_not] using hre
  have H := h1.append h2
  simp only [hv, Nat.zero_add] at H
  exact H

private theorem stackReplayAll (side : Bool) (u v : Word) (a b : Bit) :
    let y := u ++ v ++ [a,b]
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.backward .seek) (backwardCells (replayCells u v a b)) [])
      (List.replicate (v.length+2) (y.reverse ++ y)).flatten
      (stackPassConfig side .capture (stackClock (2*(u++v).length+2)) []) 0 := by
  induction v generalizing u with
  | nil =>
      simpa [List.replicate_succ] using
        (stackReplay_penultimate side u a b).append (stackDoublePair side u a b)
  | cons x v ih =>
      have he : (u++[x])++v = u ++ x::v := by simp
      have hre := (stackReplay_body side u v x a b).append (ih (u++[x]))
      simpa [he, List.replicate_succ, List.length_cons, List.append_assoc] using hre

/-- After a capture clock and its complete replay pairs, the other
stack holds the doubled clock. -/
theorem stackStage_score (side : Bool) (u : Word) (a b : Bit) :
    let y := u ++ [a,b]
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side .capture (stackClock u.length) [])
      (y ++ (List.replicate y.length (y.reverse ++ y)).flatten)
      (stackPassConfig (!side) .capture (stackClock (2*u.length+2)) []) y.length := by
  have h1 := stackCapture_score side u a b []
  have h2 := stackReplayAll (!side) [] u a b
  simp only [List.head?_nil, Option.isNone_none, List.append_nil] at h1
  simpa [List.length_append] using h1.append h2

/-- The initial empty stacks use two reads in finite control instead
of a preloaded capture clock. -/
theorem stackSeed_score (a b : Bit) :
    let y : Word := [a,b]
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      transferStackGambler.control.initial
      (y ++ (List.replicate y.length (y.reverse ++ y)).flatten)
      (stackPassConfig true .capture (stackClock 2) []) 2 := by
  let c : ReplayCell := ((a,.penultimate,false),true)
  let d : ReplayCell := ((b,.last,false),false)
  have ha := stackScore_continue false (p := .seedFirst) (p' := .seedLast)
    (src := []) (dst := []) (b := a) (added := [c]) (k := 1)
    rfl (by norm_num [stackPassWager, storageFairWager])
  have hb := stackScore_exchange false (p := .seedLast) (p' := .backward .seek)
    (src := []) (dst := [c]) (b := b) (added := [d]) (k := 1)
    rfl (by norm_num [stackPassWager, storageFairWager])
  have hr := stackReplayAll true [] [] a b
  change ReadScore _ _ (stackPassConfig false .seedFirst [] []) _ _ _
  simpa [c, d, replayCells, markReplay] using (ha.append hb).append hr

end

end Agafonov.Algthermo.StorageGibbs
