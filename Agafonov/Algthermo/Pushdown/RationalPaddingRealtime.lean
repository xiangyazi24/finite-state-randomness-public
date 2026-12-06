module
public import Agafonov.Algthermo.Pushdown.RationalPaddingIndex
public import Agafonov.Algthermo.Pushdown.RationalPaddingLiftGambler
public import Agafonov.Algthermo.PushdownDimension
public import Agafonov.Algthermo.StorageMassBounds
@[expose] public section

/-! # Real-time pushdown traces under periodic padding

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov
open scoped BigOperators Classical

noncomputable section

variable (G : PushdownGambler) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)

/-- Preserve every stack cell and pair the source state with an input phase. -/
def padConfig (c : G.toPushdown.Config) (i : Fin q) :
    (liftPadGambler G p q hp hq).toPushdown.Config :=
  ⟨paddingStateCode G q (c.state,i), c.top,c.tail⟩

/-- The phase at a physical input index. -/
def padPhase (q : ℕ) (hq : 0 < q) (n : ℕ) : Fin q :=
  ⟨n % q, Nat.mod_lt _ hq⟩

theorem padPhase_succ (n : ℕ) :
    paddingPhaseNext hq (padPhase q hq n) = padPhase q hq (n+1) := by
  apply Fin.ext
  change (n % q + 1) % q = (n + 1) % q
  rw [Nat.mod_add_mod]

/-- With a real-time source, the entire lifted table is real-time. -/
theorem liftPad_noSilent
    (hs : ∀ c, G.toPushdown.control.silent c = false) :
    ∀ c, (liftPadGambler G p q hp hq).toPushdown.control.silent c = false := by
  intro c
  let i := (paddingStateCode G q).symm c.state
  have hz : paddingStateCode G q i = c.state := Equiv.apply_symm_apply _ _
  change ((liftPadGambler G p q hp hq).table c.state c.top none).isSome = false
  rw [← hz]
  by_cases hi : i.2.val < p
  · have H := congrArg Option.isSome
      (liftPadGambler_table_kept G p q hp hq i.1 i.2 hi c.top none)
    refine H.trans ?_
    have hsrc := hs ⟨i.1,c.top,c.tail⟩
    change (G.table i.1 c.top none).isSome = false at hsrc
    cases ht : G.table i.1 c.top none with
    | none => rfl
    | some v => simp [ht] at hsrc
  · exact congrArg Option.isSome
      (liftPadGambler_table_filler G p q hp hq i.1 i.2 (Nat.le_of_not_gt hi) c.top none)

/-- A successful table lookup determines the entire stack replacement. -/
private theorem paddingAdvance_of_table (M : Pushdown) (c : M.Config)
    (b : Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (z,l)) :
    M.control.advance c (some b) =
      (match l ++ c.tail with
       | [] => none
       | a :: u => some (StackConfig.mk z a u)) := by
  exact congrArg
    (fun entry : Option (Fin M.states × List (Fin M.symbols)) => do
      let (q', replacement) ← entry
      match replacement ++ c.tail with
      | [] => none
      | a :: u => some (StackConfig.mk q' a u)) ht

private theorem paddingAdvance_of_cons (M : Pushdown) (c : M.Config)
    (b : Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (a : Fin M.symbols) (u : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (z,l))
    (hstack : l ++ c.tail = a :: u) :
    M.control.advance c (some b) = some ⟨z,a,u⟩ := by
  rw [paddingAdvance_of_table M c b z l ht]
  simp only [hstack]

/-- A source read at a retained phase lifts with the same stack replacement. -/
theorem liftPad_read_kept (c d : G.toPushdown.Config)
    (i : Fin q) (hi : i.val < p) (b : Bit)
    (ha : G.toPushdown.control.advance c (some b) = some d) :
    (liftPadGambler G p q hp hq).toPushdown.control.advance (padConfig G p q hp hq c i) (some b) =
      some (padConfig G p q hp hq d (paddingPhaseNext hq i)) := by
  let H := liftPadGambler G p q hp hq
  cases ht : G.table c.state c.top (some b) with
  | none => simp [Pushdown.control, ht] at ha
  | some zl =>
    obtain ⟨z,l⟩ := zl
    have htH : H.table (padConfig G p q hp hq c i).state c.top (some b) =
        some (paddingStateCode G q (z,paddingPhaseNext hq i), l) := by
      change H.table (paddingStateCode G q (c.state,i)) c.top (some b) = _
      rw [liftPadGambler_table_kept G p q hp hq c.state i hi,ht]
      rfl
    cases he : l ++ c.tail with
    | nil => simp [Pushdown.control, ht, he] at ha
    | cons a u =>
      have hD : (⟨z,a,u⟩ : G.toPushdown.Config) = d := by
        simpa [Pushdown.control, ht, he] using ha
      subst d
      have hstack : @List.append (Fin H.symbols) l (padConfig G p q hp hq c i).tail =
          a :: u := he
      exact paddingAdvance_of_cons H.toPushdown (padConfig G p q hp hq c i)
        b (paddingStateCode G q (z,paddingPhaseNext hq i)) l a u htH hstack

/-- A filler read preserves the source state and the entire stack. -/
theorem liftPad_read_filler (c : G.toPushdown.Config)
    (i : Fin q) (hi : p ≤ i.val) (b : Bit) :
    (liftPadGambler G p q hp hq).toPushdown.control.advance (padConfig G p q hp hq c i) (some b) =
      some (padConfig G p q hp hq c (paddingPhaseNext hq i)) := by
  let H := liftPadGambler G p q hp hq
  have htH : H.table (padConfig G p q hp hq c i).state c.top (some b) =
      some (paddingStateCode G q (c.state,paddingPhaseNext hq i), [c.top]) := by
    change H.table (paddingStateCode G q (c.state,i)) c.top (some b) = _
    rw [liftPadGambler_table_filler G p q hp hq c.state i hi]
    rfl
  exact paddingAdvance_of_table H.toPushdown (padConfig G p q hp hq c i) b
    (paddingStateCode G q (c.state,paddingPhaseNext hq i)) [c.top] htH

/-- Both timing classes admit a lifted real-time gambler starting from a
single stack cell, with uniform silent bound zero on arbitrary finite words. -/
theorem liftPad_inClass_realtime
    (hs : ∀ c, G.toPushdown.control.silent c = false)
    (hstart : G.start.tail = []) (bounded : Bool) :
    (liftPadGambler G p q hp hq).InClass G.timing bounded := by
  have hsH := liftPad_noSilent G p q hp hq hs
  have htail : (liftPadGambler G p q hp hq).start.tail = [] := hstart
  unfold PushdownGambler.InClass
  refine ⟨rfl, ?_, ?_⟩
  · split
    · exact htail
    · refine ⟨hsH (liftPadGambler G p q hp hq).start, (liftPadGambler G p q hp hq).start.state,(liftPadGambler G p q hp hq).start.top,0,?_⟩
      change some (⟨(liftPadGambler G p q hp hq).start.state,(liftPadGambler G p q hp hq).start.top,[]⟩,0) = some ((liftPadGambler G p q hp hq).start,0)
      cases hC : (liftPadGambler G p q hp hq).start
      simp_all
  · intro _
    refine ⟨0, ?_⟩
    intro w t n c d r hc hd
    have h := Control.trace_rank_eq_time_of_noSilent (liftPadGambler G p q hp hq).toPushdown.control hsH w t c r hc
    have h' := Control.trace_rank_eq_time_of_noSilent (liftPadGambler G p q hp hq).toPushdown.control hsH w (t+n) d r hd
    omega

private theorem rank_mono (hq' : 0 < q) (hpq : p ≤ q) : Monotone (retainedRank p q) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [retainedRank_succ hpq hq']
  exact Nat.le_add_right _ _

private theorem tape_get (x : Tape) (n i : ℕ) (hi : i < n) :
    (prefixList x n)[i]? = some (x i) := by
  have h : i < (prefixList x n).length := by simpa using hi
  rw [List.getElem?_eq_getElem h]
  simp [prefixList]

/-- A lifted real-time run has the source configuration at the retained
rank and the phase at the physical rank. -/
theorem liftPad_trace_realtime (hpq : p ≤ q)
    (hs : ∀ c, G.toPushdown.control.silent c = false)
    (x : Tape) (N : ℕ) (c : ℕ → G.toPushdown.Config)
    (hc : ∀ r ≤ retainedRank p q N, G.toPushdown.control.trace
      (prefixList x (retainedRank p q N)) r = some (c r,r)) :
    ∀ n ≤ N, (liftPadGambler G p q hp hq).toPushdown.control.trace
      (prefixList (periodicPad p q 0 x) N) n =
        some (padConfig G p q hp hq (c (retainedRank p q n)) (padPhase q hq n),n) := by
  let w := prefixList x (retainedRank p q N)
  let v := prefixList (periodicPad p q 0 x) N
  have hsH := liftPad_noSilent G p q hp hq hs
  intro n
  induction n with
  | zero =>
    intro _
    have h0 := hc 0 (Nat.zero_le _)
    have hC : G.start = c 0 := by simpa [Control.trace,Pushdown.control] using h0
    have h0r : retainedRank p q 0 = 0 := by simp [retainedRank]
    have h0p : padPhase q hq 0 = ⟨0,hq⟩ := by apply Fin.ext; simp [padPhase]
    rw [h0r,h0p,← hC]
    rfl
  | succ n ih =>
    intro hn
    have hle : n ≤ N := by omega
    have hlt : n < N := by omega
    have hv := tape_get (periodicPad p q 0 x) N n hlt
    have hprev := ih hle
    have hr := retainedRank_succ hpq hq n
    have hphase := padPhase_succ q hq n
    let i := padPhase q hq n
    let r := retainedRank p q n
    change retainedRank p q (n+1) = r + if i.val < p then 1 else 0 at hr
    have hR := rank_mono p q hq hpq hn
    have hRprev := rank_mono p q hq hpq hle
    change (liftPadGambler G p q hp hq).toPushdown.control.trace v (n+1) = _
    change (liftPadGambler G p q hp hq).toPushdown.control.trace v n = some (padConfig G p q hp hq (c r) i,n) at hprev
    change v[n]? = some (periodicPad p q 0 x n) at hv
    by_cases hi : i.val < p
    · rw [ite_eq_left hi] at hr
      have hrr : r+1 ≤ retainedRank p q N := by rw [← hr]; exact hR
      have hw := tape_get x (retainedRank p q N) r (by omega)
      have ha : G.toPushdown.control.advance (c r) (some (x r)) = some (c (r+1)) := by
        have hu := hc r hRprev
        have hu' := hc (r+1) hrr
        change G.toPushdown.control.trace w r = some (c r,r) at hu
        change G.toPushdown.control.trace w (r+1) = some (c (r+1),r+1) at hu'
        change w[r]? = some (x r) at hw
        rcases Control.trace_adjacent_cases G.toPushdown.control w r (c r) (c (r+1)) r (r+1) hu hu' with hh | hh
        · have hfalse := hh.1
          rw [hs] at hfalse
          cases hfalse
        · obtain ⟨_,b,hb,hab,_⟩ := hh
          rw [hw] at hb
          cases hb
          exact hab
      have hstep := liftPad_read_kept G p q hp hq (c r) (c (r+1)) i hi (x r) ha
      have hbit : periodicPad p q 0 x n = x r := ite_eq_left hi
      rw [Control.trace,hprev]
      simp [hsH,hv,hbit,hstep,hr,← hphase,i]
    · rw [ite_eq_right hi, Nat.add_zero] at hr
      have hstep := liftPad_read_filler G p q hp hq (c r) i (Nat.le_of_not_gt hi)
        (periodicPad p q 0 x n)
      rw [Control.trace,hprev]
      simp [hsH,hv,hstep,hr,← hphase,i]

/-- In a real-time machine a trace at read rank n supplies the snapshot
at that rank under either convention. -/
theorem realtime_snapshot_of_trace {C : Type} (M : Control C) (τ : Timing)
    (hs : ∀ c, M.silent c = false) (w : Word) (n : ℕ) (c : C)
    (ht : M.trace w n = some (c,n)) :
    M.snapshot τ w n = some c := by
  apply M.snapshot_eq_first_candidate τ w n n c ht (fun _ => hs c)
  intro t ht'
  obtain ⟨d,hd,_⟩ := ht'
  exact (Control.trace_rank_eq_time_of_noSilent M hs w t d n hd).le

end

end Agafonov.Algthermo.Pushdown
