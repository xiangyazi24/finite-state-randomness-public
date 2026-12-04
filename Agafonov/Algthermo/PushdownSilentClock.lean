import Agafonov.Algthermo.FiniteTurnControl
import Agafonov.Algthermo.PushdownSlices

/-! Silent closures spend a bounded amount of time per exposed cell.
A stack-height potential pays for the cells exposed by popping. -/

namespace Agafonov.Algthermo.Storage

open scoped Classical

noncomputable section

/-- Restart a control at the specified configuration, retaining its transitions. -/
def Control.silentRestart {C : Type} (M : Control C) (c : C) : Control C :=
  { M with initial := c }

private theorem Control.emptyTrace_rank {C : Type} (M : Control C)
    {t r : ℕ} {c : C} (h : M.trace [] t = some (c,r)) : r = 0 := by
  induction t generalizing r c with
  | zero =>
    have e := congrArg (Option.map Prod.snd) h
    simpa [Control.trace] using e.symm
  | succ t ih =>
    obtain ⟨d,u,hu⟩ := M.trace_exists_before [] (Nat.le_succ t) h
    rcases M.trace_adjacent_cases [] t d c u r hu h with H | H
    · exact H.2.2.trans (ih hu)
    · obtain ⟨_,b,hb,_,_⟩ := H
      simp at hb

private theorem Control.silent_segment {C : Type} (M : Control C) (w : Word)
    {s d r : ℕ} {c f : C}
    (h₀ : M.trace w s = some (c,r)) (h₁ : M.trace w (s+d) = some (f,r)) :
    (M.silentRestart c).trace [] d = some (f,0) := by
  induction d generalizing f with
  | zero =>
    have e := congrArg (Option.map Prod.fst) (h₀.symm.trans (by simpa using h₁))
    have ef : c = f := by simpa using e
    subst f
    rfl
  | succ d ih =>
    obtain ⟨g,u,hg⟩ := M.trace_exists_before w
      (show s+d ≤ s+(d+1) by omega) h₁
    have hlo := M.trace_rank_order w (show s ≤ s+d by omega) h₀ hg
    have hhi := M.trace_rank_order w (show s+d ≤ s+(d+1) by omega) hg h₁
    have hu : u = r := Nat.le_antisymm hhi hlo
    subst u
    have hrun := ih hg
    have hx : M.trace w (s+d+1) = some (f,r) := by
      simpa only [Nat.add_assoc] using h₁
    rcases M.trace_adjacent_cases w (s+d) g f r r hg hx with H | H
    · have hs : (M.silentRestart c).silent g = true := H.1
      have ha : (M.silentRestart c).advance g none = some f := H.2.1
      simp [Control.trace, hrun, hs, ha]
    · omega

private def withBase (M : Pushdown) (c : M.Config)
    (base : List (Fin M.symbols)) : M.Config := ⟨c.state,c.top,c.tail ++ base⟩

private theorem advance_withBase (M : Pushdown) (c f : M.Config)
    (base : List (Fin M.symbols)) (e : Option Bit)
    (h : M.control.advance c e = some f) :
    M.control.advance (withBase M c base) e = some (withBase M f base) := by
  cases ht : M.table c.state c.top e with
  | none => simp [Pushdown.control, ht] at h
  | some out =>
    obtain ⟨q,l⟩ := out
    cases hl : l ++ c.tail with
    | nil => simp [Pushdown.control, ht, hl] at h
    | cons a as =>
      have hf : (⟨q,a,as⟩ : M.Config) = f := by
        simpa [Pushdown.control, ht, hl] using h
      subst f
      simp [Pushdown.control, withBase, ht, ← List.append_assoc, hl]

private theorem local_to_global (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols)
    (base : List (Fin M.symbols)) {t : ℕ} {f : M.Config}
    (h : (localControl M q a).trace [] t = some (f,0)) :
    (M.control.silentRestart ⟨q,a,base⟩).trace [] t = some (withBase M f base,0) := by
  induction t generalizing f with
  | zero =>
    have hf : (⟨q,a,[]⟩ : M.Config) = f := by
      simpa [Control.trace, localControl] using h
    subst f
    rfl
  | succ t ih =>
    obtain ⟨c,r,hc⟩ := (localControl M q a).trace_exists_before [] (Nat.le_succ t) h
    have hr := (localControl M q a).emptyTrace_rank hc
    subst r
    have hs := ih hc
    rcases (localControl M q a).trace_adjacent_cases [] t c f 0 0 hc h with H | H
    · have hsilent : (M.control.silentRestart ⟨q,a,base⟩).silent (withBase M c base) = true := H.1
      have hstep : (M.control.silentRestart ⟨q,a,base⟩).advance (withBase M c base) none =
          some (withBase M f base) := advance_withBase M c f base none H.2.1
      simp [Control.trace, hs, hsilent, hstep]
    · omega

private theorem pop_exposes_base (M : Pushdown) (c f : M.Config)
    (base : List (Fin M.symbols)) (hs : M.control.silent c = true)
    (hf : M.control.advance c none = none)
    (h : M.control.advance (withBase M c base) none = some f) :
    f.tail.length + 1 = base.length := by
  cases ht : M.table c.state c.top none with
  | none => simp [Pushdown.control, ht] at hs
  | some out =>
    obtain ⟨q,l⟩ := out
    cases hl : l ++ c.tail with
    | nil =>
      cases base with
      | nil => simp [Pushdown.control, withBase, ht, hl] at h
      | cons a as =>
        have he : (⟨q,a,as⟩ : M.Config) = f := by
          simpa [Pushdown.control, withBase, ht, ← List.append_assoc, hl] using h
        simp [← he]
    | cons a as =>
      simp [Pushdown.control, ht, hl] at hf


/-- The total number of cells, including the separately stored top. -/
def pushdownClockHeight (M : Pushdown) (c : M.Config) : ℕ := c.tail.length + 1

/-- In a finite silent closure a one-cell computation either terminates
at the final stable configuration, or first pops and exposes a lower cell. -/
private theorem closure_split (M : Pushdown) (c f : M.Config) (t : ℕ)
    (ht : (M.control.silentRestart c).trace [] t = some (f,0))
    (hf : M.control.silent f = false) :
    (t ≤ localTimeBound M ∧ pushdownClockHeight M f ≤ pushdownClockHeight M c + localHeightBound M) ∨
    ∃ d : ℕ, ∃ g : M.Config, d ≤ t ∧ d ≤ localTimeBound M + 1 ∧
      pushdownClockHeight M g + 1 = pushdownClockHeight M c ∧
      (M.control.silentRestart g).trace [] (t-d) = some (f,0) := by
  let R := localControl M c.state c.top
  let S := M.control.silentRestart c
  change S.trace [] t = some (f,0) at ht
  have transfer {j e} (h : R.trace [] j = some (e,0)) :
      S.trace [] j = some (withBase M e c.tail,0) := by
    have ec : (⟨c.state,c.top,c.tail⟩ : M.Config) = c := by cases c; rfl
    simpa only [S, ec] using local_to_global M c.state c.top c.tail h
  cases hlocal : R.trace [] t with
  | some p =>
    obtain ⟨e,r⟩ := p
    have hr := R.emptyTrace_rank hlocal
    subst r
    have he : withBase M e c.tail = f :=
      congrArg Prod.fst (Option.some.inj ((transfer hlocal).symm.trans ht))
    have hstable : M.control.silent e = false := by
      rw [← he] at hf
      exact hf
    have hloc := localTerminalAt_time_le_bound M c.state c.top ⟨e,hlocal,Or.inl hstable⟩
    have hheight := localTerminal_height_le_bound M c.state c.top hlocal (Or.inl hstable)
    left
    refine ⟨hloc, ?_⟩
    rw [← he]
    simp [pushdownClockHeight, withBase]
    omega
  | none =>
    have ex : ∃ j, R.trace [] j = none := ⟨t,hlocal⟩
    let j := Nat.find ex
    have hj : R.trace [] j = none := Nat.find_spec ex
    have hjt : j ≤ t := Nat.find_min' ex hlocal
    have hjpos : 0 < j := by
      by_contra h
      have E : j = 0 := by omega
      simp [E, Control.trace] at hj
    let k := j-1
    have hk : k+1 = j := by omega
    have hn : R.trace [] k ≠ none := by
      intro h
      have := Nat.find_min' ex h
      omega
    obtain ⟨e,r,he⟩ : ∃ e r, R.trace [] k = some (e,r) := by
      cases hx : R.trace [] k with
      | none => exact (hn hx).elim
      | some p => exact ⟨p.1,p.2,by cases p; rfl⟩
    have hr := R.emptyTrace_rank he
    subst r
    have hs := transfer he
    obtain ⟨g,u,hg⟩ := S.trace_exists_before [] hjt ht
    have hu := S.emptyTrace_rank hg
    subst u
    have hgn : S.trace [] (k+1) = some (g,0) := hk.symm ▸ hg
    rcases S.trace_adjacent_cases [] k (withBase M e c.tail) g 0 0 hs hgn with H | H
    · have hse : M.control.silent e = true := H.1
      have hfail : M.control.advance e none = none := by
        have hj' : R.trace [] (k+1) = none := hk.symm ▸ hj
        have hs' : R.silent e = true := hse
        rw [Control.trace,he] at hj'
        cases ha : R.advance e none with
        | none => exact ha
        | some z => simp [hs',ha] at hj'
      have hb := localTerminalAt_time_le_bound M c.state c.top ⟨e,he,Or.inr hfail⟩
      have hpop := pop_exposes_base M e g c.tail hse hfail H.2.1
      have hend : S.trace [] (j+(t-j)) = some (f,0) := by
        rwa [Nat.add_sub_of_le hjt]
      have hre := S.silent_segment [] hg hend
      right
      refine ⟨j,g,hjt,by omega,?_,hre⟩
      simp only [pushdownClockHeight]
      omega
    · omega

/-- The duration and final height of a terminating silent closure are
jointly controlled by the starting height and machine constants. -/
theorem silentClosure_budget (M : Pushdown) (c f : M.Config) (t : ℕ)
    (ht : (M.control.silentRestart c).trace [] t = some (f,0))
    (hf : M.control.silent f = false) :
    t + (localTimeBound M + 1) * pushdownClockHeight M f ≤
      (localTimeBound M + 1) * pushdownClockHeight M c +
        (localTimeBound M + (localTimeBound M + 1) * localHeightBound M) := by
  let B := localTimeBound M + 1
  let E := localTimeBound M + B * localHeightBound M
  change t + B * pushdownClockHeight M f ≤ B * pushdownClockHeight M c + E
  generalize h : pushdownClockHeight M c = n
  induction n using Nat.strong_induction_on generalizing c t with
  | h n ih =>
    rcases closure_split M c f t ht hf with ⟨hT,hH⟩ | ⟨d,g,hdt,hdB,hgc,hrem⟩
    · have hm := Nat.mul_le_mul_left B hH
      rw [Nat.mul_add, h] at hm
      dsimp [E]
      omega
    · have hg : pushdownClockHeight M g < n := by omega
      have hi := ih (pushdownClockHeight M g) hg g (t-d) hrem rfl
      have heq : B * n = B * pushdownClockHeight M g + B := by
        rw [← h, ← hgc, Nat.mul_succ]
      change d ≤ B at hdB
      omega


/-- The first physical cut of a positive rank is reached by a read. -/
private theorem read_entry {C : Type} (M : Control C) (w : Word)
    {t r : ℕ} {f : C} (h : M.trace w t = some (f,r+1)) :
    ∃ j : ℕ, ∃ c g : C, ∃ b : Bit, j+1 ≤ t ∧
      M.trace w j = some (c,r) ∧ M.silent c = false ∧
      M.advance c (some b) = some g ∧ M.trace w (j+1) = some (g,r+1) := by
  induction t generalizing f with
  | zero => simp [Control.trace] at h
  | succ t ih =>
    obtain ⟨c,u,hc⟩ := M.trace_exists_before w (Nat.le_succ t) h
    rcases M.trace_adjacent_cases w t c f u (r+1) hc h with H | H
    · have hc' : M.trace w t = some (c,r+1) := H.2.2.symm ▸ hc
      obtain ⟨j,c,g,b,hj,htrace,hs,ha,hg⟩ := ih hc'
      exact ⟨j,c,g,b,hj.trans (Nat.le_succ t),htrace,hs,ha,hg⟩
    · obtain ⟨hs,b,_,ha,he⟩ := H
      have hu : u = r := by omega
      subst u
      exact ⟨t,c,f,b,le_rfl,hc,hs,ha,h⟩

private def clockPopDebit (M : Pushdown) : ℕ := localTimeBound M + 1

private def clockClosureCredit (M : Pushdown) : ℕ :=
  localTimeBound M + clockPopDebit M * localHeightBound M

private def clockReadCredit (M : Pushdown) : ℕ :=
  1 + clockPopDebit M * replacementBound M + clockClosureCredit M

/-- The initial height and the elapsed reads fund every stable checkpoint. -/
private theorem stable_trace_budget (M : Pushdown) (w : Word) {t r : ℕ} {f : M.Config}
    (ht : M.control.trace w t = some (f,r))
    (hs : M.control.silent f = false) :
    t + clockPopDebit M * pushdownClockHeight M f ≤
      clockPopDebit M * pushdownClockHeight M M.start + clockReadCredit M * (r+1) := by
  let B := clockPopDebit M
  let E := clockClosureCredit M
  let A := clockReadCredit M
  change t + B * pushdownClockHeight M f ≤ B * pushdownClockHeight M M.start + A * (r+1)
  induction t using Nat.strong_induction_on generalizing r f with
  | h t ih =>
    cases r with
    | zero =>
      have h0 : M.control.trace w 0 = some (M.start,0) := rfl
      have hrun := M.control.silent_segment w h0 (by simpa using ht)
      have hfin := silentClosure_budget M M.start f t hrun hs
      change t + B * pushdownClockHeight M f ≤ B * pushdownClockHeight M M.start + E at hfin
      have hEA : E ≤ A := by
        dsimp [A, clockReadCredit, E]
        omega
      rw [Nat.zero_add, Nat.mul_one]
      omega
    | succ r =>
      obtain ⟨j,c,g,b,hjt,hc,hcs,hca,hg⟩ := read_entry M.control w ht
      have hprev := ih j (by omega) hc hcs
      have hx : M.control.trace w ((j+1)+(t-(j+1))) = some (f,r+1) := by
        rwa [Nat.add_sub_of_le hjt]
      have hrun := M.control.silent_segment w hg hx
      have hfin := silentClosure_budget M g f (t-(j+1)) hrun hs
      change t-(j+1) + B * pushdownClockHeight M f ≤ B * pushdownClockHeight M g + E at hfin
      have hheight : pushdownClockHeight M g ≤ pushdownClockHeight M c + replacementBound M :=
        advance_height_le M c g (some b) hca
      have H := Nat.mul_le_mul_left B hheight
      rw [Nat.mul_add] at H
      have heq : A = 1 + B * replacementBound M + E := rfl
      rw [Nat.mul_succ A (r + 1)]
      omega

/-- The least compatible final snapshot time is linear in the input length,
without assuming a bound on silent steps independent of the stack height. -/
theorem linearTime : linearTimeStatement := by
  intro G
  let M := G.toPushdown
  let A := clockReadCredit M
  let I := clockPopDebit M * pushdownClockHeight M M.start
  refine ⟨I + A, ?_⟩
  intro w hw
  have hr : w.length ≤ w.length := le_rfl
  obtain ⟨⟨f,hf,hs⟩, hmin⟩ := snapshotClock_first G w w.length hr hw
  let t := snapshotClock G w w.length
  change M.control.trace w t = some (f,w.length) at hf
  change t ≤ (I+A) * (w.length+1)
  have hi : I ≤ I * (w.length + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [Nat.add_mul]
  cases ht : G.timing with
  | late =>
    have hbudget := stable_trace_budget M w hf (hs ht)
    change t + clockPopDebit M * pushdownClockHeight M f ≤ I + A * (w.length+1) at hbudget
    omega
  | early =>
    cases hlen : w.length with
    | zero =>
      have h0 : M.control.atSnapshot .early w w.length 0 := by
        refine ⟨M.start, ?_, by simp⟩
        rw [hlen]
        rfl
      have hh := hmin 0 (ht.symm ▸ h0)
      change t ≤ 0 at hh
      omega
    | succ r =>
      rw [hlen] at hf
      obtain ⟨j,c,g,b,hjt,hc,hcs,hca,hg⟩ := read_entry M.control w hf
      have hj : M.control.atSnapshot .early w w.length (j+1) := by
        refine ⟨g, ?_, by simp⟩
        rw [hlen]
        exact hg
      have hh := hmin (j+1) (ht.symm ▸ hj)
      change t ≤ j+1 at hh
      have hbudget := stable_trace_budget M w hc hcs
      change j + clockPopDebit M * pushdownClockHeight M c ≤ I + A * (r+1) at hbudget
      have hA : 1 ≤ A := by
        dsimp [A, clockReadCredit]
        omega
      rw [Nat.mul_succ A (r + 1)]
      rw [hlen] at hi
      change 1 ≤ A at hA
      omega

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.silentClosure_budget
#print axioms Agafonov.Algthermo.Storage.linearTime
