-- Agafonov/Algthermo/FiniteTurnControl.lean
import Agafonov.Algthermo.FiniteTurnSnapshots
import Mathlib.Data.Fintype.Prod

/-!
# Finite control on a nondecreasing stack tail

On a nondecreasing portion of a successful pushdown execution,
every replacement word is nonempty. The pair consisting of the
control state and current top then contains all information needed
for the next such transition. Local one-letter executions preserve
both early and late snapshots.
-/

namespace Agafonov.Algthermo.Storage

open scoped Classical

noncomputable section

namespace Control

variable {C : Type}

/-- A defined transition either preserves the read rank on a silent
step or consumes exactly one letter on a read step. -/
theorem trace_adjacent_cases (M : Control C) (w : Word)
    (t : ℕ) (c d : C) (r u : ℕ)
    (hc : M.trace w t = some (c,r))
    (hd : M.trace w (t+1) = some (d,u)) :
    (M.silent c = true ∧ M.advance c none = some d ∧ u = r) ∨
    (M.silent c = false ∧ ∃ a : Bit, w[r]? = some a ∧
      M.advance c (some a) = some d ∧ u = r+1) := by
  cases hs : M.silent c with
  | true =>
      cases ha : M.advance c none with
      | none => simp [Control.trace,hc,hs,ha] at hd
      | some z =>
          have E : (z,r) = (d,u) := by
            simpa [Control.trace,hc,hs,ha] using hd
          refine Or.inl ⟨?_,?_,(congrArg Prod.snd E).symm⟩
          · first | exact hs | rfl
          · exact congrArg some (congrArg Prod.fst E)
  | false =>
      cases hb : w[r]? with
      | none => simp [Control.trace,hc,hs,hb] at hd
      | some a =>
          cases ha : M.advance c (some a) with
          | none => simp [Control.trace,hc,hs,hb,ha] at hd
          | some z =>
              have E : (z,r+1) = (d,u) := by
                simpa [Control.trace,hc,hs,hb,ha] using hd
              refine Or.inr ⟨?_,a,?_,?_,(congrArg Prod.snd E).symm⟩
              · first | exact hs | rfl
              · first | exact hb | rfl
              · exact ha.trans (congrArg some (congrArg Prod.fst E))

/-- Read ranks are ordered by the times of defined traces. -/
theorem trace_rank_order (M : Control C) (w : Word)
    {t v : ℕ} (htv : t ≤ v) {c d : C} {r u : ℕ}
    (hc : M.trace w t = some (c,r))
    (hd : M.trace w v = some (d,u)) : r ≤ u := by
  have haux : ∀ (j : ℕ) (z : C) (a : ℕ),
      M.trace w (t+j) = some (z,a) → r ≤ a := by
    intro j
    induction j with
    | zero =>
        intro z a hz
        have E : (c,r) = (z,a) := Option.some.inj (hc.symm.trans hz)
        exact (congrArg Prod.snd E).le
    | succ j ih =>
        intro z a hz
        obtain ⟨z',a',hz'⟩ := trace_exists_before M w
          (show t+j ≤ t+(j+1) by omega) hz
        have hra : r ≤ a' := ih z' a' hz'
        rcases trace_adjacent_cases M w (t+j) z' z a' a hz' hz with H | H
        · exact hra.trans H.2.2.symm.le
        · obtain ⟨_,_,_,_,he⟩ := H
          rw [he]
          exact hra.trans (Nat.le_succ a')
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le htv
  exact haux j d u hd

/-- The earliest time selected by the snapshot convention is a
candidate and no later than any other candidate. -/
theorem time_eq_first_candidate (M : Control C) (τ : Timing)
    (w : Word) (r t : ℕ) (ht : M.atSnapshot τ w r t)
    (hmin : ∀ j, M.atSnapshot τ w r j → t ≤ j) :
    M.time τ w r = some t := by
  have he : ∃ j, M.atSnapshot τ w r j := ⟨t,ht⟩
  have H : Nat.find he = t :=
    le_antisymm (Nat.find_min' he ht) (hmin _ (Nat.find_spec he))
  simp [Control.time,he,H]

/-- A trace at the earliest eligible time determines the snapshot. -/
theorem snapshot_eq_first_candidate (M : Control C) (τ : Timing)
    (w : Word) (r t : ℕ) (c : C)
    (hc : M.trace w t = some (c,r))
    (hs : τ = .late → M.silent c = false)
    (hmin : ∀ j, M.atSnapshot τ w r j → t ≤ j) :
    M.snapshot τ w r = some c := by
  have ht := time_eq_first_candidate M τ w r t ⟨c,hc,hs⟩ hmin
  simp [Control.snapshot,ht,hc]

end Control

/-- A defined snapshot clock is the least eligible physical time. -/
theorem snapshotClock_first (G : PushdownGambler) (w : Word)
    (r : ℕ) (hr : r ≤ w.length)
    (hd : G.toPushdown.control.Defined G.timing w) :
    G.toPushdown.control.atSnapshot G.timing w r (snapshotClock G w r) ∧
      ∀ t, G.toPushdown.control.atSnapshot G.timing w r t →
        snapshotClock G w r ≤ t := by
  obtain ⟨t,_,ht⟩ := Control.time_spec_of_snapshot_some
    G.toPushdown.control G.timing w r (hd r hr)
  have he : ∃ t, G.toPushdown.control.atSnapshot G.timing w r t := ⟨t,ht⟩
  have H : snapshotClock G w r = Nat.find he := by
    simp [snapshotClock,Control.time,he]
  rw [H]
  exact ⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩

/-- The finite projection of a pushdown configuration. -/
abbrev TopControlState (M : Pushdown) := Fin M.states × Fin M.symbols

def topControlState (M : Pushdown) (c : M.Config) : TopControlState M :=
  (c.state,c.top)

/-- A transition deleting the current top without replacing it is
undefined in the projection. All other transitions retain their
state, top, and silent/read distinction. -/
def topControl (M : Pushdown) (p : TopControlState M) :
    Control (TopControlState M) where
  initial := p
  silent z := (M.table z.1 z.2 none).isSome
  advance z e := do
    let (q,w) ← M.table z.1 z.2 e
    match w with
    | [] => none
    | a :: _ => some (q,a)

theorem topControl_silent (M : Pushdown) (p : TopControlState M)
    (c : M.Config) :
    (topControl M p).silent (topControlState M c) = M.control.silent c :=
  rfl

/-- Every nondecreasing actual transition is reproduced by the
finite top projection, including silent transitions. -/
theorem topControl_advance (M : Pushdown) (p : TopControlState M)
    (c d : M.Config) (e : Option Bit)
    (h : M.control.advance c e = some d)
    (hheight : c.tail.length ≤ d.tail.length) :
    (topControl M p).advance (topControlState M c) e =
      some (topControlState M d) := by
  rcases c with ⟨q,a,l⟩
  cases ht : M.table q a e with
  | none => simp [Pushdown.control,ht] at h
  | some z =>
      rcases z with ⟨q',w⟩
      cases w with
      | nil =>
          cases l with
          | nil => simp [Pushdown.control,ht] at h
          | cons a' l' =>
              have he : (⟨q',a',l'⟩ : M.Config) = d := by
                simpa [Pushdown.control,ht] using h
              subst d
              change l'.length+1 ≤ l'.length at hheight
              omega
      | cons a' w =>
          have he : (⟨q',a',w++l⟩ : M.Config) = d := by
            simpa [Pushdown.control,ht] using h
          subst d
          simp [topControl,topControlState,ht]

/-- Projected one-letter execution with a total fallback. The
fallback is never used on the nondecreasing successful tail. -/
def topControlRead (M : Pushdown) (τ : Timing)
    (p : TopControlState M) (a : Bit) : TopControlState M :=
  ((topControl M p).snapshot τ [a] 1).getD p

/-- The top projection of the actual pre-read snapshot. -/
def tapeTopState (G : PushdownGambler) (x : Tape) (n : ℕ) :
    TopControlState G.toPushdown :=
  topControlState G.toPushdown
    ((G.toPushdown.control.snapshot G.timing (prefixList x n) n).getD G.start)

/-- A defined tape trace determines the height at the same machine time. -/
private theorem height_eq_of_tape_trace (M : Pushdown) (x : Tape)
    (u : ℕ) (z : M.Config) (r : ℕ)
    (h : M.control.trace (prefixList x u) u = some (z,r)) :
    M.height x u = some (z.tail.length+1) := by
  exact congrArg (fun o : Option (M.Config × ℕ) =>
    o.map (fun cr => cr.1.tail.length + 1)) h

/-- Along a successful finite-turn tape, the projected snapshots
eventually evolve by one fixed finite letter transition. -/
theorem finiteTurns_topControlRead
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (hfinite : finiteTurns G.toPushdown x)
    (hsuccess : succeeds strong G.wordMass s x) :
    ∃ U, ∀ n ≥ U,
      topControlRead G.toPushdown G.timing (tapeTopState G x n) (x n) =
        tapeTopState G x (n+1) := by
  obtain ⟨U,hU⟩ := height_eventually_nondecreasing_of_finiteTurns
    G.toPushdown x (successful_tape_heights_defined G x s strong hsuccess)
    hfinite
  refine ⟨U,?_⟩
  intro n hn
  let M := G.toPushdown
  let w := prefixList x (n+1)
  let t := snapshotClock G w n
  let v := snapshotClock G w (n+1)
  have hd : M.control.Defined G.timing w :=
    successful_windows_defined G x s strong hsuccess (n+1)
  have hnr : n ≤ w.length := by simp [w]
  have hvr : n+1 ≤ w.length := by simp [w]
  obtain ⟨ht,htmin⟩ := snapshotClock_first G w n hnr hd
  obtain ⟨hv,hvmin⟩ := snapshotClock_first G w (n+1) hvr hd
  obtain ⟨c,hc,hcs⟩ := ht
  obtain ⟨d,hdv,hds⟩ := hv
  have hc' : M.control.trace w t = some (c,n) := hc
  have hd' : M.control.trace w v = some (d,n+1) := hdv
  have htv : t ≤ v := by
    apply le_of_not_gt
    intro h
    have H := Control.trace_rank_order M.control w h.le hd' hc'
    omega
  have hUt : U ≤ t := hn.trans
    (read_le_snapshotClock G w n hnr hd)
  let P := topControl M (topControlState M c)
  have hsim : ∀ j ≤ v-t, ∃ z : M.Config, ∃ r : ℕ,
      M.control.trace w (t+j) = some (z,r) ∧
        P.trace [x n] j = some (topControlState M z,r-n) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨c,n,?_,?_⟩
        · simpa only [Nat.add_zero] using hc'
        · simp [P,Control.trace,topControl]
    | succ j ih =>
        intro hj
        obtain ⟨z,r,hz,hlocal⟩ := ih (by omega)
        obtain ⟨z',r',hz'⟩ := Control.trace_exists_before M.control w
          (show t+(j+1) ≤ v by omega) hd'
        have hlo := Control.trace_rank_order M.control w
          (show t ≤ t+j by omega) hc' hz
        have hhi := Control.trace_rank_order M.control w
          (show t+(j+1) ≤ v by omega) hz' hd'
        have htape := Control.trace_tape_of_defined M.control x (n+1)
          (t+j) z r hz
        have htape' := Control.trace_tape_of_defined M.control x (n+1)
          (t+j+1) z' r' hz'
        obtain ⟨a,b,ha,hb,hab⟩ := hU (t+j) (by omega)
        have he : M.height x (t+j) = some (z.tail.length+1) :=
          height_eq_of_tape_trace M x (t+j) z r htape
        have he' : M.height x (t+j+1) = some (z'.tail.length+1) :=
          height_eq_of_tape_trace M x (t+j+1) z' r' htape'
        have hfirst := Option.some.inj (he.symm.trans ha)
        have hsecond := Option.some.inj (he'.symm.trans hb)
        have hheight : z.tail.length ≤ z'.tail.length := by omega
        refine ⟨z',r',hz',?_⟩
        rcases Control.trace_adjacent_cases M.control w (t+j) z z' r r'
          hz hz' with H | H
        · obtain ⟨hs,ha',hu⟩ := H
          have hsil : P.silent (topControlState M z) = true :=
            (topControl_silent M _ z).trans hs
          have hadv : P.advance (topControlState M z) none =
              some (topControlState M z') :=
            topControl_advance M _ z z' none ha' hheight
          rw [hu]
          simp [Control.trace,hlocal,hsil,hadv]
        · obtain ⟨hs,a,ha',hm,hu⟩ := H
          have hr : r = n := by omega
          subst r
          have hread : w[n]? = some (x n) := by
            change (List.ofFn (fun i : Fin (n+1) => x i.val))[n]? =
              some (x n)
            rw [List.getElem?_ofFn, dif_pos (Nat.lt_succ_self n)]
          have heq : x n = a := Option.some.inj (hread.symm.trans ha')
          subst a
          have hsil : P.silent (topControlState M z) = false :=
            (topControl_silent M _ z).trans hs
          have hadv : P.advance (topControlState M z) (some (x n)) =
              some (topControlState M z') :=
            topControl_advance M _ z z' (some (x n)) hm hheight
          have hloc : P.trace [x n] j = some (topControlState M z,0) := by
            simpa using hlocal
          have H' : P.trace [x n] (j+1) = some (topControlState M z',1) := by
            simp [Control.trace,hloc,hsil,hadv]
          simpa [hu] using H'
  obtain ⟨z,r,hz,hlocal⟩ := hsim (v-t) le_rfl
  rw [Nat.add_sub_of_le htv] at hz
  have H : (z,r) = (d,n+1) := Option.some.inj (hz.symm.trans hd')
  have hzd : z = d := congrArg Prod.fst H
  have hrd : r = n+1 := congrArg Prod.snd H
  have hend : P.trace [x n] (v-t) = some (topControlState M d,1) := by
    simpa [hzd,hrd] using hlocal
  have hsil : G.timing = .late → P.silent (topControlState M d) = false :=
    fun h => (topControl_silent M _ d).trans (hds h)
  have hmin : ∀ j, P.atSnapshot G.timing [x n] 1 j → v-t ≤ j := by
    intro j hj
    by_cases h : j ≤ v-t
    · obtain ⟨z,r,hz,hproj⟩ := hsim j h
      obtain ⟨p,hp,hs⟩ := hj
      have he : (topControlState M z,r-n) = (p,1) :=
        Option.some.inj (hproj.symm.trans hp)
      have hr : r = n+1 := by
        have H' := congrArg Prod.snd he
        omega
      have hstate : topControlState M z = p := congrArg Prod.fst he
      have hactual : M.control.atSnapshot G.timing w (n+1) (t+j) := by
        refine ⟨z,?_,?_⟩
        · simpa [hr] using hz
        · intro hτ
          have H' := hs hτ
          rw [← hstate] at H'
          exact H'
      have hh := hvmin (t+j) hactual
      omega
    · omega
  have hlocalSnap := Control.snapshot_eq_first_candidate P G.timing
    [x n] 1 (v-t) (topControlState M d) hend hsil hmin
  have hstartSnap := Control.snapshot_eq_first_candidate M.control G.timing
    w n t c hc' hcs htmin
  have hendSnap := Control.snapshot_eq_first_candidate M.control G.timing
    w (n+1) v d hd' hds hvmin
  have hcurrent : M.control.snapshot G.timing (prefixList x n) n = some c := by
    rw [Control.snapshot_window_eq M.control G.timing x n (n+1) n
      le_rfl (Nat.le_succ n)]
    exact hstartSnap
  have hnext : M.control.snapshot G.timing (prefixList x (n+1)) (n+1) =
      some d := hendSnap
  have hsnow : tapeTopState G x n = topControlState M c := by
    change topControlState M
      ((M.control.snapshot G.timing (prefixList x n) n).getD G.start) = _
    exact congrArg (fun z => topControlState M (z.getD G.start)) hcurrent
  have hsnext : tapeTopState G x (n+1) = topControlState M d := by
    change topControlState M
      ((M.control.snapshot G.timing (prefixList x (n+1)) (n+1)).getD G.start) = _
    exact congrArg (fun z => topControlState M (z.getD G.start)) hnext
  rw [hsnow,hsnext]
  change (P.snapshot G.timing [x n] 1).getD (topControlState M c) = _
  exact congrArg (fun z => z.getD (topControlState M c)) hlocalSnap

end

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.trace_adjacent_cases
#print axioms Agafonov.Algthermo.Storage.Control.trace_rank_order
#print axioms Agafonov.Algthermo.Storage.Control.time_eq_first_candidate
#print axioms Agafonov.Algthermo.Storage.Control.snapshot_eq_first_candidate
#print axioms Agafonov.Algthermo.Storage.snapshotClock_first
#print axioms Agafonov.Algthermo.Storage.topControl_silent
#print axioms Agafonov.Algthermo.Storage.topControl_advance
#print axioms Agafonov.Algthermo.Storage.finiteTurns_topControlRead
