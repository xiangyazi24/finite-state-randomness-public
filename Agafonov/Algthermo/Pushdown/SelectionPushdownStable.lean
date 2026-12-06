module
public import Agafonov.Algthermo.Pushdown.SelectionPushdownProduct
public import Agafonov.Algthermo.StorageTraceRestart
public import Agafonov.Algthermo.StorageMassBounds
public import Agafonov.Algthermo.CounterSelectionMass
@[expose] public section

/-! # Initialization and stable rank-zero starts for pushdown products

Theorem 8.2.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov
open scoped BigOperators Classical
noncomputable section

/-- At any positive read rank there has been a first read, preceded by
a stable rank-zero configuration. -/
theorem pdStableStart_exists {C : Type} (M : Control C) (w : Word)
    (t r : ℕ) (c : C) (hr : 0 < r) (ht : M.trace w t = some (c,r)) :
    ∃ s d, M.trace [] s = some (d,0) ∧ M.silent d = false := by
  induction t generalizing r c with
  | zero =>
    have h : (M.initial,0) = (c,r) := Option.some.inj ht
    have e := congrArg Prod.snd h
    omega
  | succ t ih =>
    obtain ⟨d,u,hu⟩ := M.trace_exists_before w (Nat.le_succ t) ht
    by_cases h : 0 < u
    · exact ih u d h hu
    · have he : u = 0 := by omega
      subst u
      rcases M.trace_adjacent_cases w t d c 0 r hu ht with H | H
      · omega
      · refine ⟨t,d, ?_, H.1⟩
        exact M.trace_transfer_of_rank w [] t d 0 hu (by intro j hj; omega)

/-- A rank-zero restart shifts the clock but preserves the exact run. -/
theorem pdTrace_restart_zero {C : Type} (M : Control C) (w : Word)
    (s : ℕ) (c : C) (hs : M.trace w s = some (c,0)) (t : ℕ) :
    ({M with initial := c} : Control C).trace w t = M.trace w (s+t) := by
  have H := Control.trace_restart M w s 0 c hs t
  simp only [List.drop_zero,Nat.zero_add] at H
  cases h : ({M with initial := c} : Control C).trace w t with
  | none => simpa [h] using H.symm
  | some z =>
    obtain ⟨d,r⟩ := z
    simpa [h] using H.symm

/-- Changing the start to a stable configuration does not alter any table
entry, the timing convention, or the wager. -/
def pdStableRestart (G : PushdownGambler) (c : G.toPushdown.Config)
    (hs : G.toPushdown.control.silent c = false) : PushdownGambler where
  states := G.states
  symbols := G.symbols
  start := c
  table := G.table
  exclusive := G.exclusive
  timing := G.timing
  start_late := by intro _; exact hs
  bet := G.bet

private theorem pdControl_eq_fields {C : Type} (A B : Control C)
    (hi : A.initial = B.initial) (hs : A.silent = B.silent)
    (ha : A.advance = B.advance) : A = B := by
  cases A
  cases B
  cases hi
  cases hs
  cases ha
  rfl

private theorem pdStableRestart_control (G : PushdownGambler) (c : G.toPushdown.Config)
    (hs : G.toPushdown.control.silent c = false) :
    (pdStableRestart G c hs).toPushdown.control =
      ({G.toPushdown.control with initial := c} : Control G.toPushdown.Config) := by
  let H := pdStableRestart G c hs
  let A : Control G.toPushdown.Config := H.toPushdown.control
  let B : Control G.toPushdown.Config := {G.toPushdown.control with initial := c}
  change A = B
  apply pdControl_eq_fields A B
  · rfl
  · funext d
    rfl
  · funext d a
    change H.toPushdown.control.advance d a = G.toPushdown.control.advance d a
    have he : H.table d.state d.top a = G.table d.state d.top a := rfl
    cases ht : G.table d.state d.top a with
    | none =>
      have htH : H.table d.state d.top a = none := he.trans ht
      exact (selectionAdvance_of_missing H.toPushdown d a htH).trans
        (selectionAdvance_of_missing G.toPushdown d a ht).symm
    | some out =>
      obtain ⟨z,l⟩ := out
      have htH : H.table d.state d.top a = some (z,l) := he.trans ht
      cases hstack : l ++ d.tail with
      | nil =>
        have hstackH : @List.append (Fin H.symbols) l d.tail = [] := hstack
        exact (selectionAdvance_of_nil H.toPushdown d a z l htH hstackH).trans
          (selectionAdvance_of_nil G.toPushdown d a z l ht hstack).symm
      | cons v u =>
        have hstackH : @List.append (Fin H.symbols) l d.tail = v :: u := hstack
        exact (selectionAdvance_of_cons H.toPushdown d a z l v u htH hstackH).trans
          (selectionAdvance_of_cons G.toPushdown d a z l v u ht hstack).symm

/-- The stable restart preserves every positive-rank snapshot that is
defined before the change of start. -/
theorem pdStableRestart_snapshot_pos (G : PushdownGambler) (c : G.toPushdown.Config)
    (hs : G.toPushdown.control.silent c = false) (s : ℕ)
    (hstart : G.toPushdown.control.trace [] s = some (c,0))
    (w : Word) (r : ℕ) (hr : 0 < r)
    (hd : (G.toPushdown.control.snapshot G.timing w r).isSome = true) :
    (pdStableRestart G c hs).toPushdown.control.snapshot G.timing w r =
      G.toPushdown.control.snapshot G.timing w r := by
  let M := G.toPushdown.control
  let A := (pdStableRestart G c hs).toPushdown.control
  have h0 : M.trace w s = some (c,0) :=
    M.trace_transfer_of_rank [] w s c 0 hstart (by intro j hj; omega)
  have hshift : ∀ t, A.trace w t = M.trace w (s+t) := by
    intro j
    change (pdStableRestart G c hs).toPushdown.control.trace w j = M.trace w (s+j)
    rw [pdStableRestart_control G c hs]
    exact pdTrace_restart_zero M w s c h0 j
  obtain ⟨t,ht,d,htrace,hstable⟩ := M.time_spec_of_snapshot_some G.timing w r hd
  have hst : s ≤ t := by
    apply le_of_not_gt
    intro hlt
    have h := M.trace_rank_order w hlt.le htrace h0
    omega
  have hmin : ∀ u < t, ¬ M.atSnapshot G.timing w r u := by
    have he : ∃ v, M.atSnapshot G.timing w r v := ⟨t,d,htrace,hstable⟩
    unfold Control.time at ht
    rw [dite_eq_left he] at ht
    intro u hu hU
    have hlow := Nat.find_min' he hU
    have hft := Option.some.inj ht
    omega
  have hrun : A.trace w (t-s) = some (d,r) := by
    rw [hshift,Nat.add_sub_of_le hst]
    exact htrace
  have ha : A.snapshot G.timing w r = some d := by
    apply A.selectionSnapshot_of_minimal G.timing w hrun hstable
    intro u hu
    rintro ⟨e,he,hE⟩
    have H := hshift u
    rw [he] at H
    exact hmin (s+u) (by omega) ⟨e,H.symm,hE⟩
  change A.snapshot G.timing w r = M.snapshot G.timing w r
  rw [ha]
  simp [Control.snapshot,ht,htrace]
  rfl

/-- Stable rank-zero snapshots of the restarted run are its new start. -/
theorem pdStableRestart_snapshot_zero (G : PushdownGambler) (c : G.toPushdown.Config)
    (hs : G.toPushdown.control.silent c = false) (w : Word) :
    (pdStableRestart G c hs).toPushdown.control.snapshot G.timing w 0 = some c := by
  rw [pdStableRestart_control G c hs]
  exact Control.snapshot_eq_first_candidate
    ({G.toPushdown.control with initial := c} : Control G.toPushdown.Config)
    G.timing w 0 0 c rfl (fun _ => hs) (fun _ _ => Nat.zero_le _)

/-- If an actual trace starts at a stable configuration then the first
snapshot is that configuration for either timing convention. -/
theorem pdStableInitial_snapshot {C : Type} (M : Control C) (τ : Timing)
    (h : τ = .late → M.silent M.initial = false) (w : Word) :
    M.snapshot τ w 0 = some M.initial := by
  apply Control.snapshot_eq_first_candidate _ _ _ _ 0 _ rfl h
  intro t _
  omega

/-- In the product's initialization, early flags are already stored
and remain constant on silent moves; the finite betting state never changes. -/
theorem pdSelection_silent_trace {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q) (W : Q → Wager)
    (c : P.toPushdown.Config) (t : ℕ) (d : P.toPushdown.Config)
    (h : ({P.toPushdown.control with initial := c} : Control P.toPushdown.Config).trace [] t =
      some (d,0)) :
    ({(pdSelectionGambler P initial next W).toPushdown.control with
      initial := pdSelectionLift P c initial (pdSelectionInitialFlag P)} :
      Control (pdSelectionGambler P initial next W).toPushdown.Config).trace [] t =
      some (pdSelectionLift P d initial (pdSelectionInitialFlag P),0) := by
  let G := pdSelectionGambler P initial next W
  let M := ({P.toPushdown.control with initial := c} : Control P.toPushdown.Config)
  let A := ({G.toPushdown.control with
    initial := pdSelectionLift P c initial (pdSelectionInitialFlag P)} : Control G.toPushdown.Config)
  let f := pdSelectionInitialFlag P
  change M.trace [] t = some (d,0) at h
  change A.trace [] t = some (pdSelectionLift P d initial f,0)
  induction t generalizing d with
  | zero =>
    have he : (M.initial,0) = (d,0) := Option.some.inj h
    have hd : c = d := congrArg Prod.fst he
    subst d
    rfl
  | succ t ih =>
    obtain ⟨e,r,he⟩ := M.trace_exists_before [] (Nat.le_succ t) h
    have hr : r = 0 := Nat.eq_zero_of_le_zero (M.selectionTrace_rank_le_length [] t e r he)
    subst r
    have hprev := ih e he
    rcases M.trace_adjacent_cases [] t e d 0 0 he h with hsil | hread
    · have hsA : A.silent (pdSelectionLift P e initial f) = true :=
        (pdSelectionGambler_silent P initial next W e initial f).trans hsil.1
      have hAdv := pdSelectionGambler_advance P initial next W e initial f none
      change A.advance (pdSelectionLift P e initial f) none =
        (M.advance e none).map (fun z => pdSelectionLiftStep P next e z initial f none) at hAdv
      rw [hsil.2.1] at hAdv
      have hflag : (if P.timing = .early then
          some (pdSelectionDecision P e.state e.top f) else none) = f := by
        by_cases ht : P.timing = .early
        · simp [pdSelectionDecision,f,pdSelectionInitialFlag,ht]
        · simp [f,pdSelectionInitialFlag,ht]
      have hstep : A.advance (pdSelectionLift P e initial f) none =
          some (pdSelectionLift P d initial f) := by
        rw [hAdv]
        change some (pdSelectionLift P d initial
          (if P.timing = .early then some (pdSelectionDecision P e.state e.top f) else none)) = _
        rw [hflag]
      exact selectionTrace_silent_step A [] t 0 _ _ hprev hsA hstep
    · omega

/-- The stable product start is reached from a one-cell stack using
exactly the selector's original silent initialization and first closure. -/
theorem pdSelection_initialized {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q) (W : Q → Wager)
    (d : P.toPushdown.Config) (s : ℕ)
    (htrace : P.toPushdown.control.trace [] s = some (d,0))
    (hStable : P.toPushdown.control.silent d = false) :
    let G := pdSelectionGambler P initial next W
    let z := pdSelectionLift P d initial (pdSelectionInitialFlag P)
    let hz : G.toPushdown.control.silent z = false :=
      (pdSelectionGambler_silent P initial next W d initial _).trans hStable
    (pdStableRestart G z hz).InClass P.timing false := by
  intro G z hz
  let A := G.toPushdown.control
  obtain ⟨q,a,t,ht⟩ := P.initialized
  let e : P.toPushdown.Config := ⟨q,a,[]⟩
  let u := pdSelectionLift P e initial (pdSelectionInitialFlag P)
  have hinit : ({A with initial := u} : Control G.toPushdown.Config).trace [] t =
      some (G.start,0) :=
    pdSelection_silent_trace P initial next W e t P.start ht
  have hf : A.trace [] s = some (z,0) :=
    pdSelection_silent_trace P initial next W P.start s d htrace
  have hfull : ({A with initial := u} : Control G.toPushdown.Config).trace [] (t+s) =
      some (z,0) :=
    (pdTrace_restart_zero ({A with initial := u} : Control G.toPushdown.Config) [] t
      G.start hinit s).symm.trans hf
  unfold PushdownGambler.InClass
  refine ⟨rfl, ?_, ?_⟩
  · change (pdStableRestart G z hz).toPushdown.Initialized
    refine ⟨hz, u.state,u.top,t+s,?_⟩
    have hu : (⟨u.state,u.top,[]⟩ : G.toPushdown.Config) = u := rfl
    have hctrl :
        ({(pdStableRestart G z hz).toPushdown.control with
          initial := (⟨u.state,u.top,[]⟩ : G.toPushdown.Config)} : Control G.toPushdown.Config) =
        ({A with initial := u} : Control G.toPushdown.Config) := by
      rw [pdStableRestart_control G z hz,hu]
    change ({(pdStableRestart G z hz).toPushdown.control with
      initial := (⟨u.state,u.top,[]⟩ : G.toPushdown.Config)} : Control G.toPushdown.Config).trace
        [] (t+s) = some (z,0)
    rw [hctrl]
    exact hfull
  · intro h
    cases h


/-- Reinitialization at a stable point of rank zero preserves defined
words and their mass as long as the first wager is unchanged. -/
theorem pdStableRestart_mass (G : PushdownGambler) (c : G.toPushdown.Config)
    (hs : G.toPushdown.control.silent c = false) (s : ℕ)
    (hstart : G.toPushdown.control.trace [] s = some (c,0))
    (hbet : G.bet c.state c.top = G.bet G.start.state G.start.top)
    (w : Word) (hd : G.toPushdown.control.Defined G.timing w) :
    (pdStableRestart G c hs).wordMass w = G.wordMass w := by
  let H := pdStableRestart G c hs
  have hdef : H.toPushdown.control.Defined H.timing w := by
    intro r hr
    by_cases hR : r = 0
    · subst r
      exact congrArg Option.isSome (pdStableRestart_snapshot_zero G c hs w)
    · exact (congrArg Option.isSome
        (pdStableRestart_snapshot_pos G c hs s hstart w r (Nat.pos_of_ne_zero hR)
          (hd r hr))).trans (hd r hr)
  unfold PushdownGambler.wordMass mass
  rw [ite_eq_left hdef,ite_eq_left hd]
  apply Finset.prod_congr rfl
  intro r _
  by_cases hr : r.val = 0
  · have hrH : H.toPushdown.control.snapshot G.timing w r.val = some c := by
      rw [hr]
      exact pdStableRestart_snapshot_zero G c hs w
    have hrG : G.toPushdown.control.snapshot G.timing w r.val = some G.start := by
      rw [hr]
      exact pdStableInitial_snapshot G.toPushdown.control G.timing G.start_late w
    change ((H.toPushdown.control.snapshot G.timing w r.val).map
      (fun z => ((G.bet z.state z.top).weight (w.get r) : ℝ))).getD 0 = _
    rw [hrH,hrG]
    exact congrArg (fun B : Wager => (B.weight (w.get r) : ℝ)) hbet
  · have hsame := pdStableRestart_snapshot_pos G c hs s hstart w r.val
      (Nat.pos_of_ne_zero hr) (hd r.val r.isLt.le)
    change ((H.toPushdown.control.snapshot G.timing w r.val).map
      (fun z => ((G.bet z.state z.top).weight (w.get r) : ℝ))).getD 0 = _
    rw [hsame]
    rfl

/-- A defined source word has a defined raw product with the same
snapshot times. -/
theorem pdSelectionGambler_defined_raw {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q) (W : Q → Wager)
    (w : Word) (hd : P.toPushdown.control.Defined P.timing w) :
    (pdSelectionGambler P initial next W).toPushdown.control.Defined P.timing w := by
  let G := pdSelectionGambler P initial next W
  let A := G.toPushdown.control
  let M := P.toPushdown.control
  intro r hr
  obtain ⟨t,ht,hcand⟩ := M.time_spec_of_snapshot_some P.timing w r (hd r hr)
  have htA : A.time P.timing w r = some t :=
    (pdSelectionGambler_time P initial next W P.timing w r).trans ht
  obtain ⟨d,htrace,_⟩ := (pdSelectionGambler_atSnapshot P initial next W P.timing w r t).mpr hcand
  have htraceA : A.trace w t = some (d,r) := htrace
  exact congrArg Option.isSome (selectionSnapshot_at_time A P.timing w r t d htA htraceA)

/-- A selector defined on the tape has an admitted unbounded pushdown
betting product with precisely the raw product's mass on every window.
The stable start is obtained by the actual silent closure, not by
assuming the selector is stable in early timing. -/
theorem pdSelection_admitted {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q) (W : Q → Wager)
    (x : Tape) (hd : ∀ n, P.toPushdown.control.Defined P.timing (prefixList x n)) :
    ∃ H : PushdownGambler, H.InClass P.timing false ∧
      ∀ n, H.wordMass (prefixList x n) =
        (pdSelectionGambler P initial next W).wordMass (prefixList x n) := by
  let M := P.toPushdown.control
  let G := pdSelectionGambler P initial next W
  obtain ⟨t,_,d,ht,_⟩ := M.time_spec_of_snapshot_some P.timing (prefixList x 1) 1
    (hd 1 1 (by simp))
  obtain ⟨s,e,he,hs⟩ := pdStableStart_exists M (prefixList x 1) t 1 d (by decide) ht
  let z := pdSelectionLift P e initial (pdSelectionInitialFlag P)
  have hZ : G.toPushdown.control.silent z = false :=
    (pdSelectionGambler_silent P initial next W e initial _).trans hs
  have htrace : G.toPushdown.control.trace [] s = some (z,0) :=
    pdSelection_silent_trace P initial next W P.start s e he
  have hbet : G.bet z.state z.top = G.bet G.start.state G.start.top := by
    change G.bet (pdSelectionLift P e initial (pdSelectionInitialFlag P)).state e.top =
      G.bet (pdSelectionLift P P.start initial (pdSelectionInitialFlag P)).state P.start.top
    rw [pdSelectionGambler_bet,pdSelectionGambler_bet]
    cases hτ : P.timing with
    | early => simp [pdSelectionDecision,pdSelectionInitialFlag,hτ]
    | late =>
      have hzero : s = 0 := by
        by_cases hh : s = 0
        · exact hh
        · have hnone : M.trace [] 1 = none := by
            have hs0 : M.silent M.initial = false := P.start_late hτ
            simp [Control.trace,hs0]
          obtain ⟨f,r,hf⟩ := M.trace_exists_before [] (show 1 ≤ s by omega) he
          rw [hnone] at hf
          cases hf
      subst s
      have heq : P.start = e := congrArg Prod.fst (Option.some.inj he)
      rw [heq]
  refine ⟨pdStableRestart G z hZ, pdSelection_initialized P initial next W e s he hs, ?_⟩
  intro n
  exact pdStableRestart_mass G z hZ s htrace hbet _ (pdSelectionGambler_defined_raw P initial next W _ (hd n))

end
end Agafonov.Algthermo.Pushdown
