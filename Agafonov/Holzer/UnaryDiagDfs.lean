module
public import Agafonov.Holzer.UnaryDiagChild
public import Agafonov.Holzer.UnaryDiagCtl
public import Mathlib.Tactic.DeriveFintype
@[expose] public section

/-!
# The search machine (Holzer 2002, Theorem 17, totalization)

A `k`-head table that runs the stackless reverse depth-first search of `TotalizePortDFS`
on the configuration graph of a table `T`: the head positions hold the current vertex, the
finite control holds the search phase (state of the vertex, port index).  The test for the
start configuration moves all heads left and looks for the left marker.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

variable {k : ℕ}

/-- Control states of the search machine; `Q` is the number of states of the searched table
and `b` the number of ports. -/
inductive DState (Q b : ℕ)
  | init
  | enter (s : Fin Q)
  | testL (s : Fin Q)
  | scan (s : Fin Q) (j : Fin (b + 1))
  | probe (s : Fin Q) (j : Fin b)
  | yes
  | no
  deriving Fintype

theorem portA_lt {T : Tab k} (i : Fin (T.q * 3 ^ k)) : i.val / 3 ^ k < T.q := by
  have h : i.val < 3 ^ k * T.q := lt_of_lt_of_eq i.isLt (Nat.mul_comm _ _)
  exact Nat.div_lt_of_lt_mul h

theorem portNum_lt {T : Tab k} (s : Fin T.q) (v : Fin k → Fin 3) :
    s.val * 3 ^ k + viewIdx v < T.q * 3 ^ k := by
  have h1 := viewIdx_lt k v
  have h2 := Nat.mul_le_mul_right (3 ^ k) (Nat.succ_le_of_lt s.isLt)
  rw [Nat.succ_mul] at h2
  omega

/-- A search step while scanning port `i` of the vertex with state `s`: undo the move
`m` of the table entry at the port, provided the entry leads to `s`. -/
noncomputable def actScan (T : Tab k) (s : Fin T.q) (i : Fin (T.q * 3 ^ k))
    (v : Fin k → Fin 3) : Option (DState T.q (T.q * 3 ^ k) × (Fin k → Fin 3)) :=
  match T.act (i.val / 3 ^ k) (viewOfIdx k (i.val % 3 ^ k)) with
  | some (s', m) =>
      if s' = s.val ∧ viewLegal (viewOfIdx k (i.val % 3 ^ k)) m ∧ viewLegal v (negM m) then
        some (.probe s i, negM m)
      else some (.scan s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, fun _ => 1)
  | none => some (.scan s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, fun _ => 1)

/-- The search step after all ports are scanned: move to the successor, or stop. -/
noncomputable def actEnd (T : Tab k) (s : Fin T.q) (v : Fin k → Fin 3) :
    Option (DState T.q (T.q * 3 ^ k) × (Fin k → Fin 3)) :=
  match T.act s.val v with
  | some (s', m) =>
      if h : s' < T.q ∧ viewLegal v m then
        some (.scan ⟨s', h.1⟩ ⟨s.val * 3 ^ k + viewIdx v + 1,
          Nat.succ_lt_succ (portNum_lt s v)⟩, m)
      else some (.no, fun _ => 1)
  | none => some (.no, fun _ => 1)

/-- The probe: accept the candidate predecessor or step back. -/
noncomputable def actProbe (T : Tab k) (s : Fin T.q) (i : Fin (T.q * 3 ^ k))
    (v : Fin k → Fin 3) : Option (DState T.q (T.q * 3 ^ k) × (Fin k → Fin 3)) :=
  if v = viewOfIdx k (i.val % 3 ^ k) then
    some (.enter ⟨i.val / 3 ^ k, portA_lt i⟩, fun _ => 1)
  else
    match T.act (i.val / 3 ^ k) (viewOfIdx k (i.val % 3 ^ k)) with
    | some (_, m) => some (.scan s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, m)
    | none => none

/-- The transition function of the search machine; `rs` is the root state. -/
noncomputable def dfsAct (T : Tab k) (rs : Fin T.q) :
    DState T.q (T.q * 3 ^ k) → (Fin k → Fin 3) →
      Option (DState T.q (T.q * 3 ^ k) × (Fin k → Fin 3))
  | .init, _ => some (.enter rs, fun _ => 0)
  | .enter s, v =>
      if s.val = 0 ∧ ∀ i, v i ≠ 0 then some (.testL s, fun _ => 0)
      else some (.scan s 0, fun _ => 1)
  | .testL s, v =>
      if ∀ i, v i = 0 then some (.yes, fun _ => 1) else some (.scan s 0, fun _ => 2)
  | .scan s j, v =>
      if h : j.val < T.q * 3 ^ k then actScan T s ⟨j.val, h⟩ v else actEnd T s v
  | .probe s i, v => actProbe T s i v
  | .yes, _ => none
  | .no, _ => none

/-- The search machine as a control table. -/
noncomputable def dfsCtl (T : Tab k) (rs : Fin T.q) : Ctl k (DState T.q (T.q * 3 ^ k)) where
  act := dfsAct T rs
  fin c := match c with
    | .yes => true
    | _ => false

/-- Concatenating runs. -/
theorem runC_append {C : Type} [Fintype C] (N : ℕ) (D : Ctl k C) (c : C × (Fin k → ℕ))
    (m n : ℕ) :
    runC N D c (m + n) = (runC N D c m).bind (fun c' => runC N D c' n) := by
  induction n with
  | zero =>
      cases h : runC N D c m <;> simp [runC]
  | succ n ih =>
      rw [← Nat.add_assoc]
      show (runC N D c (m + n)).bind (stepC N D) = _
      rw [ih]
      cases h : runC N D c m with
      | none => rfl
      | some c' =>
          simp only [Option.bind_some]
          rfl

/-- Reachability in a control table. -/
def ReachC {C : Type} [Fintype C] (N : ℕ) (D : Ctl k C) (c c' : C × (Fin k → ℕ)) : Prop :=
  ∃ n, runC N D c n = some c'

theorem reachC_refl {C : Type} [Fintype C] (N : ℕ) (D : Ctl k C) (c : C × (Fin k → ℕ)) :
    ReachC N D c c := ⟨0, rfl⟩

theorem reachC_step {C : Type} [Fintype C] {N : ℕ} {D : Ctl k C} {c c' : C × (Fin k → ℕ)}
    (h : stepC N D c = some c') : ReachC N D c c' :=
  ⟨1, by show (some c).bind (stepC N D) = some c'; exact h⟩

theorem reachC_trans {C : Type} [Fintype C] {N : ℕ} {D : Ctl k C}
    {c c' c'' : C × (Fin k → ℕ)} (h : ReachC N D c c') (h' : ReachC N D c' c'') :
    ReachC N D c c'' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  exact ⟨m + n, by rw [runC_append, hm]; exact hn⟩

theorem stepC_some {C : Type} [Fintype C] {N : ℕ} {D : Ctl k C} {c c' : C}
    {p : Fin k → ℕ} {m : Fin k → Fin 3}
    (hact : D.act c (fun i => vw N (p i)) = some (c', m)) (hL : Legal N m p) :
    stepC N D (c, p) = some (c', fun i => mvp (m i) (p i)) := by
  unfold stepC
  dsimp only
  rw [hact]
  dsimp only
  rw [ite_eq_left hL]

theorem reachC_of_act {C : Type} [Fintype C] {N : ℕ} {D : Ctl k C} {c c' : C}
    {p : Fin k → ℕ} {m : Fin k → Fin 3}
    (hact : D.act c (fun i => vw N (p i)) = some (c', m)) (hL : Legal N m p) :
    ReachC N D (c, p) (c', fun i => mvp (m i) (p i)) :=
  reachC_step (stepC_some hact hL)

theorem stepC_none {C : Type} [Fintype C] {N : ℕ} {D : Ctl k C} {c : C}
    {p : Fin k → ℕ} (hact : D.act c (fun i => vw N (p i)) = none) :
    stepC N D (c, p) = none := by
  unfold stepC
  dsimp only
  rw [hact]

end Agafonov.Holzer.Diag
