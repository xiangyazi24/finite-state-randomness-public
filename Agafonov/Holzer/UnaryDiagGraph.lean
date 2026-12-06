module
public import Agafonov.Holzer.UnaryDiagTbarRun
public import Agafonov.Holzer.UnaryMachineRunEncoding
public import Agafonov.Holzer.UnaryDiagCode
public import Agafonov.Holzer.TotalizePortDFS
@[expose] public section

/-!
# The configuration graph of a table as a port graph (Holzer 2002, Theorem 17)

Vertices are the configurations `(s, x)` with `s < q` and every head position at most `N`.
The successor is the table step.  The port of a vertex is its state together with its view;
by determinism a vertex is determined by its successor and its port, which gives the reverse
tree needed by the stackless depth-first search of `TotalizePortDFS`.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

variable {k : ℕ}

/-- Configurations of a table on a tape of length `N` (positions `0 .. N`). -/
abbrev Vtx (k : ℕ) (T : Tab k) (N : ℕ) := Fin T.q × (Fin k → Fin (N + 1))

/-- The numerical configuration of a vertex. -/
def cfgV {T : Tab k} {N : ℕ} (c : Vtx k T N) : Cfg k :=
  (c.1.val, fun i => (c.2 i).val)

theorem cfgV_inj {T : Tab k} {N : ℕ} {c d : Vtx k T N} (h : cfgV c = cfgV d) : c = d := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Fin.ext h1) (funext fun i => Fin.ext (congrFun h2 i))

theorem mvp_le_nat (m : Fin 3) (x N : ℕ) (hx : x ≤ N) (hr : m = 2 → x ≠ N) :
    mvp m x ≤ N := by
  unfold mvp
  by_cases h : m = 2
  · have hv : m.val = 2 := by rw [h]; rfl
    have := hr h
    omega
  · have : m.val ≤ 1 := by
      have := m.isLt
      by_contra hc
      exact h (Fin.ext (by omega))
    omega

theorem mvp_inj (m : Fin 3) (x x' : ℕ) (h0 : m = 0 → x ≠ 0) (h0' : m = 0 → x' ≠ 0)
    (h : mvp m x = mvp m x') : x = x' := by
  unfold mvp at h
  by_cases hm : m = 0
  · have hv : m.val = 0 := by rw [hm]; rfl
    have := h0 hm
    have := h0' hm
    omega
  · have : m.val ≠ 0 := fun h' => hm (Fin.ext h')
    omega

/-- A table step from a vertex lands on a vertex. -/
theorem step_range {T : Tab k} (hT : TabOk T) {N : ℕ} (c : Vtx k T N) {c' : Cfg k}
    (h : stepS N T (cfgV c) = some c') : ∃ d : Vtx k T N, cfgV d = c' := by
  obtain ⟨s', m, hact, hL, rfl⟩ := (stepS_eq_some_iff N T _ _).1 h
  have hs : s' < T.q := hT.2.1 _ _ _ _ hact
  have hb : ∀ i, mvp (m i) (c.2 i).val < N + 1 := fun i => by
    have := mvp_le_nat (m i) (c.2 i).val N (Nat.lt_succ_iff.1 (c.2 i).isLt) (hL i).2
    omega
  exact ⟨(⟨s', hs⟩, fun i => ⟨_, hb i⟩), rfl⟩

open Classical in
/-- The successor of a vertex in the configuration graph. -/
noncomputable def succV {T : Tab k} (N : ℕ) (c : Vtx k T N) : Option (Vtx k T N) :=
  if h : ∃ d : Vtx k T N, stepS N T (cfgV c) = some (cfgV d) then some (Classical.choose h)
  else none

theorem succV_eq_some {T : Tab k} {N : ℕ} {c d : Vtx k T N} :
    succV N c = some d ↔ stepS N T (cfgV c) = some (cfgV d) := by
  unfold succV
  by_cases h : ∃ d : Vtx k T N, stepS N T (cfgV c) = some (cfgV d)
  · rw [dite_eq_left h]
    have hs := Classical.choose_spec h
    constructor
    · intro e
      have e' : Classical.choose h = d := Option.some.inj e
      rw [← e']
      exact hs
    · intro e
      rw [hs] at e
      exact congrArg some (cfgV_inj (Option.some.inj e))
  · rw [dite_eq_right h]
    constructor
    · intro e
      cases e
    · intro e
      exact absurd ⟨d, e⟩ h

theorem succV_eq_none {T : Tab k} (hT : TabOk T) {N : ℕ} {c : Vtx k T N} :
    succV N c = none ↔ stepS N T (cfgV c) = none := by
  constructor
  · intro h
    cases hs : stepS N T (cfgV c) with
    | none => rfl
    | some c' =>
        obtain ⟨d, hd⟩ := step_range hT c hs
        have := succV_eq_some.2 (show stepS N T (cfgV c) = some (cfgV d) by rw [hd, hs])
        rw [h] at this
        cases this
  · intro h
    unfold succV
    rw [dite_eq_right]
    rintro ⟨d, hd⟩
    rw [h] at hd
    cases hd

theorem port_cancel (s s' j j' : ℕ) (hj : j < 3 ^ k) (hj' : j' < 3 ^ k)
    (h : s * 3 ^ k + j = s' * 3 ^ k + j') : s = s' ∧ j = j' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · have := Nat.mul_le_mul_right (3 ^ k) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · subst heq
    omega
  · have := Nat.mul_le_mul_right (3 ^ k) (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    omega

/-- The numerical view of a vertex. -/
def viewV {T : Tab k} {N : ℕ} (y : Vtx k T N) : Fin k → Fin 3 :=
  fun i => vw N (y.2 i).val

/-- The port of a vertex: its state and its view. -/
def portOf {T : Tab k} {N : ℕ} (y : Vtx k T N) : Fin (T.q * 3 ^ k) :=
  ⟨y.1.val * 3 ^ k + viewIdx (viewV y), by
    have h1 := viewIdx_lt k (viewV y)
    have h2 := Nat.mul_le_mul_right (3 ^ k) (Nat.succ_le_of_lt y.1.isLt)
    rw [Nat.succ_mul] at h2
    omega⟩

theorem portOf_inj {T : Tab k} {N : ℕ} {y y' : Vtx k T N} (h : portOf y = portOf y') :
    y.1 = y'.1 ∧ viewV y = viewV y' := by
  have h1 : y.1.val * 3 ^ k + viewIdx (viewV y) = y'.1.val * 3 ^ k + viewIdx (viewV y') :=
    congrArg Fin.val h
  obtain ⟨e1, e2⟩ := port_cancel _ _ _ _ (viewIdx_lt k _) (viewIdx_lt k _) h1
  exact ⟨Fin.ext e1, viewIdx_inj k e2⟩

/-- Determinism: a vertex is determined by its successor and its port. -/
theorem pred_unique {T : Tab k} {N : ℕ} {x y y' : Vtx k T N}
    (h : succV N y = some x) (h' : succV N y' = some x) (hp : portOf y = portOf y') :
    y = y' := by
  obtain ⟨hs, hv⟩ := portOf_inj hp
  obtain ⟨s1, m1, ha1, hL1, hc1⟩ := (stepS_eq_some_iff N T _ _).1 (succV_eq_some.1 h)
  obtain ⟨s2, m2, ha2, hL2, hc2⟩ := (stepS_eq_some_iff N T _ _).1 (succV_eq_some.1 h')
  have ha1' : T.act y.1.val (viewV y) = some (s1, m1) := ha1
  have ha2' : T.act y'.1.val (viewV y') = some (s2, m2) := ha2
  rw [hs, hv] at ha1'
  rw [ha1'] at ha2'
  have e := Option.some.inj ha2'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hpos := congrArg Prod.snd (hc1.symm.trans hc2)
  refine Prod.ext hs (funext fun i => Fin.ext ?_)
  exact mvp_inj (m1 i) _ _ (hL1 i).1 (hL2 i).1 (congrFun hpos i)

open Classical in
/-- The child of `x` at port `i`: the predecessor with that port, when it exists. -/
noncomputable def childV {T : Tab k} (N : ℕ) (x : Vtx k T N) (i : Fin (T.q * 3 ^ k)) :
    Option (Vtx k T N) :=
  if h : ∃ y : Vtx k T N, succV N y = some x ∧ portOf y = i then some (Classical.choose h)
  else none

/-- The configuration graph of a table as a port graph. -/
noncomputable def cfgGraph (T : Tab k) (N : ℕ) : PortDFS.PortGraph (Vtx k T N) (T.q * 3 ^ k) where
  succ := succV N
  child := childV N
  up := fun y => (succV N y).map (fun x => (x, portOf y))
  port_iff := by
    intro x i y
    have hup : (succV N y).map (fun x => (x, portOf y)) = some (x, i) ↔
        succV N y = some x ∧ portOf y = i := by
      cases hs : succV N y with
      | none => simp
      | some z =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    rw [hup]
    unfold childV
    by_cases h : ∃ y : Vtx k T N, succV N y = some x ∧ portOf y = i
    · rw [dite_eq_left h]
      have hs := Classical.choose_spec h
      constructor
      · intro e
        have e' : Classical.choose h = y := Option.some.inj e
        rw [← e']
        exact hs
      · intro e
        exact congrArg some (pred_unique hs.1 e.1 (hs.2.trans e.2.symm))
    · rw [dite_eq_right h]
      constructor
      · intro e
        cases e
      · intro e
        exact absurd ⟨y, e⟩ h
  succ_up := by
    intro y
    cases hs : succV N y <;> simp

theorem cfgGraph_succ (T : Tab k) (N : ℕ) : (cfgGraph T N).succ = succV N := rfl

theorem iter_run {T : Tab k} {N : ℕ} (n : ℕ) :
    ∀ x y : Vtx k T N, (cfgGraph T N).iter n x = some y →
      runS N T (cfgV x) n = some (cfgV y) := by
  induction n with
  | zero =>
      intro x y h
      have e : x = y := Option.some.inj h
      subst e
      rfl
  | succ n ih =>
      intro x y h
      change ((cfgGraph T N).iter n x).bind (cfgGraph T N).succ = some y at h
      cases hr : (cfgGraph T N).iter n x with
      | none => rw [hr] at h; cases h
      | some z =>
          rw [hr] at h
          have h' : succV N z = some y := h
          rw [runS_last, ih x z hr]
          exact succV_eq_some.1 h'

theorem run_iter {T : Tab k} (hT : TabOk T) {N : ℕ} (n : ℕ) :
    ∀ (x : Vtx k T N) (c : Cfg k), runS N T (cfgV x) n = some c →
      ∃ y : Vtx k T N, (cfgGraph T N).iter n x = some y ∧ cfgV y = c := by
  induction n with
  | zero =>
      intro x c h
      exact ⟨x, rfl, Option.some.inj h.symm ▸ rfl⟩
  | succ n ih =>
      intro x c h
      rw [runS_last] at h
      cases hr : runS N T (cfgV x) n with
      | none => rw [hr] at h; cases h
      | some c1 =>
          rw [hr] at h
          have h' : stepS N T c1 = some c := h
          obtain ⟨z, hz, hzc⟩ := ih x c1 hr
          subst hzc
          obtain ⟨d, hd⟩ := step_range hT z h'
          subst hd
          refine ⟨d, ?_, rfl⟩
          change ((cfgGraph T N).iter n x).bind (cfgGraph T N).succ = some d
          rw [hz]
          exact succV_eq_some.2 h'

/-- The unique blocked root of the drained table: the draining state with every head at the
left marker. -/
def rootV (t : Tab k) (N : ℕ) : Vtx k (tbar t) N :=
  (⟨t.q, Nat.lt_succ_self _⟩, fun _ => 0)

/-- The start vertex: state zero, every head on the first cell. -/
def startV (t : Tab k) {N : ℕ} (hN : 1 ≤ N) : Vtx k (tbar t) N :=
  (⟨0, Nat.succ_pos _⟩, fun _ => ⟨1, by omega⟩)

theorem cfgV_root (t : Tab k) (N : ℕ) : cfgV (rootV t N) = (t.q, fun _ => 0) := rfl

theorem cfgV_start (t : Tab k) {N : ℕ} (hN : 1 ≤ N) :
    cfgV (startV t hN) = (0, fun _ => 1) := rfl

theorem root_blocked {t : Tab k} (ht : TabOk t) (N : ℕ) :
    (cfgGraph (tbar t) N).succ (rootV t N) = none := by
  rw [cfgGraph_succ, succV_eq_none (tbar_ok ht), cfgV_root, stepS_tbar_drain, ite_eq_left]
  exact fun _ => rfl

/-- Acceptance of a table is reachability of the root of its drained configuration graph. -/
theorem accept_iff_basin {t : Tab k} (ht : TabOk t) {N : ℕ} (hN : 1 ≤ N) :
    AccTab N t ↔ startV t hN ∈ (cfgGraph (tbar t) N).Basin (rootV t N) := by
  rw [accTab_iff_reach hN ht]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy, hyc⟩ := run_iter (tbar_ok ht) n (startV t hN) _
      (by rw [cfgV_start]; exact hn)
    refine ⟨n, ?_⟩
    have : y = rootV t N := cfgV_inj (by rw [hyc, cfgV_root])
    rw [hy, this]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := iter_run n _ _ hn
    rw [cfgV_start, cfgV_root] at this
    exact this

end Agafonov.Holzer.Diag
