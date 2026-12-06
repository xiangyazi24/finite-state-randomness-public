module
public import Agafonov.Holzer.UnaryDiagDfs
@[expose] public section

/-!
# The search machine simulates the search phases

Every phase of the stackless search of `TotalizePortDFS`, on the configuration graph of a
table, is simulated by finitely many steps of the search machine `dfsCtl`
(Holzer 2002, Theorem 17, totalization).
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim PortDFS

variable {k : ℕ}

/-- The start configuration: state zero, every head on the first cell. -/
def goalV (T : Tab k) (N : ℕ) (x : Vtx k T N) : Prop :=
  x.1.val = 0 ∧ ∀ j, (x.2 j).val = 1

instance (T : Tab k) (N : ℕ) : DecidablePred (goalV T N) := fun x => by
  unfold goalV
  infer_instance

/-- The head positions of a vertex. -/
def posV {T : Tab k} {N : ℕ} (x : Vtx k T N) : Fin k → ℕ := fun j => (x.2 j).val

/-- A port index clipped to the last value `b`. -/
def clipF (b j : ℕ) : Fin (b + 1) := ⟨min j b, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem clipF_eq {b j : ℕ} (h : j ≤ b) : clipF b j = ⟨j, Nat.lt_succ_of_le h⟩ :=
  Fin.ext (by show min j b = j; omega)

theorem clipF_ge {b j : ℕ} (h : b ≤ j) : clipF b j = clipF b b :=
  Fin.ext (by show min j b = min b b; omega)

theorem clipF_zero (b : ℕ) : clipF b 0 = 0 := Fin.ext (by simp [clipF])

theorem reachC_of_act' {C : Type} [Fintype C] {N : ℕ} {D : Ctl k C} {c c' : C}
    {p q : Fin k → ℕ} {m : Fin k → Fin 3}
    (hact : D.act c (fun i => vw N (p i)) = some (c', m)) (hL : Legal N m p)
    (hq : ∀ i, q i = mvp (m i) (p i)) : ReachC N D (c, p) (c', q) := by
  have e : q = fun i => mvp (m i) (p i) := funext hq
  subst e
  exact reachC_of_act hact hL

theorem vw_ne_zero {N x : ℕ} (h : x ≠ 0) : vw N x ≠ 0 := fun e => h ((vw_eq_zero_iff N x).1 e)

theorem mvp_zero (x : ℕ) : mvp (0 : Fin 3) x = x - 1 := by
  unfold mvp
  have : (0 : Fin 3).val = 0 := rfl
  omega

theorem mvp_two (x : ℕ) : mvp (2 : Fin 3) x = x + 1 := by
  unfold mvp
  have : (2 : Fin 3).val = 2 := rfl
  omega

theorem mvp_negM (m : Fin 3) {a b : ℕ} (h : b + m.val = a + 1) : b = mvp (2 - m) a := by
  have h1 := sub_two_val m
  have h2 := m.isLt
  unfold mvp
  omega

theorem mvp_back (m : Fin 3) {a b : ℕ} (h : b + m.val = a + 1) : a = mvp m b := by
  unfold mvp
  omega

theorem legal_left {N : ℕ} {p : Fin k → ℕ} (h : ∀ i, p i ≠ 0) :
    Legal N (fun _ => (0 : Fin 3)) p :=
  fun i => ⟨fun _ => h i, fun e => by
    have e' : (0 : Fin 3) = 2 := e
    exact absurd e' (by decide)⟩

theorem legal_right {N : ℕ} {p : Fin k → ℕ} (h : ∀ i, p i ≠ N) :
    Legal N (fun _ => (2 : Fin 3)) p :=
  fun i => ⟨fun e => by
    have e' : (2 : Fin 3) = 0 := e
    exact absurd e' (by decide), fun _ => h i⟩

section

variable {T : Tab k} {N : ℕ} (rs : Fin T.q)

theorem dfsAct_enter (s : Fin T.q) (v : Fin k → Fin 3) :
    dfsAct T rs (.enter s) v =
      if s.val = 0 ∧ ∀ i, v i ≠ 0 then some (.testL s, fun _ => 0)
      else some (.scan s 0, fun _ => 1) := rfl

theorem dfsAct_testL (s : Fin T.q) (v : Fin k → Fin 3) :
    dfsAct T rs (.testL s) v =
      if ∀ i, v i = 0 then some (.yes, fun _ => 1) else some (.scan s 0, fun _ => 2) := rfl

theorem dfsAct_scanP (s : Fin T.q) (i : Fin (T.q * 3 ^ k)) (v : Fin k → Fin 3) :
    dfsAct T rs (.scan s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) v = actScan T s i v := by
  show (if h : i.val < T.q * 3 ^ k then actScan T s ⟨i.val, h⟩ v else actEnd T s v) = _
  rw [dite_eq_left i.isLt]

theorem dfsAct_endP (s : Fin T.q) (v : Fin k → Fin 3) :
    dfsAct T rs (.scan s ⟨T.q * 3 ^ k, Nat.lt_succ_self _⟩) v = actEnd T s v := by
  show (if h : T.q * 3 ^ k < T.q * 3 ^ k then actScan T s ⟨T.q * 3 ^ k, h⟩ v
    else actEnd T s v) = _
  rw [dite_eq_right (Nat.lt_irrefl _)]

theorem dfsAct_probe (s : Fin T.q) (i : Fin (T.q * 3 ^ k)) (v : Fin k → Fin 3) :
    dfsAct T rs (.probe s i) v = actProbe T s i v := rfl

theorem reach_dfs {c c' : DState T.q (T.q * 3 ^ k)} {p q : Fin k → ℕ} {m : Fin k → Fin 3}
    (hact : dfsAct T rs c (fun i => vw N (p i)) = some (c', m)) (hL : Legal N m p)
    (hq : ∀ i, q i = mvp (m i) (p i)) : ReachC N (dfsCtl T rs) (c, p) (c', q) :=
  reachC_of_act' (D := dfsCtl T rs) hact hL hq

theorem enter_goal (x : Vtx k T N) (hg : goalV T N x) :
    ∃ p, ReachC N (dfsCtl T rs) (.enter x.1, posV x) (.yes, p) := by
  obtain ⟨h0, h1⟩ := hg
  have hne : ∀ i, viewV x i ≠ 0 := fun i => vw_ne_zero (by
    have h : (x.2 i).val = 1 := h1 i
    show (x.2 i).val ≠ 0
    omega)
  have hL : Legal N (fun _ => (0 : Fin 3)) (posV x) := legal_left (fun i => by
    have h : (x.2 i).val = 1 := h1 i
    show (x.2 i).val ≠ 0
    omega)
  have hc' : x.1.val = 0 ∧ ∀ i, vw N (posV x i) ≠ 0 := ⟨h0, hne⟩
  have s1 := reach_dfs rs (c := .enter x.1) (c' := .testL x.1) (p := posV x)
    (q := fun i => mvp (0 : Fin 3) (posV x i))
    (by rw [dfsAct_enter, ite_eq_left hc']) hL (fun _ => rfl)
  have hz : ∀ i, vw N (mvp (0 : Fin 3) (posV x i)) = 0 := fun i =>
    (vw_eq_zero_iff N _).2 (by
      rw [mvp_zero]
      have h : (x.2 i).val = 1 := h1 i
      show (x.2 i).val - 1 = 0
      omega)
  have s2 := reach_dfs rs (c := .testL x.1) (c' := .yes)
    (p := fun i => mvp (0 : Fin 3) (posV x i))
    (q := fun i => mvp (0 : Fin 3) (posV x i))
    (by rw [dfsAct_testL, ite_eq_left hz]) (legal_stay N _) (fun i => (mvp_stay _).symm)
  exact ⟨_, reachC_trans s1 s2⟩

theorem enter_notgoal (hN : 1 ≤ N) (x : Vtx k T N) (hg : ¬ goalV T N x) :
    ReachC N (dfsCtl T rs) (.enter x.1, posV x) (.scan x.1 0, posV x) := by
  by_cases hc : x.1.val = 0 ∧ ∀ i, viewV x i ≠ 0
  · have hpos : ∀ i, posV x i ≠ 0 := fun i h => hc.2 i ((vw_eq_zero_iff N _).2 h)
    have hc' : x.1.val = 0 ∧ ∀ i, vw N (posV x i) ≠ 0 := hc
    have s1 := reach_dfs rs (c := .enter x.1) (c' := .testL x.1) (p := posV x)
      (q := fun i => mvp (0 : Fin 3) (posV x i))
      (by rw [dfsAct_enter, ite_eq_left hc']) (legal_left hpos) (fun _ => rfl)
    have hnot : ¬ ∀ i, vw N (mvp (0 : Fin 3) (posV x i)) = 0 := by
      intro hall
      apply hg
      refine ⟨hc.1, fun i => ?_⟩
      have h1 := (vw_eq_zero_iff N _).1 (hall i)
      rw [mvp_zero] at h1
      have h3 : (x.2 i).val - 1 = 0 := h1
      have h4 : (x.2 i).val ≠ 0 := hpos i
      omega
    have hLr : Legal N (fun _ => (2 : Fin 3)) (fun i => mvp (0 : Fin 3) (posV x i)) := by
      apply legal_right
      intro i h
      have h1 := (x.2 i).isLt
      have h2 : (x.2 i).val ≠ 0 := hpos i
      have h3 : (x.2 i).val - 1 = N := by
        have h' : mvp (0 : Fin 3) (posV x i) = N := h
        rw [mvp_zero] at h'
        exact h'
      omega
    have s2 := reach_dfs rs (c := .testL x.1) (c' := .scan x.1 0)
      (p := fun i => mvp (0 : Fin 3) (posV x i)) (q := posV x)
      (by rw [dfsAct_testL, ite_eq_right hnot]) hLr (fun i => by
        show (x.2 i).val = mvp (2 : Fin 3) (mvp (0 : Fin 3) (posV x i))
        rw [mvp_zero, mvp_two]
        have h2 : (x.2 i).val ≠ 0 := hpos i
        show (x.2 i).val = (x.2 i).val - 1 + 1
        omega)
    exact reachC_trans s1 s2
  · have hc' : ¬ (x.1.val = 0 ∧ ∀ i, vw N (posV x i) ≠ 0) := hc
    exact reach_dfs rs (c := .enter x.1) (c' := .scan x.1 0) (p := posV x) (q := posV x)
      (by rw [dfsAct_enter, ite_eq_right hc']) (legal_stay N _) (fun i => (mvp_stay _).symm)

theorem scan_probe (hN : 1 ≤ N) (x y : Vtx k T N) (i : Fin (T.q * 3 ^ k)) (m : Fin k → Fin 3)
    (ha : T.act (i.val / 3 ^ k) (viewOfIdx k (i.val % 3 ^ k)) = some (x.1.val, m))
    (hv0 : viewLegal (viewOfIdx k (i.val % 3 ^ k)) m)
    (hleg : viewLegal (viewV x) (negM m))
    (hpos : ∀ j, (y.2 j).val + (m j).val = (x.2 j).val + 1) :
    ReachC N (dfsCtl T rs) (.scan x.1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, posV x)
      (.probe x.1 i, posV y) := by
  have hcond : x.1.val = x.1.val ∧ viewLegal (viewOfIdx k (i.val % 3 ^ k)) m ∧
      viewLegal (viewV x) (negM m) := ⟨rfl, hv0, hleg⟩
  have hact : dfsAct T rs (.scan x.1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (viewV x) =
      some (.probe x.1 i, negM m) := by
    rw [dfsAct_scanP]
    unfold actScan
    rw [ha]
    exact ite_eq_left hcond
  exact reach_dfs rs (p := posV x) (q := posV y) hact
    ((legal_iff_viewLegal hN _ _).2 hleg) (fun j => mvp_negM (m j) (hpos j))

theorem scan_some (hN : 1 ≤ N) (x y : Vtx k T N) (i : Fin (T.q * 3 ^ k))
    (hc : childV N x i = some y) :
    ReachC N (dfsCtl T rs) (.scan x.1 (clipF _ i.val), posV x) (.enter y.1, posV y) := by
  obtain ⟨m, ha, hv0, hy1, hpos, hy2⟩ := (child_iff hN).1 hc
  rw [clipF_eq i.isLt.le]
  have s1 := scan_probe rs hN x y i m ha hv0 (legal_negM hN hpos) hpos
  have hact : dfsAct T rs (.probe x.1 i) (viewV y) = some (.enter y.1, fun _ => 1) := by
    rw [dfsAct_probe]
    unfold actProbe
    rw [ite_eq_left hy2]
    have e : (⟨i.val / 3 ^ k, portA_lt i⟩ : Fin T.q) = y.1 := Fin.ext hy1.symm
    rw [e]
  exact reachC_trans s1 (reach_dfs rs (p := posV y) (q := posV y) hact (legal_stay N _)
    (fun j => (mvp_stay _).symm))

theorem scan_none (hN : 1 ≤ N) (x : Vtx k T N) (i : Fin (T.q * 3 ^ k))
    (hc : childV N x i = none) :
    ReachC N (dfsCtl T rs) (.scan x.1 (clipF _ i.val), posV x)
      (.scan x.1 (clipF _ (i.val + 1)), posV x) := by
  rw [clipF_eq i.isLt.le, clipF_eq (Nat.succ_le_of_lt i.isLt)]
  by_cases hG : ∃ m, T.act (i.val / 3 ^ k) (viewOfIdx k (i.val % 3 ^ k)) = some (x.1.val, m) ∧
      viewLegal (viewOfIdx k (i.val % 3 ^ k)) m ∧ viewLegal (viewV x) (negM m)
  · obtain ⟨m, ha, hv0, hleg⟩ := hG
    obtain ⟨y, hy1, hy⟩ := exists_pred_pos hN x m ⟨i.val / 3 ^ k, portA_lt i⟩ hleg
    have hne : ¬ viewV y = viewOfIdx k (i.val % 3 ^ k) := fun heq => by
      have hy1' : y.1.val = i.val / 3 ^ k := congrArg Fin.val hy1
      have hcc : childV N x i = some y := (child_iff hN).2 ⟨m, ha, hv0, hy1', hy, heq⟩
      rw [hc] at hcc
      cases hcc
    have hact : dfsAct T rs (.probe x.1 i) (viewV y) =
        some (.scan x.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, m) := by
      rw [dfsAct_probe]
      unfold actProbe
      simp only [ite_eq_right hne, ha]
    have hL : Legal N m (posV y) := fun j => by
      have h3 : (y.2 j).val + (m j).val = (x.2 j).val + 1 := hy j
      have h4 := (x.2 j).isLt
      constructor
      · intro h0
        have h5 : (m j).val = 0 := by rw [h0]; rfl
        show (y.2 j).val ≠ 0
        omega
      · intro h2
        have h5 : (m j).val = 2 := by rw [h2]; rfl
        show (y.2 j).val ≠ N
        omega
    exact reachC_trans (scan_probe rs hN x y i m ha hv0 hleg hy)
      (reach_dfs rs (p := posV y) (q := posV x) hact hL (fun j => mvp_back (m j) (hy j)))
  · have hact : dfsAct T rs (.scan x.1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (viewV x) =
        some (.scan x.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, fun _ => 1) := by
      rw [dfsAct_scanP]
      unfold actScan
      rcases hm : T.act (i.val / 3 ^ k) (viewOfIdx k (i.val % 3 ^ k)) with _ | ⟨s', m⟩
      · rfl
      · have hn : ¬ (s' = x.1.val ∧ viewLegal (viewOfIdx k (i.val % 3 ^ k)) m ∧
            viewLegal (viewV x) (negM m)) := fun h =>
          hG ⟨m, by rw [hm, h.1], h.2.1, h.2.2⟩
        exact ite_eq_right hn
    exact reach_dfs rs (p := posV x) (q := posV x) hact (legal_stay N _)
      (fun j => (mvp_stay _).symm)

theorem end_some (hN : 1 ≤ N) (x z : Vtx k T N) (hs : succV N x = some z) :
    ReachC N (dfsCtl T rs) (.scan x.1 (clipF _ (T.q * 3 ^ k)), posV x)
      (.scan z.1 (clipF _ ((portOf x).val + 1)), posV z) := by
  obtain ⟨s', m, ha, hL, hc⟩ := (stepS_eq_some_iff N T _ _).1 (succV_eq_some.1 hs)
  have ha' : T.act x.1.val (viewV x) = some (s', m) := ha
  have hz1 : z.1.val = s' := congrArg Prod.fst hc
  have hz2 : ∀ j, (z.2 j).val = mvp (m j) (x.2 j).val :=
    fun j => congrFun (congrArg Prod.snd hc) j
  have hv : viewLegal (viewV x) m := (legal_iff_viewLegal hN m _).1 hL
  have hh : s' < T.q ∧ viewLegal (viewV x) m := ⟨lt_of_eq_of_lt hz1.symm z.1.isLt, hv⟩
  rw [clipF_eq (Nat.le_refl _), clipF_eq (Nat.succ_le_of_lt (portOf x).isLt)]
  have hact : dfsAct T rs (.scan x.1 ⟨T.q * 3 ^ k, Nat.lt_succ_self _⟩) (viewV x) =
      some (.scan ⟨s', hh.1⟩ ⟨x.1.val * 3 ^ k + viewIdx (viewV x) + 1,
        Nat.succ_lt_succ (portNum_lt x.1 (viewV x))⟩, m) := by
    rw [dfsAct_endP]
    unfold actEnd
    rw [ha']
    exact dite_eq_left hh
  have e : (⟨s', hh.1⟩ : Fin T.q) = z.1 := Fin.ext hz1.symm
  rw [e] at hact
  exact reach_dfs rs (p := posV x) (q := posV z) hact hL hz2

theorem end_none (hT : TabOk T) (hN : 1 ≤ N) (x : Vtx k T N) (hs : succV N x = none) :
    ∃ p, ReachC N (dfsCtl T rs) (.scan x.1 (clipF _ (T.q * 3 ^ k)), posV x) (.no, p) := by
  have hs' : stepS N T (cfgV x) = none := (succV_eq_none hT).1 hs
  rw [clipF_eq (Nat.le_refl _)]
  have hact : dfsAct T rs (.scan x.1 ⟨T.q * 3 ^ k, Nat.lt_succ_self _⟩) (viewV x) =
      some (.no, fun _ => 1) := by
    rw [dfsAct_endP]
    unfold actEnd
    rcases hm : T.act x.1.val (viewV x) with _ | ⟨s', m⟩
    · rfl
    · have hneg : ¬ (s' < T.q ∧ viewLegal (viewV x) m) := fun hh => by
        have hs1 : stepS N T (cfgV x) = some (s', fun i => mvp (m i) (x.2 i).val) :=
          (stepS_eq_some_iff N T _ _).2 ⟨s', m, hm, (legal_iff_viewLegal hN m _).2 hh.2, rfl⟩
        rw [hs'] at hs1
        cases hs1
      exact dite_eq_right hneg
  exact ⟨posV x, reach_dfs rs (p := posV x) (q := posV x) hact (legal_stay N _)
    (fun j => (mvp_stay _).symm)⟩

/-- Relation between search phases and configurations of the search machine. -/
def PhRel (T : Tab k) (N : ℕ) :
    Phase (Vtx k T N) (T.q * 3 ^ k) → DState T.q (T.q * 3 ^ k) × (Fin k → ℕ) → Prop
  | .enter x, c => c = (.enter x.1, posV x)
  | .scan x j, c => c = (.scan x.1 (clipF _ j), posV x)
  | .found, c => c.1 = .yes
  | .exhausted, c => c.1 = .no

theorem up_none {x : Vtx k T N} (hs : succV N x = none) : (cfgGraph T N).up x = none := by
  show (succV N x).map (fun y => (y, portOf x)) = none
  simp only [hs, Option.map_none]

theorem up_some {x z : Vtx k T N} (hs : succV N x = some z) :
    (cfgGraph T N).up x = some (z, portOf x) := by
  show (succV N x).map (fun y => (y, portOf x)) = _
  simp only [hs, Option.map_some]

theorem sim_step (hT : TabOk T) (hN : 1 ≤ N) (p : Phase (Vtx k T N) (T.q * 3 ^ k))
    (c : DState T.q (T.q * 3 ^ k) × (Fin k → ℕ)) (h : PhRel T N p c) :
    ∃ c', ReachC N (dfsCtl T rs) c c' ∧
      PhRel T N (Phase.step (cfgGraph T N) (goalV T N) p) c' := by
  cases p with
  | enter x =>
    have h' : c = (.enter x.1, posV x) := h
    subst h'
    by_cases hg : goalV T N x
    · obtain ⟨q, hq⟩ := enter_goal rs x hg
      refine ⟨(.yes, q), hq, ?_⟩
      have e : Phase.step (cfgGraph T N) (goalV T N) (.enter x) = .found := by
        simp only [Phase.step, ite_eq_left hg]
      rw [e]
      exact rfl
    · refine ⟨_, enter_notgoal rs hN x hg, ?_⟩
      have e : Phase.step (cfgGraph T N) (goalV T N) (.enter x) = .scan x 0 := by
        simp only [Phase.step, ite_eq_right hg]
      rw [e]
      show (DState.scan x.1 0, posV x) = (DState.scan x.1 (clipF _ 0), posV x)
      rw [clipF_zero]
  | scan x j =>
    have h' : c = (.scan x.1 (clipF _ j), posV x) := h
    subst h'
    by_cases hj : j < T.q * 3 ^ k
    · have e := Phase.step_scan_port (cfgGraph T N) (goalV T N) x ⟨j, hj⟩
      cases hcv : childV N x ⟨j, hj⟩ with
      | some y =>
        have hc1 : (cfgGraph T N).child x ⟨j, hj⟩ = some y := hcv
        rw [hc1] at e
        have e2 : Phase.step (cfgGraph T N) (goalV T N) (.scan x j) = .enter y := e
        refine ⟨(.enter y.1, posV y), scan_some rs hN x y ⟨j, hj⟩ hcv, ?_⟩
        rw [e2]
        exact rfl
      | none =>
        have hc1 : (cfgGraph T N).child x ⟨j, hj⟩ = none := hcv
        rw [hc1] at e
        have e2 : Phase.step (cfgGraph T N) (goalV T N) (.scan x j) = .scan x (j + 1) := e
        refine ⟨(.scan x.1 (clipF _ (j + 1)), posV x), scan_none rs hN x ⟨j, hj⟩ hcv, ?_⟩
        rw [e2]
        exact rfl
    · have hj' : T.q * 3 ^ k ≤ j := Nat.le_of_not_lt hj
      rw [clipF_ge hj']
      rcases hs : succV N x with _ | z
      · obtain ⟨q, hq⟩ := end_none rs hT hN x hs
        refine ⟨(.no, q), hq, ?_⟩
        have e : Phase.step (cfgGraph T N) (goalV T N) (.scan x j) = .exhausted := by
          simp [Phase.step, hj, up_none hs]
        rw [e]
        exact rfl
      · refine ⟨_, end_some rs hN x z hs, ?_⟩
        have e : Phase.step (cfgGraph T N) (goalV T N) (.scan x j) =
            .scan z ((portOf x).val + 1) := by
          simp [Phase.step, hj, up_some hs]
        rw [e]
        exact rfl
  | found => exact ⟨c, reachC_refl _ _ _, h⟩
  | exhausted => exact ⟨c, reachC_refl _ _ _, h⟩

theorem sim_run (hT : TabOk T) (hN : 1 ≤ N) (n : ℕ) :
    ∀ (p : Phase (Vtx k T N) (T.q * 3 ^ k)) (c : DState T.q (T.q * 3 ^ k) × (Fin k → ℕ)),
      PhRel T N p c → ∃ c', ReachC N (dfsCtl T rs) c c' ∧
        PhRel T N (Phase.run (cfgGraph T N) (goalV T N) n p) c' := by
  induction n with
  | zero => exact fun p c h => ⟨c, reachC_refl _ _ _, h⟩
  | succ n ih =>
    intro p c h
    obtain ⟨c1, r1, h1⟩ := ih p c h
    obtain ⟨c2, r2, h2⟩ := sim_step rs hT hN _ c1 h1
    exact ⟨c2, reachC_trans r1 r2, h2⟩

theorem init_reach :
    ReachC N (dfsCtl T rs) (.init, fun _ => 1) (.enter rs, fun _ => 0) :=
  reach_dfs rs (p := fun _ => 1) (q := fun _ => 0) (m := fun _ => 0) rfl
    (legal_left (fun _ => one_ne_zero)) (fun _ => by
      have h := mvp_zero 1
      show (0 : ℕ) = mvp (0 : Fin 3) 1
      omega)

end

end Agafonov.Holzer.Diag
