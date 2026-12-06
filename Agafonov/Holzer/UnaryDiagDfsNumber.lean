module
public import Agafonov.Holzer.UnaryDiagTotal
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Arithmetic numbering of the reverse-search control (Holzer, Theorem 17)

The distinguished states start at zero. The other states occupy consecutive
intervals and the two port intervals are numbered in row-major order.
-/

namespace Agafonov.Holzer.Diag

/-- First index of a scan state. -/
def dfsScanBase (Q : ℕ) : ℕ := (3 + Q) + Q

/-- First index of a probe state. -/
def dfsProbeBase (Q b : ℕ) : ℕ := dfsScanBase Q + Q * (b + 1)

/-- Number of states in the arithmetic numbering of the reverse search. -/
def dfsNumberSize (Q b : ℕ) : ℕ := dfsProbeBase Q b + Q * b

theorem dfsNumberSize_eq (Q b : ℕ) :
    dfsNumberSize Q b = 3 + 3 * Q + 2 * Q * b := by
  unfold dfsNumberSize dfsProbeBase dfsScanBase
  ring

theorem rowNumber_lt {m n : ℕ} (s : Fin m) (j : Fin n) :
    s.val * n + j.val < m * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt s.isLt)
  rw [Nat.succ_mul] at h
  have hj := j.isLt
  omega

private theorem rowNumber_div {m n : ℕ} (s : Fin m) (j : Fin n) :
    (s.val * n + j.val) / n = s.val := by
  have hn : 0 < n := Nat.zero_le j.val |>.trans_lt j.isLt
  rw [show s.val * n + j.val = j.val + n * s.val by ac_rfl,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theorem rowNumber_mod {m n : ℕ} (s : Fin m) (j : Fin n) :
    (s.val * n + j.val) % n = j.val := by
  rw [show s.val * n + j.val = j.val + n * s.val by ac_rfl,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem rowNumber_split (p d : ℕ) : p / d * d + p % d = p := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p d

/-- The arithmetic index of a reverse-search control state. -/
def dfsStateNumber {Q b : ℕ} : DState Q b → Fin (dfsNumberSize Q b)
  | .init => ⟨0, by unfold dfsNumberSize dfsProbeBase dfsScanBase; omega⟩
  | .yes => ⟨1, by unfold dfsNumberSize dfsProbeBase dfsScanBase; omega⟩
  | .no => ⟨2, by unfold dfsNumberSize dfsProbeBase dfsScanBase; omega⟩
  | .enter s => ⟨3 + s.val, by
      have hs := s.isLt
      unfold dfsNumberSize dfsProbeBase dfsScanBase
      omega⟩
  | .testL s => ⟨3 + Q + s.val, by
      have hs := s.isLt
      unfold dfsNumberSize dfsProbeBase dfsScanBase
      omega⟩
  | .scan s j => ⟨dfsScanBase Q + (s.val * (b + 1) + j.val), by
      have h := rowNumber_lt s j
      unfold dfsNumberSize dfsProbeBase
      omega⟩
  | .probe s j => ⟨dfsProbeBase Q b + (s.val * b + j.val), by
      have h := rowNumber_lt s j
      unfold dfsNumberSize
      omega⟩

@[simp] theorem dfsStateNumber_init (Q b : ℕ) :
    (dfsStateNumber (DState.init : DState Q b)).val = 0 := rfl

/-- Invert the arithmetic numbering using interval tests and Euclidean division. -/
def dfsStateDecode {Q b : ℕ} (i : Fin (dfsNumberSize Q b)) : DState Q b :=
  if h₀ : i.val = 0 then .init
  else if h₁ : i.val = 1 then .yes
  else if h₂ : i.val = 2 then .no
  else if he : i.val < 3 + Q then .enter ⟨i.val - 3, by omega⟩
  else if ht : i.val < dfsScanBase Q then .testL ⟨i.val - (3 + Q), by
    unfold dfsScanBase at ht
    omega⟩
  else if hs : i.val < dfsProbeBase Q b then
    let p := i.val - dfsScanBase Q
    have hp : p < Q * (b + 1) := by
      unfold p
      unfold dfsProbeBase at hs
      omega
    .scan ⟨p / (b + 1), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      ⟨p % (b + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  else
    let p := i.val - dfsProbeBase Q b
    have hi := i.isLt
    have hp : p < Q * b := by
      unfold p
      unfold dfsNumberSize at hi
      omega
    have hb : 0 < b := by
      cases b with
      | zero => simp at hp
      | succ b => exact Nat.succ_pos b
    .probe ⟨p / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      ⟨p % b, Nat.mod_lt _ hb⟩

theorem dfsStateNumber_decode {Q b : ℕ} (i : Fin (dfsNumberSize Q b)) :
    dfsStateNumber (dfsStateDecode i) = i := by
  apply Fin.ext
  unfold dfsStateDecode
  split
  · exact ‹i.val = 0›.symm
  split
  · exact ‹i.val = 1›.symm
  split
  · exact ‹i.val = 2›.symm
  split
  · change 3 + (i.val - 3) = i.val
    omega
  split
  · change (3 + Q) + (i.val - (3 + Q)) = i.val
    omega
  split
  · change dfsScanBase Q + ((i.val - dfsScanBase Q) / (b + 1) * (b + 1) +
      (i.val - dfsScanBase Q) % (b + 1)) = i.val
    rw [rowNumber_split]
    omega
  · change dfsProbeBase Q b + ((i.val - dfsProbeBase Q b) / b * b +
      (i.val - dfsProbeBase Q b) % b) = i.val
    rw [rowNumber_split]
    omega

theorem dfsStateDecode_number {Q b : ℕ} (c : DState Q b) :
    dfsStateDecode (dfsStateNumber c) = c := by
  have aux (i : Fin (dfsNumberSize Q b)) (d : DState Q b)
      (hi : i = dfsStateNumber d) : dfsStateDecode i = d := by
    cases d with
    | init => exact (congrArg dfsStateDecode hi).trans rfl
    | yes => exact (congrArg dfsStateDecode hi).trans rfl
    | no => exact (congrArg dfsStateDecode hi).trans rfl
    | enter s =>
        have hval : i.val = 3 + s.val := congrArg Fin.val hi
        have hs := s.isLt
        have h₀ : i.val ≠ 0 := by omega
        have h₁ : i.val ≠ 1 := by omega
        have h₂ : i.val ≠ 2 := by omega
        have he : i.val < 3 + Q := by omega
        unfold dfsStateDecode
        rw [dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂, dite_eq_left he]
        apply congrArg DState.enter
        apply Fin.ext
        change i.val - 3 = s.val
        omega
    | testL s =>
        have hval : i.val = 3 + Q + s.val := congrArg Fin.val hi
        have hs := s.isLt
        have h₀ : i.val ≠ 0 := by omega
        have h₁ : i.val ≠ 1 := by omega
        have h₂ : i.val ≠ 2 := by omega
        have he : ¬i.val < 3 + Q := by omega
        have ht : i.val < dfsScanBase Q := by unfold dfsScanBase; omega
        unfold dfsStateDecode
        rw [dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂,
          dite_eq_right he, dite_eq_left ht]
        apply congrArg DState.testL
        apply Fin.ext
        change i.val - (3 + Q) = s.val
        omega
    | scan s j =>
        have hval : i.val = dfsScanBase Q + (s.val * (b + 1) + j.val) :=
          congrArg Fin.val hi
        have hp := rowNumber_lt s j
        have h₀ : i.val ≠ 0 := by unfold dfsScanBase at hval; omega
        have h₁ : i.val ≠ 1 := by unfold dfsScanBase at hval; omega
        have h₂ : i.val ≠ 2 := by unfold dfsScanBase at hval; omega
        have he : ¬i.val < 3 + Q := by unfold dfsScanBase at hval; omega
        have ht : ¬i.val < dfsScanBase Q := by omega
        have hs : i.val < dfsProbeBase Q b := by unfold dfsProbeBase; omega
        unfold dfsStateDecode
        rw [dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂,
          dite_eq_right he, dite_eq_right ht, dite_eq_left hs]
        apply congrArg₂ DState.scan
        · apply Fin.ext
          change (i.val - dfsScanBase Q) / (b + 1) = s.val
          rw [hval, Nat.add_sub_cancel_left]
          exact rowNumber_div s j
        · apply Fin.ext
          change (i.val - dfsScanBase Q) % (b + 1) = j.val
          rw [hval, Nat.add_sub_cancel_left]
          exact rowNumber_mod s j
    | probe s j =>
        have hval : i.val = dfsProbeBase Q b + (s.val * b + j.val) :=
          congrArg Fin.val hi
        have h₀ : i.val ≠ 0 := by unfold dfsProbeBase dfsScanBase at hval; omega
        have h₁ : i.val ≠ 1 := by unfold dfsProbeBase dfsScanBase at hval; omega
        have h₂ : i.val ≠ 2 := by unfold dfsProbeBase dfsScanBase at hval; omega
        have he : ¬i.val < 3 + Q := by unfold dfsProbeBase dfsScanBase at hval; omega
        have ht : ¬i.val < dfsScanBase Q := by unfold dfsProbeBase at hval; omega
        have hs : ¬i.val < dfsProbeBase Q b := by omega
        unfold dfsStateDecode
        rw [dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂,
          dite_eq_right he, dite_eq_right ht, dite_eq_right hs]
        apply congrArg₂ DState.probe
        · apply Fin.ext
          change (i.val - dfsProbeBase Q b) / b = s.val
          rw [hval, Nat.add_sub_cancel_left]
          exact rowNumber_div s j
        · apply Fin.ext
          change (i.val - dfsProbeBase Q b) % b = j.val
          rw [hval, Nat.add_sub_cancel_left]
          exact rowNumber_mod s j
  exact aux _ _ rfl

/-- The explicit bijection between reverse-search controls and their indices. -/
def dfsNumberEquiv (Q b : ℕ) : DState Q b ≃ Fin (dfsNumberSize Q b) where
  toFun := dfsStateNumber
  invFun := dfsStateDecode
  left_inv := dfsStateDecode_number
  right_inv := dfsStateNumber_decode

open Agafonov.Holzer.Sim

section CtlNumbering

variable {k m : ℕ} {C : Type}

/-- Form a table using a supplied numbering of its finite control. -/
def numberedCtlTab (D : Ctl k C) (number : C ≃ Fin m) : Tab k where
  q := m
  act s v := if hs : s < m then
    (D.act (number.symm ⟨s, hs⟩) v).map (fun p => ((number p.1).val, p.2))
    else none
  fin s := if hs : s < m then D.fin (number.symm ⟨s, hs⟩) else false

/-- Preserve the position vector when numbering a control configuration. -/
def numberedCtlCfg (number : C ≃ Fin m) (c : C × (Fin k → ℕ)) : Cfg k :=
  ((number c.1).val, c.2)

theorem numberedCtlTab_act (D : Ctl k C) (number : C ≃ Fin m)
    (c : C) (v : Fin k → Fin 3) :
    (numberedCtlTab D number).act (number c).val v =
      (D.act c v).map (fun p => ((number p.1).val, p.2)) := by
  change (if hs : (number c).val < m then _ else _) = _
  rw [dite_eq_left (number c).isLt]
  exact congrArg (fun d => (D.act d v).map (fun p => ((number p.1).val, p.2)))
    (number.symm_apply_apply c)

theorem numberedCtlTab_fin (D : Ctl k C) (number : C ≃ Fin m) (c : C) :
    (numberedCtlTab D number).fin (number c).val = D.fin c := by
  change (if hs : (number c).val < m then _ else _) = _
  rw [dite_eq_left (number c).isLt]
  exact congrArg D.fin (number.symm_apply_apply c)

theorem numberedCtlTab_ok (D : Ctl k C) (number : C ≃ Fin m) (c₀ : C) :
    TabOk (numberedCtlTab D number) := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (number c₀).isLt, ?_, ?_⟩
  · intro s v s' moves ha
    change (if hs : s < m then _ else _) = some (s', moves) at ha
    by_cases hs : s < m
    · rw [dite_eq_left hs] at ha
      cases h : D.act (number.symm ⟨s, hs⟩) v with
      | none => rw [h] at ha; cases ha
      | some a =>
          rw [h] at ha
          have hstate := congrArg Prod.fst (Option.some.inj ha)
          change (number a.1).val = s' at hstate
          change s' < m
          rw [← hstate]
          exact (number a.1).isLt
    · rw [dite_eq_right hs] at ha
      cases ha
  · intro s hs v
    change m ≤ s at hs
    change (if hs' : s < m then _ else _) = none
    rw [dite_eq_right (Nat.not_lt_of_ge hs)]

theorem numberedCtl_step (D : Ctl k C) (number : C ≃ Fin m) (N : ℕ)
    (c : C × (Fin k → ℕ)) :
    stepS N (numberedCtlTab D number) (numberedCtlCfg number c) =
      (stepC N D c).map (numberedCtlCfg number) := by
  unfold stepS stepC
  change (match (numberedCtlTab D number).act (number c.1).val (fun i => vw N (c.2 i)) with
    | none => none
    | some (s', moves) =>
        if Legal N moves c.2 then some (s', fun i => mvp (moves i) (c.2 i)) else none) = _
  rw [numberedCtlTab_act]
  cases D.act c.1 (fun i => vw N (c.2 i)) with
  | none => rfl
  | some a =>
      obtain ⟨c', moves⟩ := a
      by_cases h : Legal N moves c.2
      · simp only [Option.map_some, ite_eq_left h]
        rfl
      · simp only [Option.map_some, ite_eq_right h]
        rfl

theorem numberedCtl_run (D : Ctl k C) (number : C ≃ Fin m) (N : ℕ)
    (c : C × (Fin k → ℕ)) (t : ℕ) :
    runS N (numberedCtlTab D number) (numberedCtlCfg number c) t =
      (runC N D c t).map (numberedCtlCfg number) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [runS_last, ih]
      change _ = (Option.bind (runC N D c t) (stepC N D)).map _
      cases runC N D c t with
      | none => rfl
      | some c' => exact numberedCtl_step D number N c'

/-- A start-preserving numbering transports blocking runs and their final bits. -/
theorem numberedCtl_halt_iff (D : Ctl k C) (number : C ≃ Fin m) (c₀ : C)
    (h₀ : (number c₀).val = 0) (N : ℕ) (f : Bool) :
    (∃ t c, runC N D (c₀, fun _ => 1) t = some c ∧ stepC N D c = none ∧ D.fin c.1 = f) ↔
      ∃ t c, runS N (numberedCtlTab D number) (0, fun _ => 1) t = some c ∧
        stepS N (numberedCtlTab D number) c = none ∧ (numberedCtlTab D number).fin c.1 = f := by
  have hs : numberedCtlCfg (k := k) number (c₀, fun _ => 1) = (0, fun _ => 1) :=
    Prod.ext h₀ rfl
  rw [← hs]
  constructor
  · rintro ⟨t, c, hr, hb, hf⟩
    refine ⟨t, numberedCtlCfg number c, ?_, ?_, ?_⟩
    · rw [numberedCtl_run, hr]
      rfl
    · rw [numberedCtl_step, hb]
      rfl
    · exact (numberedCtlTab_fin D number c.1).trans hf
  · rintro ⟨t, c, hr, hb, hf⟩
    rw [numberedCtl_run] at hr
    cases ht : runC N D (c₀, fun _ => 1) t with
    | none => rw [ht] at hr; cases hr
    | some d =>
        rw [ht] at hr
        have hc : numberedCtlCfg number d = c := Option.some.inj hr
        subst c
        refine ⟨t, d, ht, ?_, (numberedCtlTab_fin D number d.1).symm.trans hf⟩
        rw [numberedCtl_step] at hb
        cases hx : stepC N D d with
        | none => rfl
        | some a => rw [hx] at hb; cases hb

end CtlNumbering

/-- The table totalization with explicitly numbered reverse-search states. -/
noncomputable def numberedTotalTab {k : ℕ} (t : Tab k) : Tab k :=
  numberedCtlTab (dfsCtl (tbar t) (rootS t)) (dfsNumberEquiv (tbar t).q ((tbar t).q * 3 ^ k))

theorem numberedTotalTab_spec {k : ℕ} {t : Tab k} (ht : TabOk t) :
    TabOk (numberedTotalTab t) ∧
      (∀ N, 1 ≤ N → (AccTab N (numberedTotalTab t) ↔ AccTab N t)) ∧
      (∀ N, 1 ≤ N → AccTab N (numberedTotalTab t) ∨ BlocksNon N (numberedTotalTab t)) := by
  let D := dfsCtl (tbar t) (rootS t)
  let number := dfsNumberEquiv (tbar t).q ((tbar t).q * 3 ^ k)
  have hacc (N : ℕ) := numberedCtl_halt_iff D number DState.init rfl N true
  have hblock (N : ℕ) := numberedCtl_halt_iff D number DState.init rfl N false
  refine ⟨numberedCtlTab_ok D number DState.init, fun N hN => ?_, fun N hN => ?_⟩
  · rw [accept_iff_basin ht hN]
    rcases dfs_dichotomy ht hN with ⟨hb, hrun⟩ | ⟨hb, hrun⟩
    · exact ⟨fun _ => hb, fun _ => (hacc N).1 hrun⟩
    · have hn : BlocksNon N (numberedTotalTab t) := (hblock N).1 hrun
      exact ⟨fun ha => (accTab_not_blocks N (numberedTotalTab t) ⟨ha, hn⟩).elim,
        fun hs => (hb hs).elim⟩
  · rcases dfs_dichotomy ht hN with ⟨_, hrun⟩ | ⟨_, hrun⟩
    · exact Or.inl ((hacc N).1 hrun)
    · exact Or.inr ((hblock N).1 hrun)


end Agafonov.Holzer.Diag
