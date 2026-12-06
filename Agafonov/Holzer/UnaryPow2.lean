module
public import Agafonov.Holzer.HeadRegisterTransfer
public import Agafonov.Holzer.HeadDigitMotion
public import Agafonov.Holzer.HeadExecShape
public import Agafonov.Holzer.UnaryHeadProg
@[expose] public section

/-!
# A two-head deterministic recognizer of the lengths 2^r - 1

Holzer (2002), Theorem 17, case k = 1. A structured two-head program halves
the distance to the right marker repeatedly: the first head moves left by two
steps while the second moves right by one, with the parity kept in the finite
control. The program accepts exactly the words whose length plus one is a power
of two.
-/

namespace Agafonov.Holzer

open Logspace

/-- Powers of two, including one. -/
def IsPow2 (N : ℕ) : Prop := ∃ r : ℕ, N = 2 ^ r

theorem isPow2_double {x : ℕ} (hx : 1 ≤ x) : IsPow2 (2 * x) ↔ IsPow2 x := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero => omega
    | succ r =>
      refine ⟨r, ?_⟩
      rw [pow_succ] at hr
      omega
  · rintro ⟨r, rfl⟩
    exact ⟨r + 1, by rw [pow_succ]; omega⟩

theorem isPow2_odd (s : ℕ) : IsPow2 (2 * s + 1) ↔ s = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero => simpa using hr
    | succ r =>
      rw [pow_succ] at hr
      omega
  · rintro rfl
    exact ⟨0, rfl⟩

/-- One head moves by one cell. -/
abbrev mvH {k : ℕ} (i : Fin k) (d : HolzerDir) : HeadProg k Unit :=
  .act (headMoveAt i d)

/-- Test whether head `i` is on the left marker. -/
abbrev isLeftH {k : ℕ} (i : Fin k) : HeadProg k Bool :=
  headBind (.read i) fun a => .ret (decide (a = .leftEnd))

/-- Test whether head `i` is on the right marker. -/
abbrev isRightH {k : ℕ} (i : Fin k) : HeadProg k Bool :=
  headBind (.read i) fun a => .ret (decide (a = .rightEnd))

theorem tr_read {k : ℕ} {w : List Bool} (i : Fin k) (u : HeadPos k w.length)
    (Q : InputSymbol → HeadPos k w.length → Prop)
    (h : Q (headMarkInput (HolzerRead w (u i))) u) :
    TransferReturns w (.read i) u Q := by
  refine ⟨⟨_, u, HeadExec.read i u⟩, ?_⟩
  intro r v hv
  obtain ⟨h1, h2⟩ := headExec_read_inv hv
  subst h1
  subst h2
  exact h

theorem tr_isLeft {k : ℕ} {w : List Bool} (i : Fin k) (u : HeadPos k w.length) :
    TransferReturns w (isLeftH i) u (fun b v => v = u ∧ (b = true ↔ (u i).val = 0)) := by
  refine transfer_returns_bind
    (A := fun a v => v = u ∧ (a = .leftEnd ↔ (u i).val = 0))
    (tr_read i u _ ⟨rfl, headMark_left_iff w (u i)⟩) ?_
  rintro a v ⟨hv, ha⟩
  rw [hv]
  apply transfer_returns_ret
  exact ⟨rfl, by rw [decide_eq_true_iff]; exact ha⟩

theorem tr_isRight {k : ℕ} {w : List Bool} (i : Fin k) (u : HeadPos k w.length) :
    TransferReturns w (isRightH i) u
      (fun b v => v = u ∧ (b = true ↔ (u i).val = w.length + 1)) := by
  refine transfer_returns_bind
    (A := fun a v => v = u ∧ (a = .rightEnd ↔ (u i).val = w.length + 1))
    (tr_read i u _ ⟨rfl, headMark_right_iff w (u i)⟩) ?_
  rintro a v ⟨hv, ha⟩
  rw [hv]
  apply transfer_returns_ret
  exact ⟨rfl, by rw [decide_eq_true_iff]; exact ha⟩

theorem tr_right {k : ℕ} {w : List Bool} (i : Fin k) (u : HeadPos k w.length)
    (hi : (u i).val < w.length + 1) (Q : Unit → HeadPos k w.length → Prop)
    (h : ∀ v : HeadPos k w.length, (v i).val = (u i).val + 1 →
      (∀ j, j ≠ i → v j = u j) → Q () v) :
    TransferReturns w (mvH i .right) u Q := by
  let a : Fin (w.length + 2) := ⟨(u i).val + 1, by omega⟩
  have hex : HeadExec w (mvH i .right) u () (headSetPos u i a) := by
    apply (headExec_moveAt_iff w i .right u (headSetPos u i a)).mpr
    refine ⟨fun j hj => headSetPos_other u i j a
      (by simpa only [Set.mem_singleton_iff] using hj), ?_⟩
    rw [headSetPos_self]
    simp [HolzerOffset, a]
  refine ⟨⟨(), _, hex⟩, ?_⟩
  intro r v hv
  cases r
  obtain ⟨hf, hval⟩ := (headExec_moveAt_iff w i .right u v).mp hv
  apply h
  · simp only [HolzerOffset] at hval
    omega
  · intro j hj
    exact hf j (by simpa only [Set.mem_singleton_iff] using hj)

theorem tr_left {k : ℕ} {w : List Bool} (i : Fin k) (u : HeadPos k w.length)
    (hi : 1 ≤ (u i).val) (Q : Unit → HeadPos k w.length → Prop)
    (h : ∀ v : HeadPos k w.length, (v i).val + 1 = (u i).val →
      (∀ j, j ≠ i → v j = u j) → Q () v) :
    TransferReturns w (mvH i .left) u Q := by
  have hl := (u i).isLt
  let a : Fin (w.length + 2) := ⟨(u i).val - 1, by omega⟩
  have hex : HeadExec w (mvH i .left) u () (headSetPos u i a) := by
    apply (headExec_moveAt_iff w i .left u (headSetPos u i a)).mpr
    refine ⟨fun j hj => headSetPos_other u i j a
      (by simpa only [Set.mem_singleton_iff] using hj), ?_⟩
    rw [headSetPos_self]
    simp only [HolzerOffset, a]
    omega
  refine ⟨⟨(), _, hex⟩, ?_⟩
  intro r v hv
  cases r
  obtain ⟨hf, hval⟩ := (headExec_moveAt_iff w i .left u v).mp hv
  apply h
  · simp only [HolzerOffset] at hval
    omega
  · intro j hj
    exact hf j (by simpa only [Set.mem_singleton_iff] using hj)

/-- Control states of the halving loop. -/
inductive P2State
  | sweep | cur | odd1 | copy | dec
  deriving DecidableEq

/-- The finite set of all constructors of P2State. -/
instance : Fintype P2State where
  elems := {.sweep,.cur,.odd1,.copy,.dec}
  complete := by
    intro x
    cases x <;> simp

/-- One round of the halving loop, one control state at a time. -/
def pow2Body : P2State → HeadProg 2 (P2State ⊕ Bool)
  | .sweep => headBind (isRightH 0) fun b =>
      cond b (headSeq (mvH 1 .left) (.ret (.inl .cur)))
        (headSeq (mvH 0 .right) (.ret (.inl .sweep)))
  | .cur => headBind (isLeftH 0) fun b =>
      cond b (.ret (.inl .copy)) (headSeq (mvH 0 .left) (.ret (.inl .odd1)))
  | .odd1 => headBind (isLeftH 0) fun b =>
      cond b (.ret (.inl .dec))
        (headSeq (mvH 0 .left) (headSeq (mvH 1 .right) (.ret (.inl .cur))))
  | .copy => headBind (isLeftH 1) fun b =>
      cond b (.ret (.inl .cur))
        (headSeq (mvH 0 .right) (headSeq (mvH 1 .left) (.ret (.inl .copy))))
  | .dec => headBind (isLeftH 1) fun b => .ret (.inr b)

/-- The recognizer: loop from the sweep state. -/
def pow2Prog : HeadProg 2 Bool := .loop inferInstance pow2Body .sweep

theorem isLeftH_det {k : ℕ} (i : Fin k) : HeadDet (isLeftH i) :=
  HeadDet.bind (HeadDet.read i) (fun _ => HeadDet.ret _)

theorem isRightH_det {k : ℕ} (i : Fin k) : HeadDet (isRightH i) :=
  HeadDet.bind (HeadDet.read i) (fun _ => HeadDet.ret _)

theorem pow2Body_det (s : P2State) : HeadDet (pow2Body s) := by
  have hs : ∀ (P : HeadProg 2 Unit) (Q : HeadProg 2 (P2State ⊕ Bool)),
      HeadDet P → HeadDet Q → HeadDet (headSeq P Q) :=
    fun P Q hp hq => headSeq_det hp hq
  cases s
  · refine HeadDet.bind (isRightH_det 0) ?_
    intro b
    cases b <;> exact hs _ _ (HeadDet.act _) (HeadDet.ret _)
  · refine HeadDet.bind (isLeftH_det 0) ?_
    intro b
    cases b
    · exact hs _ _ (HeadDet.act _) (HeadDet.ret _)
    · exact HeadDet.ret _
  · refine HeadDet.bind (isLeftH_det 0) ?_
    intro b
    cases b
    · exact hs _ _ (HeadDet.act _) (hs _ _ (HeadDet.act _) (HeadDet.ret _))
    · exact HeadDet.ret _
  · refine HeadDet.bind (isLeftH_det 1) ?_
    intro b
    cases b
    · exact hs _ _ (HeadDet.act _) (hs _ _ (HeadDet.act _) (HeadDet.ret _))
    · exact HeadDet.ret _
  · exact HeadDet.bind (isLeftH_det 1) (fun b => HeadDet.ret _)

theorem pow2Prog_det : HeadDet pow2Prog :=
  HeadDet.loop _ pow2Body_det

/-- The invariant on the current value `C`. -/
def Pow2Inv (w : List Bool) (C : ℕ) : Prop :=
  1 ≤ C ∧ C ≤ w.length + 1 ∧ (IsPow2 C ↔ IsPow2 (w.length + 1))

theorem pow2Inv_congr {w : List Bool} {C D : ℕ} (h : C = D)
    (hI : Pow2Inv w C) : Pow2Inv w D := h ▸ hI

theorem pow2Inv_mk {w : List Bool} {C : ℕ} (a : 1 ≤ C) (b : C ≤ w.length + 1)
    (c : IsPow2 C ↔ IsPow2 (w.length + 1)) : Pow2Inv w C := ⟨a, b, c⟩

theorem pow2Inv_init (w : List Bool) : Pow2Inv w (w.length + 1) :=
  ⟨by omega, le_rfl, Iff.rfl⟩

/-- Loop invariant of each control state. -/
def pow2I (w : List Bool) : P2State → HeadPos 2 w.length → Prop
  | .sweep, u => (u 1).val = 1 ∧ 1 ≤ (u 0).val
  | .cur, u => Pow2Inv w ((u 0).val + 2 * (u 1).val)
  | .odd1, u => Pow2Inv w ((u 0).val + 1 + 2 * (u 1).val)
  | .copy, u => Pow2Inv w (2 * ((u 0).val + (u 1).val))
  | .dec, u => (u 0).val = 0 ∧ Pow2Inv w ((u 0).val + 1 + 2 * (u 1).val)

/-- Termination measure of each control state. -/
def pow2Mu (w : List Bool) : P2State → HeadPos 2 w.length → ℕ
  | .sweep, u => 9 * (w.length + 1) + 8 - (u 0).val
  | .cur, u => 5 * ((u 0).val + 2 * (u 1).val) + 2 * (u 0).val + 1
  | .odd1, u => 5 * ((u 0).val + 1 + 2 * (u 1).val) + 2 * (u 0).val + 1
  | .copy, u => 8 * ((u 0).val + (u 1).val) + (u 1).val + 1
  | .dec, _ => 0

theorem pow2_body_spec (w : List Bool) (s : P2State) (u : HeadPos 2 w.length)
    (hI : pow2I w s u) :
    TransferReturns w (pow2Body s) u (fun o v => match o with
      | .inl t => pow2I w t v ∧ pow2Mu w t v < pow2Mu w s u
      | .inr r => (r = true ↔ IsPow2 (w.length + 1))) := by
  have hx := (u 0).isLt
  have hy := (u 1).isLt
  cases s with
  | sweep =>
    obtain ⟨hs, hx1⟩ := id hI
    refine transfer_returns_bind
      (A := fun b v => v = u ∧ (b = true ↔ (u 0).val = w.length + 1))
      (tr_isRight 0 u) ?_
    rintro b v ⟨hv, hb⟩
    rw [hv]
    cases b with
    | true =>
      have hxN := hb.mp rfl
      refine transfer_returns_bind
        (A := fun _ v => (v 1).val + 1 = (u 1).val ∧ v 0 = u 0)
        (tr_left 1 u (by omega) _ ?_) ?_
      · intro v h1 h2
        exact ⟨h1, h2 0 (by decide)⟩
      · rintro _ v ⟨h1, h2⟩
        apply transfer_returns_ret
        change pow2I w .cur v ∧ pow2Mu w .cur v < pow2Mu w .sweep u
        have e0 : (v 0).val = w.length + 1 := by rw [h2]; exact hxN
        refine ⟨?_, ?_⟩
        · exact pow2Inv_congr (by omega) (pow2Inv_init w)
        · simp only [pow2Mu]
          omega
    | false =>
      have hne : ¬ (u 0).val = w.length + 1 := fun h => by cases hb.mpr h
      refine transfer_returns_bind
        (A := fun _ v => (v 0).val = (u 0).val + 1 ∧ v 1 = u 1)
        (tr_right 0 u (by omega) _ ?_) ?_
      · intro v h1 h2
        exact ⟨h1, h2 1 (by decide)⟩
      · rintro _ v ⟨h1, h2⟩
        apply transfer_returns_ret
        change ((v 1).val = 1 ∧ 1 ≤ (v 0).val) ∧ pow2Mu w .sweep v < pow2Mu w .sweep u
        have e1 : (v 1).val = 1 := by rw [h2]; exact hs
        refine ⟨⟨e1, by omega⟩, ?_⟩
        simp only [pow2Mu]
        omega
  | cur =>
    obtain ⟨h1, h2, -⟩ := id hI
    refine transfer_returns_bind
      (A := fun b v => v = u ∧ (b = true ↔ (u 0).val = 0))
      (tr_isLeft 0 u) ?_
    rintro b v ⟨hv, hb⟩
    rw [hv]
    cases b with
    | true =>
      have hx0 := hb.mp rfl
      apply transfer_returns_ret
      change pow2I w .copy u ∧ pow2Mu w .copy u < pow2Mu w .cur u
      refine ⟨?_, ?_⟩
      · exact pow2Inv_congr (by omega) hI
      · simp only [pow2Mu]
        omega
    | false =>
      have hne : ¬ (u 0).val = 0 := fun h => by cases hb.mpr h
      refine transfer_returns_bind
        (A := fun _ v => (v 0).val + 1 = (u 0).val ∧ v 1 = u 1)
        (tr_left 0 u (by omega) _ ?_) ?_
      · intro v g1 g2
        exact ⟨g1, g2 1 (by decide)⟩
      · rintro _ v ⟨e0, e1⟩
        apply transfer_returns_ret
        change pow2I w .odd1 v ∧ pow2Mu w .odd1 v < pow2Mu w .cur u
        have e1' : (v 1).val = (u 1).val := by rw [e1]
        refine ⟨?_, ?_⟩
        · exact pow2Inv_congr (by omega) hI
        · simp only [pow2Mu]
          omega
  | odd1 =>
    obtain ⟨h1, h2, -⟩ := id hI
    refine transfer_returns_bind
      (A := fun b v => v = u ∧ (b = true ↔ (u 0).val = 0))
      (tr_isLeft 0 u) ?_
    rintro b v ⟨hv, hb⟩
    rw [hv]
    cases b with
    | true =>
      have hx0 := hb.mp rfl
      apply transfer_returns_ret
      change ((u 0).val = 0 ∧ Pow2Inv w ((u 0).val + 1 + 2 * (u 1).val)) ∧
        pow2Mu w .dec u < pow2Mu w .odd1 u
      refine ⟨⟨hx0, hI⟩, ?_⟩
      simp only [pow2Mu]
      omega
    | false =>
      have hne : ¬ (u 0).val = 0 := fun h => by cases hb.mpr h
      refine transfer_returns_bind
        (A := fun _ v => (v 0).val + 1 = (u 0).val ∧ v 1 = u 1)
        (tr_left 0 u (by omega) _ ?_) ?_
      · intro v g1 g2
        exact ⟨g1, g2 1 (by decide)⟩
      · rintro _ v ⟨e0, e1⟩
        have e1' : (v 1).val = (u 1).val := by rw [e1]
        refine transfer_returns_bind
          (A := fun _ z => (z 1).val = (v 1).val + 1 ∧ z 0 = v 0)
          (tr_right 1 v (by omega) _ ?_) ?_
        · intro z g1 g2
          exact ⟨g1, g2 0 (by decide)⟩
        · rintro _ z ⟨g1, g2⟩
          apply transfer_returns_ret
          change pow2I w .cur z ∧ pow2Mu w .cur z < pow2Mu w .odd1 u
          have g0 : (z 0).val = (v 0).val := by rw [g2]
          refine ⟨?_, ?_⟩
          · exact pow2Inv_congr (by omega) hI
          · simp only [pow2Mu]
            omega
  | copy =>
    obtain ⟨h1, h2, h3⟩ := id hI
    refine transfer_returns_bind
      (A := fun b v => v = u ∧ (b = true ↔ (u 1).val = 0))
      (tr_isLeft 1 u) ?_
    rintro b v ⟨hv, hb⟩
    rw [hv]
    cases b with
    | true =>
      have hs0 := hb.mp rfl
      apply transfer_returns_ret
      change pow2I w .cur u ∧ pow2Mu w .cur u < pow2Mu w .copy u
      refine ⟨?_, ?_⟩
      · have e : 2 * ((u 0).val + (u 1).val) = 2 * (u 0).val := by omega
        rw [e] at h1 h2 h3
        exact pow2Inv_congr (C := (u 0).val) (by omega)
          (pow2Inv_mk (by omega) (by omega) ((isPow2_double (by omega)).symm.trans h3))
      · simp only [pow2Mu]
        omega
    | false =>
      have hne : ¬ (u 1).val = 0 := fun h => by cases hb.mpr h
      refine transfer_returns_bind
        (A := fun _ v => (v 0).val = (u 0).val + 1 ∧ v 1 = u 1)
        (tr_right 0 u (by omega) _ ?_) ?_
      · intro v g1 g2
        exact ⟨g1, g2 1 (by decide)⟩
      · rintro _ v ⟨e0, e1⟩
        have e1' : (v 1).val = (u 1).val := by rw [e1]
        refine transfer_returns_bind
          (A := fun _ z => (z 1).val + 1 = (v 1).val ∧ z 0 = v 0)
          (tr_left 1 v (by omega) _ ?_) ?_
        · intro z g1 g2
          exact ⟨g1, g2 0 (by decide)⟩
        · rintro _ z ⟨g1, g2⟩
          apply transfer_returns_ret
          change pow2I w .copy z ∧ pow2Mu w .copy z < pow2Mu w .copy u
          have g0 : (z 0).val = (v 0).val := by rw [g2]
          refine ⟨?_, ?_⟩
          · exact pow2Inv_congr (by omega) hI
          · simp only [pow2Mu]
            omega
  | dec =>
    obtain ⟨hx0, h1, h2, h3⟩ := hI
    refine transfer_returns_bind
      (A := fun b v => v = u ∧ (b = true ↔ (u 1).val = 0))
      (tr_isLeft 1 u) ?_
    rintro b v ⟨hv, hb⟩
    rw [hv]
    apply transfer_returns_ret
    change (b = true ↔ IsPow2 (w.length + 1))
    rw [hb, ← h3]
    have e : (u 0).val + 1 + 2 * (u 1).val = 2 * (u 1).val + 1 := by omega
    rw [e, isPow2_odd]

theorem pow2Prog_spec (w : List Bool) :
    TransferReturns w pow2Prog (headOrigin 2 w.length)
      (fun r _ => r = true ↔ IsPow2 (w.length + 1)) :=
  transfer_returns_loop pow2Body (pow2I w) (pow2Mu w)
    (fun r _ => r = true ↔ IsPow2 (w.length + 1))
    (fun s u hI => transfer_returns_weaken (pow2_body_spec w s u hI)
      (fun o v h => by cases o <;> exact h)) .sweep _
    (show ((headOrigin 2 w.length) 1).val = 1 ∧ 1 ≤ ((headOrigin 2 w.length) 0).val from
      ⟨rfl, le_rfl⟩)

theorem pow2Prog_exec_iff (w : List Bool) :
    (∃ v, HeadExec w pow2Prog (headOrigin 2 w.length) true v) ↔ IsPow2 (w.length + 1) := by
  obtain ⟨⟨r, v, hv⟩, hs⟩ := pow2Prog_spec w
  constructor
  · rintro ⟨v', hv'⟩
    exact (hs true v' hv').mp rfl
  · intro hp
    have h := (hs r v hv).mpr hp
    subst h
    exact ⟨v, hv⟩

/-- Unary words whose length plus one is a power of two. -/
def pow2Lang : Set (List (Fin 1)) := {w | IsPow2 (w.length + 1)}

/-- Two deterministic two-way heads recognize the lengths `2^r - 1`. -/
theorem pow2Lang_mem : pow2Lang ∈ HolzerUniformClass (Fin 1) 2 true false := by
  have h := unary_class_of_headProg (k := 2) (by norm_num) pow2Prog pow2Prog_det
  convert h using 1
  apply Set.ext
  intro w
  change IsPow2 (w.length + 1) ↔ ∃ v, HeadExec (unaryToBool w) pow2Prog
    (headOrigin 2 (unaryToBool w).length) true v
  rw [pow2Prog_exec_iff (unaryToBool w), unaryToBool_length]

end Agafonov.Holzer
