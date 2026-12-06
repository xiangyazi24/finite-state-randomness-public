module
public import Agafonov.Holzer.UnaryAlgHensRT
@[expose] public section

/-!
# A read-only residue pass on the register machine (Theorem 17)

`modCmd n B j`: slot `j` holds `x < B^w`; with the modulus `D` in `rDv` the pass computes
`x mod D` and `B^w mod D` in one state register `acc * D + pw` (register `Lr 5`) and leaves the
slot unchanged.
-/


namespace Agafonov.Holzer

open Finset Aff Classical

variable {R S B W M : ℕ}

local notation "upd" => Function.update

/-- The state transducer of the residue pass: state `acc * D + pw`. -/
def mδ (B D : ℕ) (c a : ℕ) : ℕ × ℕ :=
  (((c / D + a * (c % D)) % D) * D + (c % D) * B % D, a)

theorem mδ_lt {B D : ℕ} (hD : 0 < D) (c a : ℕ) : (mδ B D c a).1 < D * D := by
  unfold mδ
  have hu := Nat.mod_lt (c / D + a * (c % D)) hD
  have hv := Nat.mod_lt ((c % D) * B) hD
  have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at this
  simp only
  omega

/-- The core command of the residue pass as an assignment list. -/
def residueDigitAssignments (L : Fin 12 ↪ Fin R) (B : ℕ) : List (Fin R × Ex R) :=
  [(L 6, .mod (.add (.div (.reg (L 5)) (.reg (L 7))) (.mul (.reg (L 1))
      (.mod (.reg (L 5)) (.reg (L 7))))) (.reg (L 7))),
    (L 3, .reg (L 1)),
    (L 5, .add (.mul (.reg (L 6)) (.reg (L 7)))
      (.mod (.mul (.mod (.reg (L 5)) (.reg (L 7))) (.const B)) (.reg (L 7))))]

theorem mCoreR_eval (L : Fin 12 ↪ Fin R) (B D : ℕ) (X : Fin R → ℕ)
    (h7 : X (L 7) = D) :
    asgRun (residueDigitAssignments L B) X (L 3) = X (L 1) ∧
    asgRun (residueDigitAssignments L B) X (L 5) = (mδ B D (X (L 5)) (X (L 1))).1 ∧
    asgRun (residueDigitAssignments L B) X (L 7) = D ∧
    asgRun (residueDigitAssignments L B) X (L 1) = X (L 1) ∧
    ∀ r, r ≠ L 3 → r ≠ L 5 → r ≠ L 6 → asgRun (residueDigitAssignments L B) X r = X r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [residueDigitAssignments, asgRun, Ex.eval, h7]
  · simp [residueDigitAssignments, asgRun, Ex.eval, h7, mδ]
  · simp [residueDigitAssignments, asgRun, Ex.eval, h7]
  · simp [residueDigitAssignments, asgRun, Ex.eval]
  · intro r h3 h5 h6
    simp [residueDigitAssignments, asgRun, Ex.eval, h3, h5, h6]

theorem mCoreR_ok (L : Fin 12 ↪ Fin R) (B D W : ℕ) (X : Fin R → ℕ)
    (h7 : X (L 7) = D) (hD : 0 < D)
    (hcap : D * D + B * D + D + B ≤ W)
    (ha : X (L 1) < B) (hc : X (L 5) < D * D) :
    asgOk W (residueDigitAssignments L B) X := by
  have f1 : X (L 5) / D < D := by
    rw [Nat.div_lt_iff_lt_mul hD]; exact hc
  have f2 : X (L 5) % D < D := Nat.mod_lt _ hD
  have f3 : X (L 1) * (X (L 5) % D) ≤ B * D := Nat.mul_le_mul ha.le f2.le
  have f4 : (X (L 5) / D + X (L 1) * (X (L 5) % D)) % D < D := Nat.mod_lt _ hD
  have f5 : (X (L 5) / D + X (L 1) * (X (L 5) % D)) % D * D ≤ D * D :=
    Nat.mul_le_mul_right D f4.le
  have f6 : X (L 5) % D * B ≤ D * B := Nat.mul_le_mul_right B f2.le
  have f7 : X (L 5) % D * B % D < D := Nat.mod_lt _ hD
  have f8 : D * B = B * D := Nat.mul_comm _ _
  have n73 : L 7 ≠ L 3 := fun h => absurd (L.injective h) (by decide)
  have n76 : L 7 ≠ L 6 := fun h => absurd (L.injective h) (by decide)
  have n63 : L 6 ≠ L 3 := fun h => absurd (L.injective h) (by decide)
  have n53 : L 5 ≠ L 3 := fun h => absurd (L.injective h) (by decide)
  have n56 : L 5 ≠ L 6 := fun h => absurd (L.injective h) (by decide)
  have n16 : L 1 ≠ L 6 := fun h => absurd (L.injective h) (by decide)
  simp only [residueDigitAssignments, asgOk, Ex.ok, Ex.eval, Function.update_self, Function.update_of_ne n73,
    Function.update_of_ne n76, Function.update_of_ne n63, Function.update_of_ne n53,
    Function.update_of_ne n56, Function.update_of_ne n16, h7]
  have hDD : D ≤ D * D := Nat.le_mul_of_pos_left D hD
  repeat' apply And.intro
  all_goals first | omega | trivial

theorem mCoreR_good (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B : ℕ) : AsgGood E (residueDigitAssignments L B) := by
  have hr : ∀ e : Ex R, (∀ r ∈ e.regs, ∃ i, r = L i) → E.RegsOk e := fun e h r hr => by
    obtain ⟨i, rfl⟩ := h r hr
    exact hpl i
  intro p hp
  simp only [residueDigitAssignments, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨hr _ ?_, ?_, (hpl 6).1, (hpl 6).2.1, (hpl 6).2.2⟩
    · intro r h
      have key : r = L 1 ∨ r = L 7 ∨ r = L 5 := by
        simp [Ex.regs] at h
        tauto
      rcases key with h | h | h <;> exact ⟨_, h⟩
    · simp [Ex.dep]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 3).1, (hpl 3).2.1, (hpl 3).2.2⟩
    · intro r h
      exact ⟨1, by simpa [Ex.regs] using h⟩
    · simp [Ex.dep]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 5).1, (hpl 5).2.1, (hpl 5).2.2⟩
    · intro r h
      have key : r = L 7 ∨ r = L 6 ∨ r = L 5 := by
        simp [Ex.regs] at h
        tauto
      rcases key with h | h | h <;> exact ⟨_, h⟩
    · simp [Ex.dep]; omega

/-- Register invariant of the residue pass. -/
def ResidueRegisterInvariant (E : Env R) (L : Fin 12 ↪ Fin R) (D : ℕ) (ρ : Fin R → ℕ) : Prop :=
  Ex.Clean E 0 ρ ∧ ρ (L 5) < D * D ∧ ρ (L 7) = D

theorem mCore1 (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B D : ℕ) (hD0 : 0 < D) (hcap : D * D + B * D + D + B ≤ W) :
    Core1 B W M (asgCmd E (residueDigitAssignments L B) : RMCmd R S) (L 0) (L 1) (L 3) (L 5)
      {L 3, L 5, L 6} (mδ B D) (ResidueRegisterInvariant E L D) := by
  have hne : ∀ i j : Fin 12, i ≠ j → L i ≠ L j := fun i j h => L.injective.ne h
  intro ρ a hI ha
  obtain ⟨hcl, hc, i7⟩ := hI
  set ρ' := upd (upd ρ (L 0) (ρ (L 0) - 1)) (L 1) a with hρ'
  have h1 : ρ' (L 1) = a := by simp [hρ']
  have h5 : ρ' (L 5) = ρ (L 5) := by
    simp [hρ', hne 5 0 (by decide), hne 5 1 (by decide)]
  have h7 : ρ' (L 7) = D := by
    simp [hρ', hne 7 0 (by decide), hne 7 1 (by decide), i7]
  have hfr : ∀ r, (∀ i, r ≠ L i) → ρ' r = ρ r := fun r hr => by
    simp [hρ', hr 0, hr 1]
  have hcl' : Ex.Clean E 0 ρ' := clean_of_register_frame hpl hcl hfr
  obtain ⟨e3, e5, e7, e1, ef⟩ := mCoreR_eval L B D ρ' h7
  have hok := mCoreR_ok L B D W ρ' h7 hD0 hcap (by rw [h1]; exact ha) (by rw [h5]; exact hc)
  have hrun : registerRun B W M (asgCmd E (residueDigitAssignments L B) : RMCmd R S) ρ' (asgRun (residueDigitAssignments L B) ρ') :=
    asg_run (B := B) (M := M) (S := S) E _ ρ' (mCoreR_good E L hpl hD B) hcl' hok
  simp only [h1, h5] at e3 e5
  refine ⟨_, hrun, ?_, ?_, ?_, ?_⟩
  · exact e5
  · exact e3
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ef r hr.1 hr.2.1 hr.2.2
  · refine ⟨?_, ?_, ?_⟩
    · refine clean_of_register_frame hpl hcl ?_
      intro r hr
      rw [Function.update_of_ne (hr 3), ef r (hr 3) (hr 5) (hr 6), hfr r hr]
    · rw [Function.update_of_ne (hne 5 3 (by decide)), e5]
      exact mδ_lt hD0 _ _
    · rw [Function.update_of_ne (hne 7 3 (by decide)), e7]

theorem mδ_closed (B D S a l : ℕ) (hD : 0 < D) :
    (mδ B D (((S % D) * D) + B ^ l % D) a).1 = ((S + a * B ^ l) % D) * D + B ^ (l + 1) % D := by
  have hP : B ^ l % D < D := Nat.mod_lt _ hD
  have hc1 : (((S % D) * D) + B ^ l % D) / D = S % D := by
    rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt hP, Nat.add_zero]
  have hc2 : (((S % D) * D) + B ^ l % D) % D = B ^ l % D := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
  have h1 : (S % D + a * (B ^ l % D)) % D = (S + a * B ^ l) % D :=
    (Nat.mod_modEq S D).add ((Nat.mod_modEq (B ^ l) D).mul_left a)
  have h2 : (B ^ l % D * B) % D = (B ^ l * B) % D := (Nat.mod_modEq (B ^ l) D).mul_right B
  simp only [mδ]
  rw [hc1, hc2, h1, h2, pow_succ]

theorem trSt1_mod (B D x : ℕ) (hD : 0 < D) :
    ∀ l, trSt1 (mδ B D) B x (1 % D) l =
      ((∑ i ∈ range l, dg B x i * B ^ i) % D) * D + B ^ l % D := by
  intro l
  induction l with
  | zero => simp [trSt1]
  | succ l ih =>
    simp only [trSt1, ih, sum_range_succ]
    exact mδ_closed B D _ (dg B x l) l hD

end Agafonov.Holzer

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Finset Aff

local notation "upd" => Function.update

variable {n : ℕ}

/-- Staging of the residue pass. -/
def setMs (n : ℕ) : List (Fin (Rn n) × Ex (Rn n)) :=
  [(Lr n 0, .reg (rWd n)), (Lr n 7, .reg (rDv n)),
    (Lr n 5, .mod (.const 1) (.reg (rDv n)))]

theorem asgGood_setMs (n : ℕ) : AsgGood (registerEnv n) (setMs n) := by
  intro p hp
  simp only [setMs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  refine ⟨?_, ?_, (plain_Lr n _).1, (plain_Lr n _).2.1, (plain_Lr n _).2.2⟩ <;>
  simp [Env.RegsOk, Ex.regs, Ex.dep, plain_rWd, plain_rDv, envR_D]

theorem setMs_eval (n : ℕ) (ρ : Fin (Rn n) → ℕ) :
    asgRun (setMs n) ρ (Lr n 0) = ρ (rWd n) ∧ asgRun (setMs n) ρ (Lr n 7) = ρ (rDv n) ∧
    asgRun (setMs n) ρ (Lr n 5) = 1 % ρ (rDv n) ∧
    ∀ r, (∀ i, r ≠ Lr n i) → asgRun (setMs n) ρ r = ρ r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro r hr
       simp [setMs, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval, hr 0, hr 5,
         hr 7])
    | simp (disch := omega) [setMs, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval,
        rg_eq_Lr]

theorem setMs_ok (W : ℕ) (ρ : Fin (Rn n) → ℕ) (hreg : ∀ i, ρ i ≤ W) (hW : 1 ≤ W)
    (hD0 : 0 < ρ (rDv n)) : asgOk W (setMs n) ρ := by
  have h1 := hreg (rWd n)
  have h2 := hreg (rDv n)
  refine asgOk_frame W _ ρ ?_ ?_ ?_
  · intro p hp
    simp only [setMs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro p hp r hr i
    simp only [setMs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Ex.regs] at hr
    · subst hr; exact ne_Lr_rWd n i
    · subst hr; exact ne_Lr_rDv n i
    · subst hr; exact ne_Lr_rDv n i
  · intro p hp
    simp only [setMs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact ⟨hW, h2, hD0⟩

/-- The command of the residue pass on slot `j`. -/
def modCmd (n B : ℕ) (j : Fin n) : RMCmd (Rn n) n :=
  .seq (asgCmd (registerEnv n) (setMs n))
    (pass1 j (Lr n 0) (Lr n 1) (Lr n 3) (asgCmd (registerEnv n) (residueDigitAssignments (Lr n) B)))

theorem mod_exec (B W M : ℕ) (j : Fin n) (s : RMState (Rn n) n) {w : ℕ}
    (hcl : Ex.Clean (registerEnv n) 0 s.reg) (hreg : ∀ i, s.reg i ≤ W) (hB : 2 ≤ B) (hw : 0 < w)
    (hwd : s.reg (rWd n) = w) (hM : M = B ^ (w - 1)) (hx : s.slot j < B ^ w)
    (hD0 : 0 < s.reg (rDv n))
    (hcap : s.reg (rDv n) * s.reg (rDv n) + B * s.reg (rDv n) + s.reg (rDv n) + B ≤ W) :
    ∃ s', RMExec B W M (modCmd n B j) s s' ∧
      s'.reg (Lr n 5) = (s.slot j % s.reg (rDv n)) * s.reg (rDv n) + B ^ w % s.reg (rDv n) ∧
      s'.slot = s.slot ∧ Ex.Clean (registerEnv n) 0 s'.reg ∧
      (∀ r, (∀ i, r ≠ Lr n i) → s'.reg r = s.reg r) := by
  obtain ⟨e0, e7, e5, ef⟩ := setMs_eval n s.reg
  have hok := setMs_ok W s.reg hreg (by omega) hD0
  have m1 := asg_run (B := B) (W := W) (M := M) (S := n) (registerEnv n) (setMs n) s.reg
    (asgGood_setMs n) hcl hok
  have hcl0 : Ex.Clean (registerEnv n) 0 (asgRun (setMs n) s.reg) :=
    clean_of_register_frame (plain_Lr n) hcl ef
  set D := s.reg (rDv n) with hD
  have hDpos : 0 < D := hD0
  have hI : ResidueRegisterInvariant (registerEnv n) (Lr n) D (asgRun (setMs n) s.reg) := by
    refine ⟨hcl0, ?_, by rw [e7]⟩
    rw [e5]
    have h1 : 1 % D ≤ 1 := Nat.mod_le _ _
    have h2 : 1 % D < D := Nat.mod_lt _ hDpos
    have h3 : D ≤ D * D := Nat.le_mul_of_pos_left D hDpos
    omega
  have hne : ∀ i j : Fin 12, i ≠ j → Lr n i ≠ Lr n j := fun i j h => (Lr n).injective.ne h
  obtain ⟨ρf, hIf, hcf, hc0', hfr, hex⟩ := pass1_trans (B := B) (W := W) (M := M) j
    (mCore1 (M := M) (S := n) (W := W) (registerEnv n) (Lr n) (plain_Lr n) (by rw [envR_D]; omega)
      B D hDpos hcap)
    (fun s a ha => by simp only [mδ]; exact ha)
    (by simp) (by simp [hne 0 3 (by decide), hne 0 5 (by decide), hne 0 6 (by decide)])
    (hne 0 1 (by decide)) (hne 5 3 (by decide)) hB hw hM hx (by omega)
    (asgRun (setMs n) s.reg) hI (by rw [e0, hwd]) s.slot rfl
  have hsum : ∑ l ∈ range w, trO (mδ B D) B (s.slot j) (asgRun (setMs n) s.reg (Lr n 5)) l *
      B ^ l = s.slot j := by
    have : ∀ l, trO (mδ B D) B (s.slot j) (asgRun (setMs n) s.reg (Lr n 5)) l =
        dg B (s.slot j) l := by
      intro l; simp [trO, mδ]
    simp only [this]
    rw [sum_dg, Nat.mod_eq_of_lt hx]
  rw [hsum] at hex
  have hslot : upd s.slot j (s.slot j) = s.slot := Function.update_eq_self _ _
  rw [hslot] at hex
  refine ⟨⟨ρf, s.slot⟩, RMExec.seq (m1 s.slot) hex, ?_, rfl, hIf.1, ?_⟩
  · show ρf (Lr n 5) = _
    rw [hcf, e5, trSt1_mod B D _ hDpos, sum_dg, Nat.mod_eq_of_lt hx]
  · intro r hr
    have hn : r ∉ ({Lr n 3, Lr n 5, Lr n 6} : Finset (Fin (Rn n))) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hr 3 h
      · exact hr 5 h
      · exact hr 6 h
    show ρf r = s.reg r
    rw [hfr r hn (hr 0) (hr 1), ef r hr]

end Agafonov.Holzer.Alg
