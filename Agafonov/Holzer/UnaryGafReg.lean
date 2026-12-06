module
public import Agafonov.Holzer.UnaryGafExec
@[expose] public section

/-!
# General affine passes with register coefficients (Theorem 17, register layer)

The passes of `UnaryGafExec` with the coefficients `p1 m1 p2 m2` and the offset `K` held in
registers `L 7 .. L 11` instead of being constants of the command.  Registers
`L 0 .. L 6` are `cnt, d1, d2, e1, e2, c, t` as before.
-/


namespace Agafonov.Holzer

open Finset Aff Classical

variable {R S B W M : ℕ}

local notation "upd" => Function.update

/-- The carry expression with coefficients read from registers. -/
def gTR (L : Fin 12 ↪ Fin R) (B : ℕ) : Ex R :=
  .sub (.add (.add (.add (.mul (.reg (L 7)) (.reg (L 1))) (.mul (.reg (L 9)) (.reg (L 2))))
      (.reg (L 5))) (.mul (.reg (L 11)) (.const B)))
    (.add (.add (.reg (L 11)) (.mul (.reg (L 8)) (.reg (L 1)))) (.mul (.reg (L 10)) (.reg (L 2))))

/-- The core command of the pass as an assignment list. -/
def affineDigitAssignments (L : Fin 12 ↪ Fin R) (B : ℕ) (wr : Bool) : List (Fin R × Ex R) :=
  [(L 6, gTR L B),
    (L 3, if wr then .mod (.reg (L 6)) (.const B) else .reg (L 1)),
    (L 5, .div (.reg (L 6)) (.const B)), (L 4, .reg (L 2))]

theorem gCoreR_eval (L : Fin 12 ↪ Fin R) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (X : Fin R → ℕ)
    (h7 : X (L 7) = p1) (h8 : X (L 8) = m1) (h9 : X (L 9) = p2) (h10 : X (L 10) = m2)
    (h11 : X (L 11) = K) :
    asgRun (affineDigitAssignments L B wr) X (L 3) =
      (if wr then gE B K p1 m1 p2 m2 (X (L 1)) (X (L 2)) (X (L 5)) % B else X (L 1)) ∧
    asgRun (affineDigitAssignments L B wr) X (L 5) =
      gE B K p1 m1 p2 m2 (X (L 1)) (X (L 2)) (X (L 5)) / B ∧
    asgRun (affineDigitAssignments L B wr) X (L 4) = X (L 2) ∧
    asgRun (affineDigitAssignments L B wr) X (L 2) = X (L 2) ∧
    asgRun (affineDigitAssignments L B wr) X (L 7) = p1 ∧ asgRun (affineDigitAssignments L B wr) X (L 8) = m1 ∧
    asgRun (affineDigitAssignments L B wr) X (L 9) = p2 ∧ asgRun (affineDigitAssignments L B wr) X (L 10) = m2 ∧
    asgRun (affineDigitAssignments L B wr) X (L 11) = K ∧
    ∀ r, r ≠ L 3 → r ≠ L 4 → r ≠ L 5 → r ≠ L 6 →
      asgRun (affineDigitAssignments L B wr) X r = X r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, gE, Ex.eval, h7, h8, h9, h10, h11]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, gE, Ex.eval, h7, h8, h9, h10, h11]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval, h7]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval, h8]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval, h9]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval, h10]
  · cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval, h11]
  · intro r h3 h4 h5 h6
    cases wr <;> simp [affineDigitAssignments, asgRun, gTR, Ex.eval, h3, h4, h5, h6]

theorem gCoreR_ok (L : Fin 12 ↪ Fin R) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (X : Fin R → ℕ)
    (h7 : X (L 7) = p1) (h8 : X (L 8) = m1) (h9 : X (L 9) = p2) (h10 : X (L 10) = m2)
    (h11 : X (L 11) = K) (hB : 0 < B)
    (hcap : p1 * B + p2 * B + K * B + m1 * B + m2 * B + 2 * B + 2 * K ≤ W)
    (ha : X (L 1) < B) (hb : X (L 2) < B) (hc : X (L 5) ≤ 2 * K) (hm : m1 + m2 ≤ K) :
    asgOk W (affineDigitAssignments L B wr) X := by
  have h1 : p1 * X (L 1) ≤ p1 * B := Nat.mul_le_mul_left _ ha.le
  have h2 : p2 * X (L 2) ≤ p2 * B := Nat.mul_le_mul_left _ hb.le
  have h3 : m1 * X (L 1) ≤ m1 * B := Nat.mul_le_mul_left _ ha.le
  have h4 : m2 * X (L 2) ≤ m2 * B := Nat.mul_le_mul_left _ hb.le
  have h5 : p1 ≤ p1 * B := Nat.le_mul_of_pos_right p1 hB
  have h6 : p2 ≤ p2 * B := Nat.le_mul_of_pos_right p2 hB
  have h7' : m1 ≤ m1 * B := Nat.le_mul_of_pos_right m1 hB
  have h8' : m2 ≤ m2 * B := Nat.le_mul_of_pos_right m2 hB
  have h9' : K ≤ K * B := Nat.le_mul_of_pos_right K hB
  cases wr <;>
  simp [affineDigitAssignments, asgOk, Ex.ok, Ex.eval, gTR, h7, h8, h9, h10, h11] <;> omega

theorem gCoreR_good (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B : ℕ) (wr : Bool) :
    AsgGood E (affineDigitAssignments L B wr) := by
  have hr : ∀ e : Ex R, (∀ r ∈ e.regs, ∃ i, r = L i) → E.RegsOk e := fun e h r hr => by
    obtain ⟨i, rfl⟩ := h r hr
    exact hpl i
  intro p hp
  simp only [affineDigitAssignments, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨hr _ ?_, ?_, (hpl 6).1, (hpl 6).2.1, (hpl 6).2.2⟩
    · intro r h
      have key : r = L 1 ∨ r = L 2 ∨ r = L 5 ∨ r = L 7 ∨ r = L 8 ∨ r = L 9 ∨ r = L 10 ∨
          r = L 11 := by
        simp [Ex.regs, gTR] at h
        tauto
      rcases key with h | h | h | h | h | h | h | h
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨5, h⟩
      · exact ⟨7, h⟩
      · exact ⟨8, h⟩
      · exact ⟨9, h⟩
      · exact ⟨10, h⟩
      · exact ⟨11, h⟩
    · simp [Ex.dep, gTR]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 3).1, (hpl 3).2.1, (hpl 3).2.2⟩
    · intro r h
      cases wr
      · exact ⟨1, by simpa [Ex.regs] using h⟩
      · exact ⟨6, by simpa [Ex.regs] using h⟩
    · cases wr <;> simp [Ex.dep] <;> omega
  · refine ⟨hr _ ?_, ?_, (hpl 5).1, (hpl 5).2.1, (hpl 5).2.2⟩
    · intro r h
      simp [Ex.regs] at h
      exact ⟨_, h⟩
    · simp [Ex.dep]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 4).1, (hpl 4).2.1, (hpl 4).2.2⟩
    · intro r h
      simp [Ex.regs] at h
      exact ⟨_, h⟩
    · simp [Ex.dep]; omega

theorem clean_of_register_frame {E : Env R} {L : Fin 12 ↪ Fin R} (hpl : ∀ i, E.Plain (L i))
    {x y : Fin R → ℕ} (hx : Ex.Clean E 0 x) (hf : ∀ r, (∀ i, r ≠ L i) → y r = x r) :
    Ex.Clean E 0 y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hf _ (fun i => (hpl i).2.1.symm)]; exact hx.1
  · rw [hf _ (fun i => (hpl i).2.2.symm)]; exact hx.2.1
  · intro j _ hj
    rw [hf _ (fun i => (hpl i).1 j hj)]; exact hx.2.2 j (Nat.zero_le j) hj

/-- Register invariant of the pass. -/
def AffineRegisterInvariant (E : Env R) (L : Fin 12 ↪ Fin R) (K p1 m1 p2 m2 W : ℕ) (ρ : Fin R → ℕ) : Prop :=
  Ex.Clean E 0 ρ ∧ ρ (L 5) ≤ 2 * K ∧ ρ (L 2) ≤ W ∧ ρ (L 7) = p1 ∧ ρ (L 8) = m1 ∧
    ρ (L 9) = p2 ∧ ρ (L 10) = m2 ∧ ρ (L 11) = K

theorem affineRegisterStep (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (hB : 0 < B) (hp : p1 + p2 ≤ K) (hm : m1 + m2 ≤ K)
    (hcap : p1 * B + p2 * B + K * B + m1 * B + m2 * B + 2 * B + 2 * K ≤ W)
    (ρ' : Fin R → ℕ) (hcl : Ex.Clean E 0 ρ') (ha : ρ' (L 1) < B) (hb : ρ' (L 2) < B)
    (hc : ρ' (L 5) ≤ 2 * K) (h7 : ρ' (L 7) = p1) (h8 : ρ' (L 8) = m1) (h9 : ρ' (L 9) = p2)
    (h10 : ρ' (L 10) = m2) (h11 : ρ' (L 11) = K) :
    registerRun B W M (asgCmd E (affineDigitAssignments L B wr) : RMCmd R S) ρ'
      (asgRun (affineDigitAssignments L B wr) ρ') ∧
    asgRun (affineDigitAssignments L B wr) ρ' (L 5) =
      gE B K p1 m1 p2 m2 (ρ' (L 1)) (ρ' (L 2)) (ρ' (L 5)) / B ∧
    asgRun (affineDigitAssignments L B wr) ρ' (L 3) =
      (if wr then gE B K p1 m1 p2 m2 (ρ' (L 1)) (ρ' (L 2)) (ρ' (L 5)) % B else ρ' (L 1)) ∧
    asgRun (affineDigitAssignments L B wr) ρ' (L 4) = ρ' (L 2) ∧
    (∀ r, r ≠ L 3 → r ≠ L 4 → r ≠ L 5 → r ≠ L 6 →
      asgRun (affineDigitAssignments L B wr) ρ' r = ρ' r) ∧
    AffineRegisterInvariant E L K p1 m1 p2 m2 W (upd (upd (asgRun (affineDigitAssignments L B wr) ρ') (L 3) 0) (L 4) 0) := by
  obtain ⟨e3, e5, e4, e2, e7, e8, e9, e10, e11, ef⟩ :=
    gCoreR_eval L B K p1 m1 p2 m2 wr ρ' h7 h8 h9 h10 h11
  have hok := gCoreR_ok (W := W) L B K p1 m1 p2 m2 wr ρ' h7 h8 h9 h10 h11 hB hcap ha hb hc hm
  have hBW : B ≤ W := by omega
  refine ⟨asg_run (B := B) (M := M) (S := S) E _ ρ' (gCoreR_good E L hpl hD B wr)
    hcl hok, e5, e3, e4, ef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine clean_of_register_frame hpl hcl ?_
    intro r hr
    have h3 := hr 3
    have h4 := hr 4
    simp only [Function.update_of_ne (hr 3), Function.update_of_ne (hr 4)]
    exact ef r h3 h4 (hr 5) (hr 6)
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e5]
    exact gE_div_le hB hp hm ha hb hc
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e2]
    exact hb.le.trans hBW
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e7]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e8]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e9]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e10]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e11]

end Agafonov.Holzer
