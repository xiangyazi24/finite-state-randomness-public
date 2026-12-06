module
public import Agafonov.Holzer.UnaryGaf
@[expose] public section

/-!
# General affine passes: register realisation (Theorem 17, register layer)

Registers `L 0 .. L 6` are `cnt, d1, d2, e1, e2, c, t`.  The core command computes the carry
and the output digit of `gδ`; `gPass2_exec` and `gPass1_exec` are the resulting slot-level
specifications.
-/

namespace Agafonov.Holzer

open Finset Aff

variable {R S B W M : ℕ}

local notation "upd" => Function.update

def gT (L : Fin 7 ↪ Fin R) (B K p1 m1 p2 m2 : ℕ) : Ex R :=
  .sub (.add (.add (.add (.add (.mul (.const p1) (.reg (L 1))) (.mul (.const p2) (.reg (L 2))))
      (.reg (L 5))) (.const (K * B)))
    (.const 0))
    (.add (.add (.const K) (.mul (.const m1) (.reg (L 1)))) (.mul (.const m2) (.reg (L 2))))

def gCore (L : Fin 7 ↪ Fin R) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) : List (Fin R × Ex R) :=
  [(L 6, gT L B K p1 m1 p2 m2),
    (L 3, if wr then .mod (.reg (L 6)) (.const B) else .reg (L 1)),
    (L 5, .div (.reg (L 6)) (.const B)), (L 4, .reg (L 2))]

/-- The transducer of the pass. -/
def gδ (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (c a b : ℕ) : ℕ × ℕ × ℕ :=
  (gE B K p1 m1 p2 m2 a b c / B, (if wr then gE B K p1 m1 p2 m2 a b c % B else a), b)

def gδ1 (B K p1 m1 : ℕ) (wr : Bool) (c a : ℕ) : ℕ × ℕ :=
  (gE B K p1 m1 0 0 a 0 c / B, (if wr then gE B K p1 m1 0 0 a 0 c % B else a))

theorem gCore_eval (L : Fin 7 ↪ Fin R) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (X : Fin R → ℕ) :
    asgRun (gCore L B K p1 m1 p2 m2 wr) X (L 3) =
      (if wr then gE B K p1 m1 p2 m2 (X (L 1)) (X (L 2)) (X (L 5)) % B else X (L 1)) ∧
    asgRun (gCore L B K p1 m1 p2 m2 wr) X (L 5) =
      gE B K p1 m1 p2 m2 (X (L 1)) (X (L 2)) (X (L 5)) / B ∧
    asgRun (gCore L B K p1 m1 p2 m2 wr) X (L 4) = X (L 2) ∧
    asgRun (gCore L B K p1 m1 p2 m2 wr) X (L 2) = X (L 2) ∧
    ∀ r, r ≠ L 3 → r ≠ L 4 → r ≠ L 5 → r ≠ L 6 →
      asgRun (gCore L B K p1 m1 p2 m2 wr) X r = X r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases wr <;> simp [gCore, asgRun, gT, gE, Ex.eval]
  · cases wr <;> simp [gCore, asgRun, gT, gE, Ex.eval]
  · cases wr <;> simp [gCore, asgRun, gT, Ex.eval]
  · cases wr <;> simp [gCore, asgRun, gT, Ex.eval]
  · intro r h3 h4 h5 h6
    cases wr <;> simp [gCore, asgRun, gT, Ex.eval, h3, h4, h5, h6]

theorem gCore_ok (L : Fin 7 ↪ Fin R) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (X : Fin R → ℕ)
    (hB : 0 < B)
    (hcap : p1 * B + p2 * B + K * B + m1 * B + m2 * B + 2 * B + 2 * K ≤ W)
    (ha : X (L 1) < B) (hb : X (L 2) < B) (hc : X (L 5) ≤ 2 * K) (hm : m1 + m2 ≤ K) :
    asgOk W (gCore L B K p1 m1 p2 m2 wr) X := by
  have h1 : p1 * X (L 1) ≤ p1 * B := Nat.mul_le_mul_left _ ha.le
  have h2 : p2 * X (L 2) ≤ p2 * B := Nat.mul_le_mul_left _ hb.le
  have h3 : m1 * X (L 1) ≤ m1 * B := Nat.mul_le_mul_left _ ha.le
  have h4 : m2 * X (L 2) ≤ m2 * B := Nat.mul_le_mul_left _ hb.le
  have h5 : p1 ≤ p1 * B := Nat.le_mul_of_pos_right p1 hB
  have h6 : p2 ≤ p2 * B := Nat.le_mul_of_pos_right p2 hB
  have h7 : m1 ≤ m1 * B := Nat.le_mul_of_pos_right m1 hB
  have h8 : m2 ≤ m2 * B := Nat.le_mul_of_pos_right m2 hB
  have h9 : K ≤ K * B := Nat.le_mul_of_pos_right K hB
  cases wr <;>
  simp [gCore, asgOk, Ex.ok, Ex.eval, gT] <;> omega

theorem gCore_good (E : Env R) (L : Fin 7 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) :
    AsgGood E (gCore L B K p1 m1 p2 m2 wr) := by
  have hr : ∀ e : Ex R, (∀ r ∈ e.regs, ∃ i, r = L i) → E.RegsOk e := fun e h r hr => by
    obtain ⟨i, rfl⟩ := h r hr
    exact hpl i
  intro p hp
  simp only [gCore, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨hr _ ?_, ?_, (hpl 6).1, (hpl 6).2.1, (hpl 6).2.2⟩
    · intro r h
      have key : r = L 1 ∨ r = L 2 ∨ r = L 5 := by
        simp [Ex.regs, gT] at h
        tauto
      rcases key with h | h | h
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨5, h⟩
    · simp [Ex.dep, gT]; omega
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

/-- Cleanliness is determined by the registers outside the `L i`. -/
theorem clean_of_frame {E : Env R} {L : Fin 7 ↪ Fin R} (hpl : ∀ i, E.Plain (L i))
    {x y : Fin R → ℕ} (hx : Ex.Clean E 0 x) (hf : ∀ r, (∀ i, r ≠ L i) → y r = x r) :
    Ex.Clean E 0 y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hf _ (fun i => (hpl i).2.1.symm)]; exact hx.1
  · rw [hf _ (fun i => (hpl i).2.2.symm)]; exact hx.2.1
  · intro j _ hj
    rw [hf _ (fun i => (hpl i).1 j hj)]; exact hx.2.2 j (Nat.zero_le j) hj

/-- Register invariant of the pass. -/
def gInv (E : Env R) (L : Fin 7 ↪ Fin R) (K W : ℕ) (ρ : Fin R → ℕ) : Prop :=
  Ex.Clean E 0 ρ ∧ ρ (L 5) ≤ 2 * K ∧ ρ (L 2) ≤ W

theorem gStep (E : Env R) (L : Fin 7 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (hB : 0 < B) (hp : p1 + p2 ≤ K) (hm : m1 + m2 ≤ K)
    (hcap : p1 * B + p2 * B + K * B + m1 * B + m2 * B + 2 * B + 2 * K ≤ W)
    (ρ' : Fin R → ℕ) (hcl : Ex.Clean E 0 ρ') (ha : ρ' (L 1) < B) (hb : ρ' (L 2) < B)
    (hc : ρ' (L 5) ≤ 2 * K) :
    registerRun B W M (asgCmd E (gCore L B K p1 m1 p2 m2 wr) : RMCmd R S) ρ'
      (asgRun (gCore L B K p1 m1 p2 m2 wr) ρ') ∧
    asgRun (gCore L B K p1 m1 p2 m2 wr) ρ' (L 5) =
      gE B K p1 m1 p2 m2 (ρ' (L 1)) (ρ' (L 2)) (ρ' (L 5)) / B ∧
    asgRun (gCore L B K p1 m1 p2 m2 wr) ρ' (L 3) =
      (if wr then gE B K p1 m1 p2 m2 (ρ' (L 1)) (ρ' (L 2)) (ρ' (L 5)) % B else ρ' (L 1)) ∧
    asgRun (gCore L B K p1 m1 p2 m2 wr) ρ' (L 4) = ρ' (L 2) ∧
    (∀ r, r ≠ L 3 → r ≠ L 4 → r ≠ L 5 → r ≠ L 6 →
      asgRun (gCore L B K p1 m1 p2 m2 wr) ρ' r = ρ' r) ∧
    gInv E L K W (upd (upd (asgRun (gCore L B K p1 m1 p2 m2 wr) ρ') (L 3) 0) (L 4) 0) := by
  obtain ⟨e3, e5, e4, e2, ef⟩ := gCore_eval L B K p1 m1 p2 m2 wr ρ'
  have hok := gCore_ok (W := W) L B K p1 m1 p2 m2 wr ρ' hB hcap ha hb hc hm
  have hBW : B ≤ W := by omega
  refine ⟨asg_run (B := B) (M := M) (S := S) E _ ρ' (gCore_good E L hpl hD B K p1 m1 p2 m2 wr)
    hcl hok, e5, e3, e4, ef, ?_, ?_, ?_⟩
  · refine clean_of_frame hpl hcl ?_
    intro r hr
    have h3 := hr 3
    have h4 := hr 4
    simp only [Function.update_of_ne (hr 3), Function.update_of_ne (hr 4)]
    exact ef r h3 h4 (hr 5) (hr 6)
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e5]
    exact gE_div_le hB hp hm ha hb hc
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e2]
    exact hb.le.trans hBW

end Agafonov.Holzer
