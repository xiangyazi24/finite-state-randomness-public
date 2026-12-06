module
public import Agafonov.Holzer.UnaryAlgAffRT
public import Agafonov.Holzer.UnaryPassTrans
@[expose] public section

/-!
# Hensel division of a slot by a register (Theorem 17, register layer)

`hensCmd`: slot `j` holds `x < B^w`; with `D` and its inverse `inv` modulo `B` in registers
`rDv`, `rYi`, the pass computes the least `w` digits `Z` of the Hensel quotient (`D * Z ≡ x`
mod `B^w`) and leaves the final carry in `Lr 5`.  If `D ∣ Y`, `Y / D < B^w` and
`x = Y mod B^w`, then `Z = Y / D` (`hens_unique`).
-/


namespace Agafonov.Holzer

open Finset Aff Classical

variable {R S B W M : ℕ}

local notation "upd" => Function.update

/-- The core command of the Hensel pass as an assignment list. -/
def henselDigitAssignments (L : Fin 12 ↪ Fin R) (B : ℕ) (wr : Bool) : List (Fin R × Ex R) :=
  [(L 6, .mod (.mul (.mod (.sub (.add (.reg (L 1)) (.mul (.const B) (.reg (L 7)))) (.reg (L 5)))
      (.const B)) (.reg (L 8))) (.const B)),
    (L 3, if wr then .reg (L 6) else .reg (L 1)),
    (L 5, .div (.add (.mul (.reg (L 7)) (.reg (L 6))) (.reg (L 5))) (.const B))]

theorem hCoreR_eval (L : Fin 12 ↪ Fin R) (B D inv : ℕ) (wr : Bool) (X : Fin R → ℕ)
    (h7 : X (L 7) = D) (h8 : X (L 8) = inv) :
    asgRun (henselDigitAssignments L B wr) X (L 3) =
      (if wr then henQ B D inv (X (L 5)) (X (L 1)) else X (L 1)) ∧
    asgRun (henselDigitAssignments L B wr) X (L 5) = henN B D inv (X (L 5)) (X (L 1)) ∧
    asgRun (henselDigitAssignments L B wr) X (L 7) = D ∧ asgRun (henselDigitAssignments L B wr) X (L 8) = inv ∧
    asgRun (henselDigitAssignments L B wr) X (L 1) = X (L 1) ∧
    ∀ r, r ≠ L 3 → r ≠ L 5 → r ≠ L 6 → asgRun (henselDigitAssignments L B wr) X r = X r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases wr <;> simp [henselDigitAssignments, asgRun, Ex.eval, h7, h8, henQ]
  · cases wr <;> simp [henselDigitAssignments, asgRun, Ex.eval, h7, h8, henQ, henN]
  · cases wr <;> simp [henselDigitAssignments, asgRun, Ex.eval, h7]
  · cases wr <;> simp [henselDigitAssignments, asgRun, Ex.eval, h8]
  · cases wr <;> simp [henselDigitAssignments, asgRun, Ex.eval]
  · intro r h3 h5 h6
    cases wr <;> simp [henselDigitAssignments, asgRun, Ex.eval, h3, h5, h6]

theorem hCoreR_ok (L : Fin 12 ↪ Fin R) (B D inv W : ℕ) (wr : Bool) (X : Fin R → ℕ)
    (h7 : X (L 7) = D) (h8 : X (L 8) = inv) (hB : 0 < B)
    (hcap : B * D + B * inv + D * B + 2 * B + D + inv ≤ W)
    (ha : X (L 1) < B) (hc : X (L 5) < D) :
    asgOk W (henselDigitAssignments L B wr) X := by
  have hq : (X (L 1) + B * D - X (L 5)) % B * inv ≤ B * inv :=
    Nat.mul_le_mul_right inv (Nat.mod_lt _ hB).le
  have hz : (X (L 1) + B * D - X (L 5)) % B * inv % B < B := Nat.mod_lt _ hB
  have hDz : D * ((X (L 1) + B * D - X (L 5)) % B * inv % B) ≤ D * B :=
    Nat.mul_le_mul_left D hz.le
  have hDz' : D * ((X (L 1) + B * D - X (L 5)) % B * inv % B) + X (L 5) ≤ D * B + D := by omega
  have n73 : L 7 ≠ L 3 := fun h => absurd (L.injective h) (by decide)
  have n76 : L 7 ≠ L 6 := fun h => absurd (L.injective h) (by decide)
  have n63 : L 6 ≠ L 3 := fun h => absurd (L.injective h) (by decide)
  have n53 : L 5 ≠ L 3 := fun h => absurd (L.injective h) (by decide)
  have n56 : L 5 ≠ L 6 := fun h => absurd (L.injective h) (by decide)
  have n16 : L 1 ≠ L 6 := fun h => absurd (L.injective h) (by decide)
  have hBD : B * D = D * B := Nat.mul_comm _ _
  cases wr
  all_goals simp only [henselDigitAssignments, asgOk, Ex.ok, Ex.eval, Function.update_self, Function.update_of_ne n73,
    Function.update_of_ne n76, Function.update_of_ne n63, Function.update_of_ne n53,
    Function.update_of_ne n56, Function.update_of_ne n16, h7, h8, ite_true, ite_false,
    Bool.false_eq_true]
  all_goals (repeat' apply And.intro)
  all_goals first | omega | trivial

theorem hCoreR_good (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B : ℕ) (wr : Bool) : AsgGood E (henselDigitAssignments L B wr) := by
  have hr : ∀ e : Ex R, (∀ r ∈ e.regs, ∃ i, r = L i) → E.RegsOk e := fun e h r hr => by
    obtain ⟨i, rfl⟩ := h r hr
    exact hpl i
  intro p hp
  simp only [henselDigitAssignments, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨hr _ ?_, ?_, (hpl 6).1, (hpl 6).2.1, (hpl 6).2.2⟩
    · intro r h
      have key : r = L 1 ∨ r = L 7 ∨ r = L 5 ∨ r = L 8 := by
        simp [Ex.regs] at h
        tauto
      rcases key with h | h | h | h <;> exact ⟨_, h⟩
    · simp [Ex.dep]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 3).1, (hpl 3).2.1, (hpl 3).2.2⟩
    · intro r h
      cases wr
      · exact ⟨1, by simpa [Ex.regs] using h⟩
      · exact ⟨6, by simpa [Ex.regs] using h⟩
    · cases wr <;> simp [Ex.dep] <;> omega
  · refine ⟨hr _ ?_, ?_, (hpl 5).1, (hpl 5).2.1, (hpl 5).2.2⟩
    · intro r h
      have key : r = L 7 ∨ r = L 6 ∨ r = L 5 := by
        simp [Ex.regs] at h
        tauto
      rcases key with h | h | h <;> exact ⟨_, h⟩
    · simp [Ex.dep]; omega

/-- Register invariant of the Hensel pass. -/
def HenselRegisterInvariant (E : Env R) (L : Fin 12 ↪ Fin R) (D inv : ℕ) (ρ : Fin R → ℕ) : Prop :=
  Ex.Clean E 0 ρ ∧ ρ (L 5) < D ∧ ρ (L 7) = D ∧ ρ (L 8) = inv

/-- The digit transducer of the Hensel pass. -/
def hδ (B D inv : ℕ) (wr : Bool) (c a : ℕ) : ℕ × ℕ :=
  (henN B D inv c a, if wr then henQ B D inv c a else a)

theorem henselRegisterStep (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B D inv : ℕ) (wr : Bool) (hB : 0 < B)
    (hcap : B * D + B * inv + D * B + 2 * B + D + inv ≤ W)
    (ρ' : Fin R → ℕ) (hcl : Ex.Clean E 0 ρ') (ha : ρ' (L 1) < B) (hc : ρ' (L 5) < D)
    (h7 : ρ' (L 7) = D) (h8 : ρ' (L 8) = inv) :
    registerRun B W M (asgCmd E (henselDigitAssignments L B wr) : RMCmd R S) ρ' (asgRun (henselDigitAssignments L B wr) ρ') ∧
    asgRun (henselDigitAssignments L B wr) ρ' (L 5) = henN B D inv (ρ' (L 5)) (ρ' (L 1)) ∧
    asgRun (henselDigitAssignments L B wr) ρ' (L 3) =
      (if wr then henQ B D inv (ρ' (L 5)) (ρ' (L 1)) else ρ' (L 1)) ∧
    asgRun (henselDigitAssignments L B wr) ρ' (L 7) = D ∧ asgRun (henselDigitAssignments L B wr) ρ' (L 8) = inv ∧
    (∀ r, r ≠ L 3 → r ≠ L 5 → r ≠ L 6 → asgRun (henselDigitAssignments L B wr) ρ' r = ρ' r) := by
  obtain ⟨e3, e5, e7, e8, e1, ef⟩ := hCoreR_eval L B D inv wr ρ' h7 h8
  have hok := hCoreR_ok L B D inv W wr ρ' h7 h8 hB hcap ha hc
  exact ⟨asg_run (B := B) (M := M) (S := S) E _ ρ' (hCoreR_good E L hpl hD B wr) hcl hok,
    e5, e3, e7, e8, ef⟩

theorem hCore1 (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B D inv : ℕ) (wr : Bool) (hB : 0 < B)
    (hcap : B * D + B * inv + D * B + 2 * B + D + inv ≤ W) :
    Core1 B W M (asgCmd E (henselDigitAssignments L B wr) : RMCmd R S) (L 0) (L 1) (L 3) (L 5)
      {L 3, L 5, L 6} (hδ B D inv wr) (HenselRegisterInvariant E L D inv) := by
  have hne : ∀ i j : Fin 12, i ≠ j → L i ≠ L j := fun i j h => L.injective.ne h
  intro ρ a hI ha
  obtain ⟨hcl, hc, i7, i8⟩ := hI
  set ρ' := upd (upd ρ (L 0) (ρ (L 0) - 1)) (L 1) a with hρ'
  have h1 : ρ' (L 1) = a := by simp [hρ']
  have h5 : ρ' (L 5) = ρ (L 5) := by
    simp [hρ', hne 5 0 (by decide), hne 5 1 (by decide)]
  have h7 : ρ' (L 7) = D := by
    simp [hρ', hne 7 0 (by decide), hne 7 1 (by decide), i7]
  have h8 : ρ' (L 8) = inv := by
    simp [hρ', hne 8 0 (by decide), hne 8 1 (by decide), i8]
  have hfr : ∀ r, (∀ i, r ≠ L i) → ρ' r = ρ r := fun r hr => by
    simp [hρ', hr 0, hr 1]
  have hcl' : Ex.Clean E 0 ρ' := clean_of_register_frame hpl hcl hfr
  obtain ⟨hrun, e5, e3, e7, e8, ef⟩ := henselRegisterStep (M := M) (S := S) E L hpl hD B D inv wr hB hcap ρ'
    hcl' (by rw [h1]; exact ha) (by rw [h5]; exact hc) h7 h8
  simp only [h1, h5] at e5 e3
  refine ⟨_, hrun, ?_, ?_, ?_, ?_⟩
  · simp only [hδ]; exact e5
  · simp only [hδ]; exact e3
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ef r hr.1 hr.2.1 hr.2.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine clean_of_register_frame hpl hcl ?_
      intro r hr
      rw [Function.update_of_ne (hr 3), ef r (hr 3) (hr 5) (hr 6), hfr r hr]
    · rw [Function.update_of_ne (hne 5 3 (by decide)), e5]
      exact henN_lt hB hc
    · rw [Function.update_of_ne (hne 7 3 (by decide)), e7]
    · rw [Function.update_of_ne (hne 8 3 (by decide)), e8]

theorem trSt1_hen (B D inv : ℕ) (wr : Bool) (x : ℕ) :
    ∀ l, trSt1 (hδ B D inv wr) B x 0 l = henC B D inv (fun l => dg B x l) l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => simp [trSt1, hδ, henC, ih]

/-- The Hensel pass on one slot. -/
theorem hPass1_exec (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B D inv : ℕ) (wr : Bool) (hB : 2 ≤ B)
    (hcap : B * D + B * inv + D * B + 2 * B + D + inv ≤ W)
    {w x : ℕ} (j : Fin S) (hw : 0 < w) (hM : M = B ^ (w - 1)) (hx : x < B ^ w)
    (ρ0 : Fin R → ℕ) (hI : HenselRegisterInvariant E L D inv ρ0) (hc0 : ρ0 (L 5) = 0)
    (hcnt : ρ0 (L 0) = w) (slot : Fin S → ℕ) (hs : slot j = x) :
    ∃ ρf : Fin R → ℕ, HenselRegisterInvariant E L D inv ρf ∧
      ρf (L 5) = henC B D inv (fun l => dg B x l) w ∧ ρf (L 0) = 0 ∧
      (∀ r, r ∉ ({L 3, L 5, L 6} : Finset (Fin R)) → r ≠ L 0 → r ≠ L 1 → ρf r = ρ0 r) ∧
      RMExec B W M (pass1 j (L 0) (L 1) (L 3) (asgCmd E (henselDigitAssignments L B wr) : RMCmd R S))
        ⟨ρ0, slot⟩
        ⟨ρf, upd slot j (if wr then ∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l
          else x)⟩ := by
  have hB0 : 0 < B := by omega
  have hne : ∀ i j : Fin 12, i ≠ j → L i ≠ L j := fun i j h => L.injective.ne h
  have hO : ∀ l, trO (hδ B D inv wr) B x 0 l =
      if wr then henq B D inv (fun l => dg B x l) l else dg B x l := by
    intro l
    cases wr <;> simp [trO, hδ, trSt1_hen, henq]
  obtain ⟨ρf, hIf, hcf, hc0', hfr, hex⟩ := pass1_trans (B := B) (W := W) (M := M) j
    (hCore1 (M := M) (S := S) (W := W) E L hpl hD B D inv wr hB0 hcap)
    (fun s a ha => by
      simp only [hδ]; split_ifs
      · exact henQ_lt hB0 _ _ _ _
      · exact ha)
    (by simp) (by simp [hne 0 3 (by decide), hne 0 5 (by decide), hne 0 6 (by decide)])
    (hne 0 1 (by decide)) (hne 5 3 (by decide)) hB hw hM hx (by omega) ρ0 hI hcnt slot hs
  refine ⟨ρf, hIf, ?_, hc0', hfr, ?_⟩
  · rw [hcf, hc0, trSt1_hen]
  · have e1 : ∑ l ∈ range w, trO (hδ B D inv wr) B x (ρ0 (L 5)) l * B ^ l =
        if wr then ∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l else x := by
      rw [hc0]
      cases wr
      · simp only [hO, Bool.false_eq_true, ite_false]
        rw [sum_dg, Nat.mod_eq_of_lt hx]
      · simp only [hO, ite_true]
    rw [e1] at hex
    exact hex

/-- The Hensel quotient is the true quotient when the division is exact and fits. -/
theorem hens_unique {B D inv w x Y : ℕ} (hB : 2 ≤ B) (hD : 0 < D) (hinv : D * inv % B = 1)
    (hcop : Nat.Coprime D B) (hxY : x = Y % B ^ w) (hdvd : D ∣ Y) (hq : Y / D < B ^ w) :
    ∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l = Y / D := by
  have hB0 : 0 < B := by omega
  have hs := hen_sum hB hD hinv (xs := fun l => dg B x l) (fun l => dg_lt hB0 x l) w
  rw [sum_dg] at hs
  have hZ : ∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l < B ^ w :=
    sum_digits_lt (d := henq B D inv (fun l => dg B x l)) hB0
      (fun l => henQ_lt hB0 _ _ _ _) w
  have h1 : D * (∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l) ≡
      D * (Y / D) [MOD B ^ w] := by
    unfold Nat.ModEq
    rw [hs, Nat.add_mul_mod_self_right, hxY, Nat.mod_mod, Nat.mod_mod, Nat.mul_div_cancel' hdvd]
  have h2 := Nat.ModEq.cancel_left_of_coprime (hcop.pow_right w).symm h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hZ hq

end Agafonov.Holzer
