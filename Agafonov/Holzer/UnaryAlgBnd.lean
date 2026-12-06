module
public import Agafonov.Holzer.UnaryRMExpr
@[expose] public section

/-!
# Bounding register expressions by a power of a common bound (Theorem 17)

`Ex.po e` is an exponent such that every value of every subexpression of `e` is at most
`Z ^ po e` when all registers and constants are at most `Z` (`Z ≥ 2`).  `Ex.ok_of_po` then shows
the capped evaluation condition `Ex.ok` from `Z ^ po e ≤ W`, which removes the cap bookkeeping
from the programs.  Only the registers read by the expression have to be bounded.
-/

namespace Agafonov.Holzer

variable {R : ℕ}

namespace Ex

/-- The exponent bounding the value of an expression and of all its subexpressions. -/
def po : Ex R → ℕ
  | reg _ => 1
  | const _ => 1
  | add a b => max (po a) (po b) + 1
  | sub a b => max (po a) (po b)
  | mul a b => po a + po b
  | div a b => max (po a) (po b)
  | mod a b => max (po a) (po b)

/-- All constants of the expression are at most `Z`. -/
def cle (Z : ℕ) : Ex R → Prop
  | reg _ => True
  | const n => n ≤ Z
  | add a b => cle Z a ∧ cle Z b
  | sub a b => cle Z a ∧ cle Z b
  | mul a b => cle Z a ∧ cle Z b
  | div a b => cle Z a ∧ cle Z b
  | mod a b => cle Z a ∧ cle Z b

/-- All divisors are positive. -/
def dpos (x : Fin R → ℕ) : Ex R → Prop
  | reg _ => True
  | const _ => True
  | add a b => dpos x a ∧ dpos x b
  | sub a b => dpos x a ∧ dpos x b
  | mul a b => dpos x a ∧ dpos x b
  | div a b => dpos x a ∧ dpos x b ∧ 0 < eval x b
  | mod a b => dpos x a ∧ dpos x b ∧ 0 < eval x b

theorem po_pos (e : Ex R) : 1 ≤ po e := by
  induction e with
  | reg _ => simp [po]
  | const _ => simp [po]
  | add a b _ _ => simp [po]
  | sub a b ha _ => simp only [po]; omega
  | mul a b ha hb => simp only [po]; omega
  | div a b ha _ => simp only [po]; omega
  | mod a b ha _ => simp only [po]; omega

theorem eval_le_pow {Z : ℕ} (hZ : 2 ≤ Z) {x : Fin R → ℕ} :
    ∀ {e : Ex R}, (∀ r ∈ regs e, x r ≤ Z) → cle Z e → eval x e ≤ Z ^ po e
  | reg r, hx, _ => by simpa [eval, po] using hx r (by simp [regs])
  | const n, _, h => by
    have h' : n ≤ Z := h
    simpa [eval, po] using h'
  | add a b, hx, h => by
    have ha := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.1
    have hb := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.2
    simp only [eval, po]
    have h1 : Z ^ po a ≤ Z ^ max (po a) (po b) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : Z ^ po b ≤ Z ^ max (po a) (po b) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3 : Z ^ (max (po a) (po b) + 1) = Z ^ max (po a) (po b) * Z := pow_succ _ _
    have h5 : Z ^ max (po a) (po b) * 2 ≤ Z ^ max (po a) (po b) * Z :=
      Nat.mul_le_mul_left _ hZ
    rw [h3]
    omega
  | sub a b, hx, h => by
    have ha := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.1
    simp only [eval, po]
    exact le_trans (le_trans (Nat.sub_le _ _) ha)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  | mul a b, hx, h => by
    have ha := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.1
    have hb := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.2
    simp only [eval, po]
    rw [pow_add]
    exact Nat.mul_le_mul ha hb
  | div a b, hx, h => by
    have ha := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.1
    simp only [eval, po]
    exact le_trans (le_trans (Nat.div_le_self _ _) ha)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  | mod a b, hx, h => by
    have ha := eval_le_pow hZ (fun r hr => hx r (by simp [regs, hr])) h.1
    simp only [eval, po]
    exact le_trans (le_trans (Nat.mod_le _ _) ha)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

theorem ok_of_po {Z W : ℕ} (hZ : 2 ≤ Z) {x : Fin R → ℕ} :
    ∀ {e : Ex R}, (∀ r ∈ regs e, x r ≤ Z) → cle Z e → dpos x e → Z ^ po e ≤ W → ok W x e
  | reg r, hx, _, _, hW => by
    simp only [ok]
    have := hx r (by simp [regs])
    have h2 : Z ≤ Z ^ po (reg r : Ex R) := by simp [po]
    omega
  | const n, _, h, _, hW => by
    simp only [ok]
    have h2 : Z ≤ Z ^ po (const n : Ex R) := by simp [po]
    simp only [cle] at h
    omega
  | add a b, hx, h, hd, hW => by
    have hpa : Z ^ po a ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    have hpb : Z ^ po b ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    refine ⟨ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.1 hd.1 hpa, ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.2 hd.2 hpb, ?_⟩
    have := eval_le_pow hZ hx (e := add a b) h
    exact le_trans this hW
  | sub a b, hx, h, hd, hW => by
    have hpa : Z ^ po a ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    have hpb : Z ^ po b ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    exact ⟨ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.1 hd.1 hpa, ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.2 hd.2 hpb⟩
  | mul a b, hx, h, hd, hW => by
    have hpa : Z ^ po a ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by have := po_pos b; simp only [po]; omega)) hW
    have hpb : Z ^ po b ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by have := po_pos a; simp only [po]; omega)) hW
    refine ⟨ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.1 hd.1 hpa, ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.2 hd.2 hpb, ?_⟩
    have := eval_le_pow hZ hx (e := mul a b) h
    exact le_trans this hW
  | div a b, hx, h, hd, hW => by
    have hpa : Z ^ po a ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    have hpb : Z ^ po b ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    exact ⟨ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.1 hd.1 hpa, ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.2 hd.2.1 hpb, hd.2.2⟩
  | mod a b, hx, h, hd, hW => by
    have hpa : Z ^ po a ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    have hpb : Z ^ po b ≤ W := le_trans (Nat.pow_le_pow_right (by omega)
      (by simp only [po]; omega)) hW
    exact ⟨ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.1 hd.1 hpa, ok_of_po hZ (fun r hr => hx r (by simp [regs, hr])) h.2 hd.2.1 hpb, hd.2.2⟩

end Ex

end Agafonov.Holzer
