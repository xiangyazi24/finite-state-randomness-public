module
public import Agafonov.Holzer.UnaryRMRegLib
@[expose] public section

/-!
# Arithmetic expressions over registers (Theorem 17, register layer)

`Ex R` is a small expression language over `R` registers with `+`, truncated `-`, `*`, `/`,
`%` and constants.  `Ex.comp` compiles an expression into `RMCmd`, evaluating into a
temporary register with a stack discipline; `Ex.comp_run` proves that the compiled command
computes the value and leaves every other register unchanged.  `assign` stores the value
into a destination register.
-/


namespace Agafonov.Holzer

variable {R S B W M : ℕ}

local notation "upd" => Function.update

inductive Ex (R : ℕ) : Type
  | reg : Fin R → Ex R
  | const : ℕ → Ex R
  | add : Ex R → Ex R → Ex R
  | sub : Ex R → Ex R → Ex R
  | mul : Ex R → Ex R → Ex R
  | div : Ex R → Ex R → Ex R
  | mod : Ex R → Ex R → Ex R

namespace Ex

def eval (x : Fin R → ℕ) : Ex R → ℕ
  | reg r => x r
  | const n => n
  | add a b => eval x a + eval x b
  | sub a b => eval x a - eval x b
  | mul a b => eval x a * eval x b
  | div a b => eval x a / eval x b
  | mod a b => eval x a % eval x b

/-- All intermediate values stay within the cap `W` and divisors are positive. -/
def ok (W : ℕ) (x : Fin R → ℕ) : Ex R → Prop
  | reg r => x r ≤ W
  | const n => n ≤ W
  | add a b => ok W x a ∧ ok W x b ∧ eval x a + eval x b ≤ W
  | sub a b => ok W x a ∧ ok W x b
  | mul a b => ok W x a ∧ ok W x b ∧ eval x a * eval x b ≤ W
  | div a b => ok W x a ∧ ok W x b ∧ 0 < eval x b
  | mod a b => ok W x a ∧ ok W x b ∧ 0 < eval x b

def regs : Ex R → List (Fin R)
  | reg r => [r]
  | const _ => []
  | add a b => regs a ++ regs b
  | sub a b => regs a ++ regs b
  | mul a b => regs a ++ regs b
  | div a b => regs a ++ regs b
  | mod a b => regs a ++ regs b

/-- Number of temporaries (from the stack base) used by the compiled code of `e`. -/
def dep : Ex R → ℕ
  | reg _ => 1
  | const _ => 1
  | add a b => max 4 (max (dep a) (dep b + 1))
  | sub a b => max 4 (max (dep a) (dep b + 1))
  | mul a b => max 4 (max (dep a) (dep b + 1))
  | div a b => max 4 (max (dep a) (dep b + 1))
  | mod a b => max 4 (max (dep a) (dep b + 1))

theorem dep_pos (e : Ex R) : 0 < dep e := by
  cases e <;> simp only [dep] <;> omega

theorem eval_le {W : ℕ} {x : Fin R → ℕ} : ∀ {e : Ex R}, ok W x e → eval x e ≤ W
  | reg _, h => h
  | const _, h => h
  | add _ _, h => h.2.2
  | sub _a _, h => le_trans (Nat.sub_le _ _) (eval_le h.1)
  | mul _ _, h => h.2.2
  | div _a _, h => le_trans (Nat.div_le_self _ _) (eval_le h.1)
  | mod _a _, h => le_trans (Nat.mod_le _ _) (eval_le h.1)

theorem eval_congr {x y : Fin R → ℕ} :
    ∀ {e : Ex R}, (∀ r ∈ regs e, x r = y r) → eval x e = eval y e
  | reg r, h => h r (by simp [regs])
  | const _, _ => rfl
  | add a b, h => by
    simp only [eval]
    rw [eval_congr (fun r hr => h r (by simp [regs, hr])),
      eval_congr (e := b) (fun r hr => h r (by simp [regs, hr]))]
  | sub a b, h => by
    simp only [eval]
    rw [eval_congr (fun r hr => h r (by simp [regs, hr])),
      eval_congr (e := b) (fun r hr => h r (by simp [regs, hr]))]
  | mul a b, h => by
    simp only [eval]
    rw [eval_congr (fun r hr => h r (by simp [regs, hr])),
      eval_congr (e := b) (fun r hr => h r (by simp [regs, hr]))]
  | div a b, h => by
    simp only [eval]
    rw [eval_congr (fun r hr => h r (by simp [regs, hr])),
      eval_congr (e := b) (fun r hr => h r (by simp [regs, hr]))]
  | mod a b, h => by
    simp only [eval]
    rw [eval_congr (fun r hr => h r (by simp [regs, hr])),
      eval_congr (e := b) (fun r hr => h r (by simp [regs, hr]))]

theorem ok_congr {W : ℕ} {x y : Fin R → ℕ} :
    ∀ {e : Ex R}, (∀ r ∈ regs e, x r = y r) → ok W x e → ok W y e
  | reg r, h, hk => by simp only [ok] at hk ⊢; rw [← h r (by simp [regs])]; exact hk
  | const _, _, hk => hk
  | add a b, h, hk => by
    have ha : ∀ r ∈ regs a, x r = y r := fun r hr => h r (by simp [regs, hr])
    have hb : ∀ r ∈ regs b, x r = y r := fun r hr => h r (by simp [regs, hr])
    simp only [ok] at hk ⊢
    rw [← eval_congr ha, ← eval_congr hb]
    exact ⟨ok_congr ha hk.1, ok_congr hb hk.2.1, hk.2.2⟩
  | sub a b, h, hk => by
    have ha : ∀ r ∈ regs a, x r = y r := fun r hr => h r (by simp [regs, hr])
    have hb : ∀ r ∈ regs b, x r = y r := fun r hr => h r (by simp [regs, hr])
    exact ⟨ok_congr ha hk.1, ok_congr hb hk.2⟩
  | mul a b, h, hk => by
    have ha : ∀ r ∈ regs a, x r = y r := fun r hr => h r (by simp [regs, hr])
    have hb : ∀ r ∈ regs b, x r = y r := fun r hr => h r (by simp [regs, hr])
    simp only [ok] at hk ⊢
    rw [← eval_congr ha, ← eval_congr hb]
    exact ⟨ok_congr ha hk.1, ok_congr hb hk.2.1, hk.2.2⟩
  | div a b, h, hk => by
    have ha : ∀ r ∈ regs a, x r = y r := fun r hr => h r (by simp [regs, hr])
    have hb : ∀ r ∈ regs b, x r = y r := fun r hr => h r (by simp [regs, hr])
    simp only [ok] at hk ⊢
    rw [← eval_congr hb]
    exact ⟨ok_congr ha hk.1, ok_congr hb hk.2.1, hk.2.2⟩
  | mod a b, h, hk => by
    have ha : ∀ r ∈ regs a, x r = y r := fun r hr => h r (by simp [regs, hr])
    have hb : ∀ r ∈ regs b, x r = y r := fun r hr => h r (by simp [regs, hr])
    simp only [ok] at hk ⊢
    rw [← eval_congr hb]
    exact ⟨ok_congr ha hk.1, ok_congr hb hk.2.1, hk.2.2⟩

end Ex

/-- Temporary registers `tmp 0, …, tmp (D-1)` and two zero scratch registers. -/
structure Env (R : ℕ) where
  D : ℕ
  tmp : ℕ → Fin R
  z1 : Fin R
  z2 : Fin R
  inj_aux : ∀ i j, i < D → j < D → tmp i = tmp j → i = j
  tz1_aux : ∀ i, i < D → tmp i ≠ z1
  tz2_aux : ∀ i, i < D → tmp i ≠ z2
  zz : z1 ≠ z2

namespace Env

variable (E : Env R)

theorem ne_tmp {i j : ℕ} (h : i ≠ j) (hi : i < E.D := by omega) (hj : j < E.D := by omega) :
    E.tmp i ≠ E.tmp j := fun e => h (E.inj_aux _ _ hi hj e)

theorem tz1 (i : ℕ) (hi : i < E.D := by omega) : E.tmp i ≠ E.z1 := E.tz1_aux i hi

theorem tz2 (i : ℕ) (hi : i < E.D := by omega) : E.tmp i ≠ E.z2 := E.tz2_aux i hi

/-- A register that is neither a temporary nor a scratch register. -/
def Plain (r : Fin R) : Prop := (∀ i, i < E.D → E.tmp i ≠ r) ∧ r ≠ E.z1 ∧ r ≠ E.z2

/-- The registers read by `e` are neither temporaries nor scratch. -/
def RegsOk (e : Ex R) : Prop := ∀ r ∈ e.regs, E.Plain r

end Env

namespace Ex

/-- Compile `e` so that its value ends in `E.tmp k`. -/
def comp (E : Env R) : Ex R → ℕ → RMCmd R S
  | reg r, k => copyRegister r (E.tmp k) E.z1
  | const n, k => setC (E.tmp k) n
  | add a b, k => .seq (comp E a k) (.seq (comp E b (k + 1))
      (.seq (addRegisters (E.tmp (k + 1)) (E.tmp k) E.z1) (clearRegister (E.tmp (k + 1)))))
  | sub a b, k => .seq (comp E a k) (.seq (comp E b (k + 1))
      (.seq (subtractRegisters (E.tmp (k + 1)) (E.tmp k) E.z1) (clearRegister (E.tmp (k + 1)))))
  | mul a b, k => .seq (comp E a k) (.seq (comp E b (k + 1))
      (.seq (multiplyRegisters (E.tmp k) (E.tmp (k + 1)) (E.tmp (k + 2)) E.z1 E.z2)
        (.seq (clearRegister (E.tmp k)) (.seq (clearRegister (E.tmp (k + 1)))
          (moveRegister (E.tmp (k + 2)) (E.tmp k))))))
  | div a b, k => .seq (comp E a k) (.seq (comp E b (k + 1))
      (.seq (divModRegisters (E.tmp k) (E.tmp (k + 1)) (E.tmp (k + 2)) (E.tmp (k + 3)) E.z1 E.z2)
        (.seq (clearRegister (E.tmp k)) (.seq (clearRegister (E.tmp (k + 1))) (.seq (clearRegister (E.tmp (k + 3)))
          (moveRegister (E.tmp (k + 2)) (E.tmp k)))))))
  | mod a b, k => .seq (comp E a k) (.seq (comp E b (k + 1))
      (.seq (divModRegisters (E.tmp k) (E.tmp (k + 1)) (E.tmp (k + 2)) (E.tmp (k + 3)) E.z1 E.z2)
        (.seq (clearRegister (E.tmp k)) (.seq (clearRegister (E.tmp (k + 1))) (.seq (clearRegister (E.tmp (k + 2)))
          (moveRegister (E.tmp (k + 3)) (E.tmp k)))))))

theorem RunR_of_eq {c : RMCmd R S} {x y y' : Fin R → ℕ} (h : registerRun B W M c x y)
    (e : y = y') : registerRun B W M c x y' := e ▸ h

/-- Scratch registers are zero and temporaries from `k` on are zero. -/
def Clean (E : Env R) (k : ℕ) (x : Fin R → ℕ) : Prop :=
  x E.z1 = 0 ∧ x E.z2 = 0 ∧ ∀ j, k ≤ j → j < E.D → x (E.tmp j) = 0

theorem Clean.upd_tmp {E : Env R} {k : ℕ} {x : Fin R → ℕ} (h : Clean E k x) (v : ℕ)
    (hk : k < E.D := by omega) :
    Clean E (k + 1) (upd x (E.tmp k) v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (E.tz1 k).symm]; exact h.1
  · rw [Function.update_of_ne (E.tz2 k).symm]; exact h.2.1
  · intro j hj hjD
    rw [Function.update_of_ne (E.ne_tmp (by omega))]; exact h.2.2 j (by omega) hjD

theorem Clean.tz {E : Env R} {k : ℕ} {x : Fin R → ℕ} (h : Clean E k x) {j : ℕ}
    (hk : k ≤ j := by omega) (hj : j < E.D := by omega) : x (E.tmp j) = 0 :=
  h.2.2 j hk hj

theorem agree_tmp {E : Env R} {b : Ex R} (hrb : E.RegsOk b) (k : ℕ) (x : Fin R → ℕ) (v : ℕ)
    (hk : k < E.D := by omega) :
    ∀ r ∈ b.regs, x r = (upd x (E.tmp k) v) r := fun r hr =>
  (Function.update_of_ne ((hrb r hr).1 k hk).symm _ _).symm

theorem eqS2 {x : Fin R → ℕ} {p q : Fin R} (hpq : p ≠ q) (hq : x q = 0) (a b v : ℕ) :
    upd (upd (upd (upd x p a) q b) p v) q 0 = upd x p v := by
  funext i
  by_cases h1 : i = p
  · subst h1; simp [hpq]
  · by_cases h2 : i = q
    · subst h2; simp [hq, hpq.symm]
    · simp [h1, h2]

theorem fin_add (E : Env R) (k : ℕ) (x2 : Fin R → ℕ) (va vb : ℕ) (hD : k + 4 ≤ E.D)
    (hc : Clean E (k + 2) x2) (h0 : x2 (E.tmp k) = va) (h1 : x2 (E.tmp (k + 1)) = vb)
    (hcap : va + vb ≤ W) :
    registerRun B W M (.seq (addRegisters (E.tmp (k + 1)) (E.tmp k) E.z1) (clearRegister (E.tmp (k + 1))) : RMCmd R S)
      x2 (upd (upd x2 (E.tmp k) (va + vb)) (E.tmp (k + 1)) 0) := by
  have n01 := E.ne_tmp (show k ≠ k + 1 by omega)
  have h3 := addR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1)) (E.tmp k) E.z1
    x2 n01.symm (E.tz1 (k + 1)) (E.tz1 k) hc.1 (by rw [h0, h1]; omega)
  have h4 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1))
    (upd x2 (E.tmp k) (x2 (E.tmp k) + x2 (E.tmp (k + 1))))
  rw [h0, h1] at h4
  rw [h0, h1] at h3
  exact registerRun.seq h3 h4

theorem fin_sub (E : Env R) (k : ℕ) (x2 : Fin R → ℕ) (va vb : ℕ) (hD : k + 4 ≤ E.D)
    (hc : Clean E (k + 2) x2) (h0 : x2 (E.tmp k) = va) (h1 : x2 (E.tmp (k + 1)) = vb)
    (hva : va ≤ W) (hvb : vb ≤ W) :
    registerRun B W M (.seq (subtractRegisters (E.tmp (k + 1)) (E.tmp k) E.z1) (clearRegister (E.tmp (k + 1))) : RMCmd R S)
      x2 (upd (upd x2 (E.tmp k) (va - vb)) (E.tmp (k + 1)) 0) := by
  have n01 := E.ne_tmp (show k ≠ k + 1 by omega)
  have h3 := subR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1)) (E.tmp k) E.z1
    x2 n01.symm (E.tz1 (k + 1)) (E.tz1 k) hc.1 (by rw [h1]; exact hvb) (by rw [h0]; exact hva)
  have h4 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1))
    (upd x2 (E.tmp k) (x2 (E.tmp k) - x2 (E.tmp (k + 1))))
  rw [h0, h1] at h4
  rw [h0, h1] at h3
  exact registerRun.seq h3 h4

theorem fin_mul (E : Env R) (k : ℕ) (X : Fin R → ℕ) (va vb : ℕ) (hD : k + 4 ≤ E.D)
    (hc : Clean E (k + 2) X) (h0 : X (E.tmp k) = va) (h1 : X (E.tmp (k + 1)) = vb)
    (hva : va ≤ W) (hvb : vb ≤ W) (hcap : va * vb ≤ W) :
    registerRun B W M (.seq (multiplyRegisters (E.tmp k) (E.tmp (k + 1)) (E.tmp (k + 2)) E.z1 E.z2)
      (.seq (clearRegister (E.tmp k)) (.seq (clearRegister (E.tmp (k + 1)))
        (moveRegister (E.tmp (k + 2)) (E.tmp k)))) : RMCmd R S)
      X (upd (upd X (E.tmp k) (va * vb)) (E.tmp (k + 1)) 0) := by
  have hz2 : X (E.tmp (k + 2)) = 0 := hc.tz
  have n01 := E.ne_tmp (show k ≠ k + 1 by omega)
  have n02 := E.ne_tmp (show k ≠ k + 2 by omega)
  have n12 := E.ne_tmp (show k + 1 ≠ k + 2 by omega)
  have s01 := n01.symm
  have s02 := n02.symm
  have s12 := n12.symm
  have m1 := mulR_run (B := B) (W := W) (M := M) (S := S) (E.tmp k) (E.tmp (k + 1))
    (E.tmp (k + 2)) E.z1 E.z2 X n01 n02 (E.tz1 k).symm.symm (E.tz2 k) n12 (E.tz1 (k + 1))
    (E.tz2 (k + 1)) (E.tz1 (k + 2)) (E.tz2 (k + 2)) E.zz hc.1 hc.2.1
    (by rw [h0]; exact hva) (by rw [h1]; exact hvb) (by rw [h0, h1]; exact hcap)
  rw [h0, h1] at m1
  have m2 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp k)
    (upd X (E.tmp (k + 2)) (va * vb))
  have m3 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1))
    (upd (upd X (E.tmp (k + 2)) (va * vb)) (E.tmp k) 0)
  refine RunR_of_eq (registerRun.seq m1 (registerRun.seq m2 (registerRun.seq m3
    (moveR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 2)) (E.tmp k) _ n02.symm ?_)))) ?_
  · simp [n01, s02, s12, hcap]
  · funext i
    by_cases e0 : i = E.tmp k
    · subst e0; simp [n01, s02, s12]
    by_cases e1 : i = E.tmp (k + 1)
    · subst e1; simp [n01, n12, s01, s02, s12]
    by_cases e2 : i = E.tmp (k + 2)
    · subst e2; simp [n01, s02, s12, hz2]
    simp [Function.update_apply, e0, e1, e2]

theorem fin_div (E : Env R) (k : ℕ) (X : Fin R → ℕ) (va vb : ℕ) (hD : k + 4 ≤ E.D)
    (hc : Clean E (k + 2) X) (h0 : X (E.tmp k) = va) (h1 : X (E.tmp (k + 1)) = vb)
    (hva : va ≤ W) (hvb : vb ≤ W) (hb0 : 0 < vb) :
    registerRun B W M (.seq (divModRegisters (E.tmp k) (E.tmp (k + 1)) (E.tmp (k + 2)) (E.tmp (k + 3))
        E.z1 E.z2)
      (.seq (clearRegister (E.tmp k)) (.seq (clearRegister (E.tmp (k + 1))) (.seq (clearRegister (E.tmp (k + 3)))
        (moveRegister (E.tmp (k + 2)) (E.tmp k))))) : RMCmd R S)
      X (upd (upd X (E.tmp k) (va / vb)) (E.tmp (k + 1)) 0) := by
  have hz2 : X (E.tmp (k + 2)) = 0 := hc.tz
  have hz3 : X (E.tmp (k + 3)) = 0 := hc.tz
  have n01 := E.ne_tmp (show k ≠ k + 1 by omega)
  have n02 := E.ne_tmp (show k ≠ k + 2 by omega)
  have n03 := E.ne_tmp (show k ≠ k + 3 by omega)
  have n12 := E.ne_tmp (show k + 1 ≠ k + 2 by omega)
  have n13 := E.ne_tmp (show k + 1 ≠ k + 3 by omega)
  have n23 := E.ne_tmp (show k + 2 ≠ k + 3 by omega)
  have s01 := n01.symm
  have s02 := n02.symm
  have s03 := n03.symm
  have s12 := n12.symm
  have s13 := n13.symm
  have s23 := n23.symm
  have m1 := divModR_run (B := B) (W := W) (M := M) (S := S) (E.tmp k) (E.tmp (k + 1))
    (E.tmp (k + 2)) (E.tmp (k + 3)) E.z1 E.z2 X n01 n02 n03 (E.tz1 k) (E.tz2 k) n12 n13
    (E.tz1 (k + 1)) (E.tz2 (k + 1)) n23 (E.tz1 (k + 2)) (E.tz2 (k + 2)) (E.tz1 (k + 3))
    (E.tz2 (k + 3)) E.zz (by rw [h1]; exact hb0) (by rw [h0]; exact hva)
    (by rw [h1]; exact hvb) hc.1 hc.2.1
  rw [h0, h1] at m1
  have m2 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp k)
    (upd (upd X (E.tmp (k + 2)) (va / vb)) (E.tmp (k + 3)) (va % vb))
  have m3 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1))
    (upd (upd (upd X (E.tmp (k + 2)) (va / vb)) (E.tmp (k + 3)) (va % vb)) (E.tmp k) 0)
  have m4 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 3))
    (upd (upd (upd (upd X (E.tmp (k + 2)) (va / vb)) (E.tmp (k + 3)) (va % vb)) (E.tmp k) 0)
      (E.tmp (k + 1)) 0)
  refine RunR_of_eq (registerRun.seq m1 (registerRun.seq m2 (registerRun.seq m3 (registerRun.seq m4
    (moveR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 2)) (E.tmp k) _ n02.symm ?_))))) ?_
  · have := Nat.div_le_self va vb
    simp [n01, n03, n23, s02, s12]
    omega
  · funext i
    by_cases e0 : i = E.tmp k
    · subst e0
      simp [n01, n03, n23, s02, s12]
    by_cases e1 : i = E.tmp (k + 1)
    · subst e1
      simp [n01, n03, n12, n13, n23, s01, s02, s12]
    by_cases e2 : i = E.tmp (k + 2)
    · subst e2
      simp [n01, n03, n23, s02, s12, hz2]
    by_cases e3 : i = E.tmp (k + 3)
    · subst e3
      simp [n01, n03, n23, s02, s03, s12, s13, s23, hz3]
    simp [Function.update_apply, e0, e1, e2, e3]

theorem fin_mod (E : Env R) (k : ℕ) (X : Fin R → ℕ) (va vb : ℕ) (hD : k + 4 ≤ E.D)
    (hc : Clean E (k + 2) X) (h0 : X (E.tmp k) = va) (h1 : X (E.tmp (k + 1)) = vb)
    (hva : va ≤ W) (hvb : vb ≤ W) (hb0 : 0 < vb) :
    registerRun B W M (.seq (divModRegisters (E.tmp k) (E.tmp (k + 1)) (E.tmp (k + 2)) (E.tmp (k + 3))
        E.z1 E.z2)
      (.seq (clearRegister (E.tmp k)) (.seq (clearRegister (E.tmp (k + 1))) (.seq (clearRegister (E.tmp (k + 2)))
        (moveRegister (E.tmp (k + 3)) (E.tmp k))))) : RMCmd R S)
      X (upd (upd X (E.tmp k) (va % vb)) (E.tmp (k + 1)) 0) := by
  have hz2 : X (E.tmp (k + 2)) = 0 := hc.tz
  have hz3 : X (E.tmp (k + 3)) = 0 := hc.tz
  have n01 := E.ne_tmp (show k ≠ k + 1 by omega)
  have n02 := E.ne_tmp (show k ≠ k + 2 by omega)
  have n03 := E.ne_tmp (show k ≠ k + 3 by omega)
  have n12 := E.ne_tmp (show k + 1 ≠ k + 2 by omega)
  have n13 := E.ne_tmp (show k + 1 ≠ k + 3 by omega)
  have n23 := E.ne_tmp (show k + 2 ≠ k + 3 by omega)
  have s01 := n01.symm
  have s02 := n02.symm
  have s03 := n03.symm
  have s12 := n12.symm
  have s13 := n13.symm
  have s23 := n23.symm
  have m1 := divModR_run (B := B) (W := W) (M := M) (S := S) (E.tmp k) (E.tmp (k + 1))
    (E.tmp (k + 2)) (E.tmp (k + 3)) E.z1 E.z2 X n01 n02 n03 (E.tz1 k) (E.tz2 k) n12 n13
    (E.tz1 (k + 1)) (E.tz2 (k + 1)) n23 (E.tz1 (k + 2)) (E.tz2 (k + 2)) (E.tz1 (k + 3))
    (E.tz2 (k + 3)) E.zz (by rw [h1]; exact hb0) (by rw [h0]; exact hva)
    (by rw [h1]; exact hvb) hc.1 hc.2.1
  rw [h0, h1] at m1
  have m2 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp k)
    (upd (upd X (E.tmp (k + 2)) (va / vb)) (E.tmp (k + 3)) (va % vb))
  have m3 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 1))
    (upd (upd (upd X (E.tmp (k + 2)) (va / vb)) (E.tmp (k + 3)) (va % vb)) (E.tmp k) 0)
  have m4 := clrR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 2))
    (upd (upd (upd (upd X (E.tmp (k + 2)) (va / vb)) (E.tmp (k + 3)) (va % vb)) (E.tmp k) 0)
      (E.tmp (k + 1)) 0)
  refine RunR_of_eq (registerRun.seq m1 (registerRun.seq m2 (registerRun.seq m3 (registerRun.seq m4
    (moveR_run (B := B) (W := W) (M := M) (S := S) (E.tmp (k + 3)) (E.tmp k) _ n03.symm ?_))))) ?_
  · have := Nat.mod_le va vb
    simp [n01, n02, s03, s13, s23]
    omega
  · funext i
    by_cases e0 : i = E.tmp k
    · subst e0
      simp [n01, n02, s03, s13, s23]
    by_cases e1 : i = E.tmp (k + 1)
    · subst e1
      simp [n01, n02, n12, n13, s01, s03, s13, s23]
    by_cases e2 : i = E.tmp (k + 2)
    · subst e2
      simp [n01, n02, n23, s02, s03, s12, s13, s23, hz2]
    by_cases e3 : i = E.tmp (k + 3)
    · subst e3
      simp [n01, n02, s03, s13, s23, hz3]
    simp [Function.update_apply, e0, e1, e2, e3]

theorem two_run (E : Env R) (a b : Ex R) (k : ℕ) (x : Fin R → ℕ) (hD : k + 2 ≤ E.D)
    (hrb : E.RegsOk b) (hkb : ok W x b) (hc : Clean E k x)
    (iha : registerRun B W M (comp E a k : RMCmd R S) x (upd x (E.tmp k) (eval x a)))
    (ihb : ∀ y, ok W y b → Clean E (k + 1) y →
      registerRun B W M (comp E b (k + 1) : RMCmd R S) y (upd y (E.tmp (k + 1)) (eval y b)))
    (c3 : RMCmd R S) (z : Fin R → ℕ)
    (h3 : ∀ X, X = upd (upd x (E.tmp k) (eval x a)) (E.tmp (k + 1)) (eval x b) →
      registerRun B W M c3 X z) :
    registerRun B W M (.seq (comp E a k) (.seq (comp E b (k + 1)) c3)) x z := by
  have hc1 := hc.upd_tmp (eval x a)
  have hkb' : ok W (upd x (E.tmp k) (eval x a)) b := ok_congr (agree_tmp hrb k x _) hkb
  have h2 := ihb _ hkb' hc1
  have e := eval_congr (agree_tmp hrb k x (eval x a))
  rw [← e] at h2
  exact registerRun.seq iha (registerRun.seq h2 (h3 _ rfl))

theorem facts (E : Env R) {k : ℕ} {x X : Fin R → ℕ} {va vb : ℕ} (hD : k + 2 ≤ E.D)
    (hc : Clean E k x) (hX : X = upd (upd x (E.tmp k) va) (E.tmp (k + 1)) vb) :
    X (E.tmp k) = va ∧ X (E.tmp (k + 1)) = vb ∧ Clean E (k + 2) X ∧ x (E.tmp (k + 1)) = 0 := by
  have n01 := E.ne_tmp (show k ≠ k + 1 by omega)
  refine ⟨?_, ?_, ?_, hc.tz⟩
  · subst hX; simp [n01]
  · subst hX; simp
  · subst hX; exact (hc.upd_tmp va).upd_tmp vb

theorem comp_run (E : Env R) : ∀ (e : Ex R) (k : ℕ) (x : Fin R → ℕ),
    E.RegsOk e → ok W x e → Clean E k x → k + dep e ≤ E.D →
    registerRun B W M (comp E e k : RMCmd R S) x (upd x (E.tmp k) (eval x e))
  | reg r, k, x, hr, hk, hc, hD => by
    have hr' := hr r (by simp [regs])
    have hkD : k < E.D := by simp only [dep] at hD; omega
    exact copyR_run r (E.tmp k) E.z1 x (hr'.1 k hkD).symm hr'.2.1 (E.tz1 k) hc.1 hk
  | const n, k, x, _, hk, _, _ => setC_run (E.tmp k) n x hk
  | add a b, k, x, hr, hk, hc, hD => by
    have hra : E.RegsOk a := fun r hr' => hr r (by simp [regs, hr'])
    have hrb : E.RegsOk b := fun r hr' => hr r (by simp [regs, hr'])
    have hD4 : k + 4 ≤ E.D := by simp only [dep] at hD; omega
    have hDa : k + dep a ≤ E.D := by simp only [dep] at hD; omega
    have hDb : k + 1 + dep b ≤ E.D := by simp only [dep] at hD; omega
    have hD2 : k + 2 ≤ E.D := by omega
    obtain ⟨hka, hkb, hsum⟩ := hk
    refine two_run E a b k x hD2 hrb hkb hc (comp_run E a k x hra hka hc hDa)
      (fun y hy hcy => comp_run E b (k + 1) y hrb hy hcy hDb) _ _ (fun X hX => ?_)
    obtain ⟨h0, h1, hcl, hx1⟩ := facts E hD2 hc hX
    exact RunR_of_eq (fin_add E k X _ _ hD4 hcl h0 h1 hsum)
      (by rw [hX]; exact eqS2 (E.ne_tmp (by omega)) hx1 _ _ _)
  | sub a b, k, x, hr, hk, hc, hD => by
    have hra : E.RegsOk a := fun r hr' => hr r (by simp [regs, hr'])
    have hrb : E.RegsOk b := fun r hr' => hr r (by simp [regs, hr'])
    have hD4 : k + 4 ≤ E.D := by simp only [dep] at hD; omega
    have hDa : k + dep a ≤ E.D := by simp only [dep] at hD; omega
    have hDb : k + 1 + dep b ≤ E.D := by simp only [dep] at hD; omega
    have hD2 : k + 2 ≤ E.D := by omega
    obtain ⟨hka, hkb⟩ := hk
    refine two_run E a b k x hD2 hrb hkb hc (comp_run E a k x hra hka hc hDa)
      (fun y hy hcy => comp_run E b (k + 1) y hrb hy hcy hDb) _ _ (fun X hX => ?_)
    obtain ⟨h0, h1, hcl, hx1⟩ := facts E hD2 hc hX
    exact RunR_of_eq (fin_sub E k X _ _ hD4 hcl h0 h1 (eval_le hka) (eval_le hkb))
      (by rw [hX]; exact eqS2 (E.ne_tmp (by omega)) hx1 _ _ _)
  | mul a b, k, x, hr, hk, hc, hD => by
    have hra : E.RegsOk a := fun r hr' => hr r (by simp [regs, hr'])
    have hrb : E.RegsOk b := fun r hr' => hr r (by simp [regs, hr'])
    have hD4 : k + 4 ≤ E.D := by simp only [dep] at hD; omega
    have hDa : k + dep a ≤ E.D := by simp only [dep] at hD; omega
    have hDb : k + 1 + dep b ≤ E.D := by simp only [dep] at hD; omega
    have hD2 : k + 2 ≤ E.D := by omega
    obtain ⟨hka, hkb, hsum⟩ := hk
    refine two_run E a b k x hD2 hrb hkb hc (comp_run E a k x hra hka hc hDa)
      (fun y hy hcy => comp_run E b (k + 1) y hrb hy hcy hDb) _ _ (fun X hX => ?_)
    obtain ⟨h0, h1, hcl, hx1⟩ := facts E hD2 hc hX
    exact RunR_of_eq (fin_mul E k X _ _ hD4 hcl h0 h1 (eval_le hka) (eval_le hkb) hsum)
      (by rw [hX]; exact eqS2 (E.ne_tmp (by omega)) hx1 _ _ _)
  | div a b, k, x, hr, hk, hc, hD => by
    have hra : E.RegsOk a := fun r hr' => hr r (by simp [regs, hr'])
    have hrb : E.RegsOk b := fun r hr' => hr r (by simp [regs, hr'])
    have hD4 : k + 4 ≤ E.D := by simp only [dep] at hD; omega
    have hDa : k + dep a ≤ E.D := by simp only [dep] at hD; omega
    have hDb : k + 1 + dep b ≤ E.D := by simp only [dep] at hD; omega
    have hD2 : k + 2 ≤ E.D := by omega
    obtain ⟨hka, hkb, hpos⟩ := hk
    refine two_run E a b k x hD2 hrb hkb hc (comp_run E a k x hra hka hc hDa)
      (fun y hy hcy => comp_run E b (k + 1) y hrb hy hcy hDb) _ _ (fun X hX => ?_)
    obtain ⟨h0, h1, hcl, hx1⟩ := facts E hD2 hc hX
    exact RunR_of_eq (fin_div E k X _ _ hD4 hcl h0 h1 (eval_le hka) (eval_le hkb) hpos)
      (by rw [hX]; exact eqS2 (E.ne_tmp (by omega)) hx1 _ _ _)
  | mod a b, k, x, hr, hk, hc, hD => by
    have hra : E.RegsOk a := fun r hr' => hr r (by simp [regs, hr'])
    have hrb : E.RegsOk b := fun r hr' => hr r (by simp [regs, hr'])
    have hD4 : k + 4 ≤ E.D := by simp only [dep] at hD; omega
    have hDa : k + dep a ≤ E.D := by simp only [dep] at hD; omega
    have hDb : k + 1 + dep b ≤ E.D := by simp only [dep] at hD; omega
    have hD2 : k + 2 ≤ E.D := by omega
    obtain ⟨hka, hkb, hpos⟩ := hk
    refine two_run E a b k x hD2 hrb hkb hc (comp_run E a k x hra hka hc hDa)
      (fun y hy hcy => comp_run E b (k + 1) y hrb hy hcy hDb) _ _ (fun X hX => ?_)
    obtain ⟨h0, h1, hcl, hx1⟩ := facts E hD2 hc hX
    exact RunR_of_eq (fin_mod E k X _ _ hD4 hcl h0 h1 (eval_le hka) (eval_le hkb) hpos)
      (by rw [hX]; exact eqS2 (E.ne_tmp (by omega)) hx1 _ _ _)

end Ex

open Ex

/-- Assign the value of `e` to the (non-temporary) register `d`. -/
def assign (E : Env R) (d : Fin R) (e : Ex R) : RMCmd R S :=
  .seq (Ex.comp E e 0) (.seq (clearRegister d) (moveRegister (E.tmp 0) d))

theorem Clean.upd_other {E : Env R} {k : ℕ} {x : Fin R → ℕ} (h : Clean E k x) {d : Fin R}
    (hd : ∀ i, i < E.D → E.tmp i ≠ d) (h1 : d ≠ E.z1) (h2 : d ≠ E.z2) (v : ℕ) :
    Clean E k (upd x d v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne h1.symm]; exact h.1
  · rw [Function.update_of_ne h2.symm]; exact h.2.1
  · intro j hj hjD
    rw [Function.update_of_ne (hd j hjD)]; exact h.2.2 j hj hjD

theorem assign_run (E : Env R) (d : Fin R) (e : Ex R) (x : Fin R → ℕ)
    (hr : E.RegsOk e) (hk : Ex.ok W x e) (hc : Clean E 0 x) (hD : Ex.dep e ≤ E.D)
    (hd : ∀ i, i < E.D → E.tmp i ≠ d) :
    registerRun B W M (assign E d e : RMCmd R S) x (upd x d (Ex.eval x e)) := by
  have hD0 : 0 < E.D := lt_of_lt_of_le (Ex.dep_pos e) hD
  have hd0 := hd 0 hD0
  have hz : x (E.tmp 0) = 0 := hc.2.2 0 le_rfl hD0
  have hv := Ex.eval_le hk
  have m1 := Ex.comp_run (B := B) (M := M) (S := S) E e 0 x hr hk hc (by omega)
  have m2 := clrR_run (B := B) (W := W) (M := M) (S := S) d
    (upd x (E.tmp 0) (Ex.eval x e))
  refine RunR_of_eq (registerRun.seq m1 (registerRun.seq m2
    (moveR_run (B := B) (W := W) (M := M) (S := S) (E.tmp 0) d _ hd0 ?_))) ?_
  · simp [hd0, hv]
  · funext i
    by_cases e0 : i = E.tmp 0
    · subst e0; simp [hd0, hz]
    by_cases e1 : i = d
    · subst e1; simp [hd0]
    simp [Function.update_apply, e0, e1]

end Agafonov.Holzer
