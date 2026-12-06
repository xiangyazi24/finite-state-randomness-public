module
public import Agafonov.Holzer.UnaryAlgEx
public import Agafonov.Holzer.UnaryAlgBnd
public import Agafonov.Holzer.UnaryDiag
@[expose] public section

/-!
# Table lookup on registers (Theorem 17, register layer)

`lkF n a` is the register file after the lookup program: from the state register `rS`, the view
index `rV` and the code `rE0` it computes the defined flag `rDef`, the destination `rDst` and the
moves `rMv h`, mirroring `Diag.codeAct`.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

local notation "upd" => Function.update

abbrev rS (n : ℕ) : Fin (Rn n) := rg n 0
abbrev rM (n : ℕ) : Fin (Rn n) := rg n 1
abbrev rE (n : ℕ) : Fin (Rn n) := rg n 2
abbrev rAl (n : ℕ) : Fin (Rn n) := rg n 3
abbrev rE0 (n : ℕ) : Fin (Rn n) := rg n 4
abbrev rQ (n : ℕ) : Fin (Rn n) := rg n 5
abbrev rWd (n : ℕ) : Fin (Rn n) := rg n 6
abbrev rV (n : ℕ) : Fin (Rn n) := rg n 7
abbrev rDef (n : ℕ) : Fin (Rn n) := rg n 8
abbrev rDst (n : ℕ) : Fin (Rn n) := rg n 9
abbrev rPos (n : ℕ) : Fin (Rn n) := rg n 24
abbrev rX (n : ℕ) : Fin (Rn n) := rg n 25
abbrev rC (n : ℕ) : Fin (Rn n) := rg n 26
abbrev rP2 (n : ℕ) : Fin (Rn n) := rg n 27
abbrev rLt (n : ℕ) : Fin (Rn n) := rg n 28
/-- The move register of head `h`. -/
abbrev rMv (n h : ℕ) : Fin (Rn n) := rg n (80 + 8 * h)

theorem RT.asgZ {R S : ℕ} {α : Type} {B : ℕ} (E : Env R) (d : Fin R) (e : Ex R)
    (hr : E.RegsOk e) (hD : Ex.dep e ≤ E.D)
    (hd : E.Plain d) (f : ℕ → α → Fin R → ℕ) (H : ℕ → ℕ → α → (Fin S → ℕ) → Prop) (Z : α → ℕ)
    (hC : ∀ W M a sl, H W M a sl → Ex.Clean E 0 (f W a))
    (hZ : ∀ W M a sl, H W M a sl → 2 ≤ Z a)
    (hx : ∀ W M a sl, H W M a sl → ∀ r ∈ e.regs, f W a r ≤ Z a)
    (hc : ∀ W M a sl, H W M a sl → Ex.cle (Z a) e)
    (hdp : ∀ W M a sl, H W M a sl → Ex.dpos (f W a) e)
    (hW : ∀ W M a sl, H W M a sl → Z a ^ Ex.po e ≤ W) :
    RT (S := S) B (fun W M a s => s.reg = f W a ∧ H W M a s.slot)
      (fun W M a s => s.reg = upd (f W a) d (Ex.eval (f W a) e) ∧ H W M a s.slot) :=
  RT.asgE E d e hr hD hd f H hC (fun W M a sl h =>
    Ex.ok_of_po (hZ W M a sl h) (hx W M a sl h) (hc W M a sl h) (hdp W M a sl h) (hW W M a sl h))

/-- The ghost data of a lookup: the initial register file and the common bound. -/
abbrev LkG (n : ℕ) := (Fin (Rn n) → ℕ) × ℕ

def posE (n : ℕ) : Ex (Rn n) :=
  .add (.add (.add (.reg (rQ n)) (.const 2)) (.reg (rQ n)))
    (.mul (.add (.mul (.reg (rS n)) (.const (3 ^ (n + 1)))) (.reg (rV n)))
      (.add (.reg (rQ n)) (.const (1 + 2 * (n + 1)))))

def ltE (n : ℕ) : Ex (Rn n) :=
  .sub (.sub (.reg (rQ n)) (.reg (rS n))) (.sub (.sub (.reg (rQ n)) (.reg (rS n))) (.const 1))

def defE (n : ℕ) : Ex (Rn n) := .mul (.mod (.reg (rX n)) (.const 2)) (.reg (rLt n))
def halfE (n : ℕ) : Ex (Rn n) := .div (.reg (rX n)) (.const 2)
def dstE (n : ℕ) : Ex (Rn n) := .mod (.mod (.reg (rX n)) (.reg (rP2 n))) (.reg (rQ n))
def divP2E (n : ℕ) : Ex (Rn n) := .div (.reg (rX n)) (.reg (rP2 n))
def mvE (n : ℕ) : Ex (Rn n) := .mod (.mod (.reg (rX n)) (.const 4)) (.const 3)
def div4E (n : ℕ) : Ex (Rn n) := .div (.reg (rX n)) (.const 4)

def lk1 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := upd a.1 (rPos n) (Ex.eval a.1 (posE n))
def lk2 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := upd (lk1 a) (rLt n) (Ex.eval (lk1 a) (ltE n))
def lk3 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ :=
  upd (upd (lk2 a) (rX n) (lk2 a (rE0 n) / 2 ^ lk2 a (rPos n))) (rC n) 0
def lk4 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := upd (lk3 a) (rDef n) (Ex.eval (lk3 a) (defE n))
def lk5 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := upd (lk4 a) (rX n) (Ex.eval (lk4 a) (halfE n))
def lk6 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ :=
  upd (upd (lk5 a) (rP2 n) (2 ^ lk5 a (rQ n))) (rC n) 0
def lk7 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := upd (lk6 a) (rDst n) (Ex.eval (lk6 a) (dstE n))
def lk8 {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := upd (lk7 a) (rX n) (Ex.eval (lk7 a) (divP2E n))

def mvStep (n : ℕ) (ρ : Fin (Rn n) → ℕ) (h : ℕ) : Fin (Rn n) → ℕ :=
  upd (upd ρ (rMv n h) (ρ (rX n) % 4 % 3)) (rX n) (ρ (rX n) / 4)

def lkG {n : ℕ} (m : ℕ) (a : LkG n) : Fin (Rn n) → ℕ := (List.range m).foldl (mvStep n) (lk8 a)

theorem lkG_zero {n : ℕ} (a : LkG n) : lkG 0 a = lk8 a := rfl

theorem lkG_succ {n : ℕ} (m : ℕ) (a : LkG n) : lkG (m + 1) a = mvStep n (lkG m a) m := by
  simp [lkG, List.range_succ, List.foldl_append]

def lkF {n : ℕ} (a : LkG n) : Fin (Rn n) → ℕ := lkG (n + 1) a

structure LkH (n W : ℕ) (a : LkG n) (X : Prop := True) : Prop where
  hc : Ex.Clean (registerEnv n) 0 a.1
  hZ : 4 ≤ a.2
  hq : 0 < a.1 (rQ n)
  hs : a.1 (rS n) ≤ a.2
  hv : a.1 (rV n) ≤ a.2
  hqz : a.1 (rQ n) ≤ a.2
  he : a.1 (rE0 n) ≤ a.2
  hk1 : 3 ^ (n + 1) ≤ a.2
  hk2 : 1 + 2 * (n + 1) ≤ a.2
  hp2 : 2 ^ a.1 (rQ n) ≤ a.2
  hW : a.2 ^ 6 ≤ W
  hX : X

theorem LkH.pow_le {n W : ℕ} {a : LkG n} {X : Prop} (h : LkH n W a X) {p : ℕ} (hp : p ≤ 6) :
    a.2 ^ p ≤ W :=
  le_trans (Nat.pow_le_pow_right (by have := h.hZ; omega) hp) h.hW

theorem lookup_chain (n B : ℕ) {S : ℕ} {γ : Type} (g : γ → LkG n)
    (Sp : ℕ → ℕ → γ → (Fin S → ℕ) → Prop) :
    RT (S := S) B (fun W M a s => s.reg = (g a).1 ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lkF (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) := by
  have hD : (registerEnv n).D = 12 := rfl
  -- step 1: pos
  have s1 : RT (S := S) B (fun W M (a : γ) s => s.reg = (g a).1 ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk1 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.asgZ (registerEnv n) (rPos n) (posE n)
      (by simp (disch := omega) [Env.RegsOk, Ex.regs, posE, plain_lt])
      (by rw [hD]; simp [Ex.dep, posE])
      (plain_ge (by omega) (by omega)) (fun _ a => (g a).1) (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
      (fun W M a sl h => h.hc) (fun W M a sl h => by have := h.hZ; omega)
      (fun W M a sl h => by
        obtain ⟨hc, hZ, hq, hs, hv, hqz, he, hk1, hk2, hp2, hW, _⟩ := h
        simp [Ex.regs, posE]; omega)
      (fun W M a sl h => by
        obtain ⟨hc, hZ, hq, hs, hv, hqz, he, hk1, hk2, hp2, hW, _⟩ := h
        simp [Ex.cle, posE]; omega)
      (fun W M a sl h => by simp [Ex.dpos, posE])
      (fun W M a sl h => h.pow_le (by simp [Ex.po, posE]))
  have hW1 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → a.2 ≤ W := fun {W a X} h => by
    simpa using h.pow_le (p := 1) (by omega)
  have hW2 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → 2 ≤ W := fun {W a X} h => by
    have := hW1 h; have := h.hZ; omega
  have hpos : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.eval a.1 (posE n) ≤ a.2 ^ 6 := by
    intro W a X h
    have hx : ∀ r ∈ (posE n).regs, a.1 r ≤ a.2 := by
      obtain ⟨hc, hZ, hq, hs, hv, hqz, he, hk1, hk2, hp2, hW, _⟩ := h
      simp [Ex.regs, posE]; omega
    have hc : Ex.cle a.2 (posE n) := by
      obtain ⟨hc, hZ, hq, hs, hv, hqz, he, hk1, hk2, hp2, hW, _⟩ := h
      simp [Ex.cle, posE]; omega
    have := Ex.eval_le_pow (by have := h.hZ; omega) hx hc
    exact le_trans this (Nat.pow_le_pow_right (by have := h.hZ; omega) (by simp [Ex.po, posE]))
  have c1 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk1 a) := fun h =>
    clean_updP h.hc (plain_ge (by omega) (by omega)) _
  have c2 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk2 a) := fun h =>
    clean_updP (c1 h) (plain_ge (by omega) (by omega)) _
  have c3 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk3 a) := fun h =>
    clean_updP (clean_updP (c2 h) (plain_ge (by omega) (by omega)) _)
      (plain_ge (by omega) (by omega)) _
  have c4 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk4 a) := fun h =>
    clean_updP (c3 h) (plain_lt (by omega)) _
  have c5 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk5 a) := fun h =>
    clean_updP (c4 h) (plain_ge (by omega) (by omega)) _
  have c6 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk6 a) := fun h =>
    clean_updP (clean_updP (c5 h) (plain_ge (by omega) (by omega)) _)
      (plain_ge (by omega) (by omega)) _
  have c7 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk7 a) := fun h =>
    clean_updP (c6 h) (plain_lt (by omega)) _
  -- value lemmas
  have v3 : ∀ a : LkG n, lk3 a (rX n) = a.1 (rE0 n) / 2 ^ Ex.eval a.1 (posE n) := by
    intro a; simp (disch := omega) [lk3, lk2, lk1, Function.update_apply, rg_eq_iff]
  have v4 : ∀ a : LkG n, lk4 a (rX n) = lk3 a (rX n) := by
    intro a; simp (disch := omega) [lk4, Function.update_apply, rg_eq_iff]
  have v5 : ∀ a : LkG n, lk5 a (rX n) = lk3 a (rX n) / 2 := by
    intro a; simp (disch := omega) [lk5, lk4, Ex.eval, halfE, Function.update_apply, rg_eq_iff]
  have v6 : ∀ a : LkG n, lk6 a (rX n) = lk5 a (rX n) := by
    intro a; simp (disch := omega) [lk6, Function.update_apply, rg_eq_iff]
  have v6p : ∀ a : LkG n, lk6 a (rP2 n) = 2 ^ a.1 (rQ n) := by
    intro a
    simp (disch := omega) [lk6, lk5, lk4, lk3, lk2, lk1, Function.update_apply, rg_eq_iff]
  have v6q : ∀ a : LkG n, lk6 a (rQ n) = a.1 (rQ n) := by
    intro a
    simp (disch := omega) [lk6, lk5, lk4, lk3, lk2, lk1, Function.update_apply, rg_eq_iff]
  have v7 : ∀ a : LkG n, lk7 a (rX n) = lk5 a (rX n) := by
    intro a; simp (disch := omega) [lk7, v6, Function.update_apply, rg_eq_iff]
  have v7p : ∀ a : LkG n, lk7 a (rP2 n) = 2 ^ a.1 (rQ n) := by
    intro a; simp (disch := omega) [lk7, v6p, Function.update_apply, rg_eq_iff]
  have v7q : ∀ a : LkG n, lk7 a (rQ n) = a.1 (rQ n) := by
    intro a; simp (disch := omega) [lk7, v6q, Function.update_apply, rg_eq_iff]
  have b3 : ∀ a : LkG n, lk3 a (rX n) ≤ a.1 (rE0 n) := fun a => by
    rw [v3]; exact Nat.div_le_self _ _
  have b5 : ∀ a : LkG n, lk5 a (rX n) ≤ a.1 (rE0 n) := fun a => by
    rw [v5]; exact le_trans (Nat.div_le_self _ _) (b3 a)
  -- step 2: lt flag
  have s2 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk1 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk2 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.asgZ (registerEnv n) (rLt n) (ltE n)
      (by simp (disch := omega) [Env.RegsOk, Ex.regs, ltE, plain_lt])
      (by rw [hD]; simp [Ex.dep, ltE])
      (plain_ge (by omega) (by omega)) (fun _ a => lk1 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
      (fun W M a sl h => c1 h) (fun W M a sl h => by have := h.hZ; omega)
      (fun W M a sl h => by
        obtain ⟨hc, hZ, hq, hs, hv, hqz, he, hk1, hk2, hp2, hW, _⟩ := h
        simp (disch := omega) [Ex.regs, ltE, lk1, Function.update_apply, rg_eq_iff]; omega)
      (fun W M a sl h => by simp [Ex.cle, ltE]; have := h.hZ; omega)
      (fun W M a sl h => by simp [Ex.dpos, ltE])
      (fun W M a sl h => h.pow_le (by simp [Ex.po, ltE]))
  -- step 3: shift
  have s3 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk2 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk3 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.shrE (registerEnv n) (rE0 n) (rPos n) (rX n) (rC n)
      (plain_lt (by omega)) (plain_ge (by omega) (by omega)) (plain_ge (by omega) (by omega))
      (plain_ge (by omega) (by omega))
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 25 < 80 + 8 * (n + 1)), rg_val (by omega : 4 < 80 + 8 * (n + 1))] at this)
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 25 < 80 + 8 * (n + 1)), rg_val (by omega : 24 < 80 + 8 * (n + 1))] at this)
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 25 < 80 + 8 * (n + 1)), rg_val (by omega : 26 < 80 + 8 * (n + 1))] at this)
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 26 < 80 + 8 * (n + 1)), rg_val (by omega : 4 < 80 + 8 * (n + 1))] at this)
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 26 < 80 + 8 * (n + 1)), rg_val (by omega : 24 < 80 + 8 * (n + 1))] at this)
      (by rw [hD]; omega) (fun _ a => lk2 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl))
      (fun W M a sl h => c2 h)
      (fun W M a sl h => by
        have := h.he; have := hW1 h
        simp (disch := omega) [lk2, lk1, Function.update_apply, rg_eq_iff]; omega)
      (fun W M a sl h => by
        have := hpos h; have := h.pow_le (p := 6) le_rfl
        simp (disch := omega) [lk2, lk1, Function.update_apply, rg_eq_iff]; omega)
      (fun W M a sl h => hW2 h)
  have v3l : ∀ a : LkG n, lk3 a (rLt n) ≤ 1 := by
    intro a
    have h1 : lk3 a (rLt n) = Ex.eval (lk1 a) (ltE n) := by
      simp (disch := omega) [lk3, lk2, Function.update_apply, rg_eq_iff]
    rw [h1]; simp only [Ex.eval, ltE]; omega
  have v4q : ∀ a : LkG n, lk4 a (rQ n) = a.1 (rQ n) := by
    intro a
    simp (disch := omega) [lk4, lk3, lk2, lk1, Function.update_apply, rg_eq_iff]
  have v5q : ∀ a : LkG n, lk5 a (rQ n) = a.1 (rQ n) := by
    intro a; simp (disch := omega) [lk5, v4q, Function.update_apply, rg_eq_iff]
  -- step 4: defined flag
  have s4 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk3 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk4 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.asgZ (registerEnv n) (rDef n) (defE n)
      (by simp (disch := omega) [Env.RegsOk, Ex.regs, defE, plain_ge])
      (by rw [hD]; simp [Ex.dep, defE])
      (plain_lt (by omega)) (fun _ a => lk3 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
      (fun W M a sl h => c3 h) (fun W M a sl h => by have := h.hZ; omega)
      (fun W M a sl h => by
        show ∀ r ∈ (defE n).regs, lk3 (g a) r ≤ (g a).2
        intro r hr
        simp only [Ex.regs, defE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.append_nil] at hr
        have := h.he; have := b3 (g a); have := h.hZ; have := v3l (g a)
        rcases hr with hr | hr <;> subst hr <;> omega)
      (fun W M a sl h => by simp [Ex.cle, defE]; have := h.hZ; omega)
      (fun W M a sl h => by simp [Ex.dpos, defE, Ex.eval])
      (fun W M a sl h => h.pow_le (by simp [Ex.po, defE]))
  -- step 5: halve
  have s5 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk4 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk5 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.asgZ (registerEnv n) (rX n) (halfE n)
      (by simp (disch := omega) [Env.RegsOk, Ex.regs, halfE, plain_ge])
      (by rw [hD]; simp [Ex.dep, halfE])
      (plain_ge (by omega) (by omega)) (fun _ a => lk4 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
      (fun W M a sl h => c4 h) (fun W M a sl h => by have := h.hZ; omega)
      (fun W M a sl h => by
        show ∀ r ∈ (halfE n).regs, lk4 (g a) r ≤ (g a).2
        intro r hr
        simp only [Ex.regs, halfE, List.mem_cons, List.not_mem_nil, or_false,
          List.append_nil] at hr
        have := h.he; have := b3 (g a); have := v4 (g a)
        subst hr; omega)
      (fun W M a sl h => by simp [Ex.cle, halfE]; have := h.hZ; omega)
      (fun W M a sl h => by simp [Ex.dpos, halfE, Ex.eval])
      (fun W M a sl h => h.pow_le (by simp [Ex.po, halfE]))
  -- step 6: 2^q
  have s6 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk5 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk6 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.pow2E (registerEnv n) (rQ n) (rP2 n) (rC n)
      (plain_lt (by omega)) (plain_ge (by omega) (by omega)) (plain_ge (by omega) (by omega))
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 27 < 80 + 8 * (n + 1)), rg_val (by omega : 5 < 80 + 8 * (n + 1))] at this)
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 27 < 80 + 8 * (n + 1)), rg_val (by omega : 26 < 80 + 8 * (n + 1))] at this)
      (fun h => by have := congrArg Fin.val h; simp [rg_val (by omega : 26 < 80 + 8 * (n + 1)), rg_val (by omega : 5 < 80 + 8 * (n + 1))] at this)
      (by rw [hD]; omega) (fun _ a => lk5 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl))
      (fun W M a sl h => c5 h)
      (fun W M a sl h => by
        have := h.hp2; have := hW1 h
        show 2 ^ lk5 (g a) (rQ n) ≤ W
        rw [v5q]; omega)
  -- step 7: destination
  have s7 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk6 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk7 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.asgZ (registerEnv n) (rDst n) (dstE n)
      (by simp (disch := omega) [Env.RegsOk, Ex.regs, dstE, plain_lt, plain_ge])
      (by rw [hD]; simp [Ex.dep, dstE])
      (plain_lt (by omega)) (fun _ a => lk6 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
      (fun W M a sl h => c6 h) (fun W M a sl h => by have := h.hZ; omega)
      (fun W M a sl h => by
        show ∀ r ∈ (dstE n).regs, lk6 (g a) r ≤ (g a).2
        intro r hr
        simp only [Ex.regs, dstE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        have := h.he; have := b5 (g a); have := h.hp2; have := h.hqz; have := v6 (g a); have := v6p (g a)
        have := v6q (g a)
        rcases hr with (hr | hr) | hr <;> subst hr <;> omega)
      (fun W M a sl h => by simp [Ex.cle, dstE])
      (fun W M a sl h => by
        have := h.hq; have := v6q (g a); have := v6p (g a)
        simp [Ex.dpos, dstE, Ex.eval, v6p, v6q, h.hq])
      (fun W M a sl h => h.pow_le (by simp [Ex.po, dstE]))
  -- step 8: divide
  have s8 : RT (S := S) B (fun W M (a : γ) s => s.reg = lk7 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lk8 (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) :=
    RT.asgZ (registerEnv n) (rX n) (divP2E n)
      (by simp (disch := omega) [Env.RegsOk, Ex.regs, divP2E, plain_ge])
      (by rw [hD]; simp [Ex.dep, divP2E])
      (plain_ge (by omega) (by omega)) (fun _ a => lk7 (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
      (fun W M a sl h => c7 h) (fun W M a sl h => by have := h.hZ; omega)
      (fun W M a sl h => by
        show ∀ r ∈ (divP2E n).regs, lk7 (g a) r ≤ (g a).2
        intro r hr
        simp only [Ex.regs, divP2E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        have := h.he; have := b5 (g a); have := h.hp2; have := v7 (g a); have := v7p (g a)
        rcases hr with hr | hr <;> subst hr <;> omega)
      (fun W M a sl h => by simp [Ex.cle, divP2E])
      (fun W M a sl h => by
        have := v7p (g a)
        simp [Ex.dpos, divP2E, Ex.eval, v7p])
      (fun W M a sl h => h.pow_le (by simp [Ex.po, divP2E]))
  have c8 : ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X → Ex.Clean (registerEnv n) 0 (lk8 a) := fun h =>
    clean_updP (c7 h) (plain_ge (by omega) (by omega)) _
  have v8 : ∀ a : LkG n, lk8 a (rX n) = lk5 a (rX n) / 2 ^ a.1 (rQ n) := by
    intro a; simp [lk8, Ex.eval, divP2E, v7, v7p]
  have b8 : ∀ a : LkG n, lk8 a (rX n) ≤ a.1 (rE0 n) := fun a => by
    rw [v8]; exact le_trans (Nat.div_le_self _ _) (b5 a)
  have gC : ∀ m, m ≤ n + 1 → ∀ {W : ℕ} {a : LkG n} {X : Prop}, LkH n W a X →
      Ex.Clean (registerEnv n) 0 (lkG m a) ∧ lkG m a (rX n) ≤ a.1 (rE0 n) := by
    intro m
    induction m with
    | zero => intro _ W a X h; rw [lkG_zero]; exact ⟨c8 h, b8 a⟩
    | succ m ih =>
      intro hm W a X h
      obtain ⟨h1, h2⟩ := ih (by omega) h
      rw [lkG_succ]
      refine ⟨clean_updP (clean_updP h1 (plain_ge (by omega) (by omega)) _)
        (plain_ge (by omega) (by omega)) _, ?_⟩
      simp only [mvStep, Function.update_self]
      omega
  have mv : ∀ m, m ≤ n → RT (S := S) B (fun W M (a : γ) s => s.reg = lkG m (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lkG (m + 1) (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) := by
    intro m hm
    have hne : rX n ≠ rMv n m := fun h => by
      have := (rg_eq_iff (by omega) (by omega)).1 h; omega
    have t1 : RT (S := S) B (fun W M (a : γ) s => s.reg = lkG m (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
        (fun W M a s => s.reg = upd (lkG m (g a)) (rMv n m) (Ex.eval (lkG m (g a)) (mvE n)) ∧
          LkH n W (g a) (Sp W M a s.slot)) :=
      RT.asgZ (registerEnv n) (rMv n m) (mvE n)
        (by simp (disch := omega) [Env.RegsOk, Ex.regs, mvE, plain_ge])
        (by rw [hD]; simp [Ex.dep, mvE])
        (plain_ge (by omega) (by omega)) (fun _ a => lkG m (g a)) (fun W M a sl => LkH n W (g a) (Sp W M a sl))
        (fun a => (g a).2)
        (fun W M a sl h => (gC m (by omega) h).1) (fun W M a sl h => by have := h.hZ; omega)
        (fun W M a sl h => by
          show ∀ r ∈ (mvE n).regs, lkG m (g a) r ≤ (g a).2
          intro r hr
          simp only [Ex.regs, mvE, List.mem_cons, List.not_mem_nil, or_false,
            List.append_nil] at hr
          have := (gC m (by omega) h).2; have := h.he
          subst hr; omega)
        (fun W M a sl h => by simp [Ex.cle, mvE]; have := h.hZ; omega)
        (fun W M a sl h => by simp [Ex.dpos, mvE, Ex.eval])
        (fun W M a sl h => h.pow_le (by simp [Ex.po, mvE]))
    have t2 : RT (S := S) B
        (fun W M (a : γ) s => s.reg = upd (lkG m (g a)) (rMv n m) (Ex.eval (lkG m (g a)) (mvE n)) ∧
          LkH n W (g a) (Sp W M a s.slot))
        (fun W M a s => s.reg = upd (upd (lkG m (g a)) (rMv n m) (Ex.eval (lkG m (g a)) (mvE n))) (rX n)
          (Ex.eval (upd (lkG m (g a)) (rMv n m) (Ex.eval (lkG m (g a)) (mvE n))) (div4E n)) ∧
          LkH n W (g a) (Sp W M a s.slot)) :=
      RT.asgZ (registerEnv n) (rX n) (div4E n)
        (by simp (disch := omega) [Env.RegsOk, Ex.regs, div4E, plain_ge])
        (by rw [hD]; simp [Ex.dep, div4E])
        (plain_ge (by omega) (by omega))
        (fun _ a => upd (lkG m (g a)) (rMv n m) (Ex.eval (lkG m (g a)) (mvE n)))
        (fun W M a sl => LkH n W (g a) (Sp W M a sl)) (fun a => (g a).2)
        (fun W M a sl h => clean_updP (gC m (by omega) h).1 (plain_ge (by omega) (by omega)) _)
        (fun W M a sl h => by have := h.hZ; omega)
        (fun W M a sl h => by
          show ∀ r ∈ (div4E n).regs,
            upd (lkG m (g a)) (rMv n m) (Ex.eval (lkG m (g a)) (mvE n)) r ≤ (g a).2
          intro r hr
          simp only [Ex.regs, div4E, List.mem_cons, List.not_mem_nil, or_false,
            List.append_nil] at hr
          subst hr
          rw [Function.update_of_ne hne]
          have := (gC m (by omega) h).2; have := h.he
          omega)
        (fun W M a sl h => by simp [Ex.cle, div4E]; have := h.hZ; omega)
        (fun W M a sl h => by simp [Ex.dpos, div4E, Ex.eval])
        (fun W M a sl h => h.pow_le (by simp [Ex.po, div4E]))
    refine RT.mono (t1.seq t2) (fun _ _ _ _ _ h => h) (fun W M a s _ h => ?_)
    refine ⟨?_, h.2⟩
    rw [h.1, lkG_succ]
    simp only [mvStep, Ex.eval, mvE, div4E, Function.update_of_ne hne]
  have mvAll : ∀ m, m ≤ n + 1 → RT (S := S) B (fun W M (a : γ) s => s.reg = lk8 (g a) ∧ LkH n W (g a) (Sp W M a s.slot))
      (fun W M a s => s.reg = lkG m (g a) ∧ LkH n W (g a) (Sp W M a s.slot)) := by
    intro m
    induction m with
    | zero => intro _; exact RT.mono RT.skip (fun _ _ _ _ _ h => h) (fun _ _ a s _ h => by rw [lkG_zero]; exact h)
    | succ m ih => intro hm; exact (ih (by omega)).seq (mv m (by omega))
  exact RT.mono ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (mvAll (n + 1) le_rfl))))))))))
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)

end Agafonov.Holzer.Alg
