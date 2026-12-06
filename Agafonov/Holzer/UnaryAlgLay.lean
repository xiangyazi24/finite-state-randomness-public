module
public import Agafonov.Holzer.UnaryAlgReal
@[expose] public section

/-!
# Register layout and control combinators (Theorem 17, register layer)

`Rn n` registers: named scalars, the expression temporaries, scratch registers, and arrays
indexed by the heads `Fin (n + 1)`.  `rg n i` is register number `i`.  On top of `RT` this file
provides assignments of expressions, tests through a flag register, a switch on a register and
sequential iteration over a list.
-/


namespace Agafonov.Holzer

variable {R S : ℕ} {α : Type}

local notation "upd" => Function.update

/-- The number of registers of the upper-bound program with `n` slots. -/
abbrev Rn (n : ℕ) : ℕ := 80 + 8 * (n + 1)

/-- Register number `i`. -/
def rg (n i : ℕ) : Fin (Rn n) := ⟨i % Rn n, Nat.mod_lt _ (by unfold Rn; omega)⟩

theorem rg_val {n i : ℕ} (h : i < 80 + 8 * (n + 1)) : (rg n i).val = i := by
  unfold rg
  exact Nat.mod_eq_of_lt h

theorem rg_ne {n i j : ℕ} (hi : i < 80 + 8 * (n + 1)) (hj : j < 80 + 8 * (n + 1)) (h : i ≠ j) :
    rg n i ≠ rg n j := by
  intro e
  have := congrArg Fin.val e
  rw [rg_val hi, rg_val hj] at this
  exact h this

theorem rg_inj {n i j : ℕ} (hi : i < 80 + 8 * (n + 1)) (hj : j < 80 + 8 * (n + 1))
    (h : rg n i = rg n j) : i = j := by
  by_contra hne
  exact rg_ne hi hj hne h

/-- The expression environment: temporaries are registers `10 .. 21`, scratch zeros `22, 23`. -/
def registerEnv (n : ℕ) : Env (Rn n) where
  D := 12
  tmp := fun i => rg n (10 + i)
  z1 := rg n 22
  z2 := rg n 23
  inj_aux := fun i j hi hj h => by
    have := rg_inj (by omega) (by omega) h
    omega
  tz1_aux := fun i hi => rg_ne (by omega) (by omega) (by omega)
  tz2_aux := fun i hi => rg_ne (by omega) (by omega) (by omega)
  zz := rg_ne (by omega) (by omega) (by omega)

/-- Registers outside the temporaries and the zero registers are plain. -/
theorem envR_plain {n i : ℕ} (hi : i < 80 + 8 * (n + 1)) (h : i < 10 ∨ 24 ≤ i) :
    (registerEnv n).Plain (rg n i) := by
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · have hj' : j < 12 := hj
    exact rg_ne (by omega) hi (by show 10 + j ≠ i; omega)
  · exact rg_ne hi (by omega) (by omega)
  · exact rg_ne hi (by omega) (by omega)

/-- An expression that is zero exactly when its arguments are equal. -/
def Ex.neq (a b : Ex R) : Ex R := .add (.sub a b) (.sub b a)

theorem Ex.eval_neq (x : Fin R → ℕ) (a b : Ex R) :
    Ex.eval x (Ex.neq a b) = 0 ↔ Ex.eval x a = Ex.eval x b := by
  simp only [Ex.neq, Ex.eval]
  omega

theorem Ex.dep_neq_reg_const (r : Fin R) (i : ℕ) : Ex.dep (Ex.neq (.reg r) (.const i) : Ex R) ≤ 5 := by
  simp [Ex.neq, Ex.dep]

theorem Ex.ok_neq_reg_const {W : ℕ} (x : Fin R → ℕ) (r : Fin R) (i : ℕ) (h1 : x r ≤ W)
    (h2 : i ≤ W) : Ex.ok W x (Ex.neq (.reg r) (.const i)) := by
  simp only [Ex.neq, Ex.ok, Ex.eval]
  omega

namespace RT

variable {B : ℕ} {P Q T : ℕ → ℕ → α → RMState R S → Prop}

/-- Assign the value of an expression. -/
theorem assign (E : Env R) (d : Fin R) (e : Ex R) (hr : E.RegsOk e) (hD : Ex.dep e ≤ E.D)
    (hd : ∀ i, i < E.D → E.tmp i ≠ d)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean E 0 s.reg ∧ Ex.ok W s.reg e)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s →
      Q W M a (s.setReg d (Ex.eval s.reg e))) :
    RT B P Q :=
  ofFun (_root_.Agafonov.Holzer.assign E d e) (fun _ _ _ s => s.setReg d (Ex.eval s.reg e))
    (fun W M a s hs hp => by
      obtain ⟨hc, hk⟩ := hP W M a s hs hp
      exact assign_run (B := B) (W := W) (M := M) (S := S) E d e s.reg hr hk hc hD hd s.slot)
    hQ

/-- Test an expression through the flag register `d`: zero or nonzero. -/
theorem ifE (E : Env R) (d : Fin R) (e : Ex R) (hr : E.RegsOk e) (hD : Ex.dep e ≤ E.D)
    (hd : ∀ i, i < E.D → E.tmp i ≠ d) (hde : d ∉ e.regs)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean E 0 s.reg ∧ Ex.ok W s.reg e)
    (hPd : ∀ W M a s v, P W M a s → P W M a (s.setReg d v))
    (h1 : RT B (fun W M a s => P W M a s ∧ Ex.eval s.reg e = 0) Q)
    (h2 : RT B (fun W M a s => P W M a s ∧ 0 < Ex.eval s.reg e) Q) :
    RT B P Q := by
  have hev : ∀ (s : RMState R S) v, Ex.eval (s.setReg d v).reg e = Ex.eval s.reg e := by
    intro s v
    refine Ex.eval_congr (fun r hr' => ?_)
    have : r ≠ d := fun h => hde (h ▸ hr')
    simp [RMState.setReg, Function.update_of_ne this]
  refine seq (assign E d e hr hD hd hP
    (Q := fun W M a s' => ∃ s0 : RMState R S, P W M a s0 ∧
      s' = s0.setReg d (Ex.eval s0.reg e))
    (fun W M a s _ hp => ⟨s, hp, rfl⟩)) ?_
  refine ifZ d ?_ ?_
  · refine mono h1 (fun W M a s _ hq => ?_) (fun _ _ _ _ _ hq => hq)
    obtain ⟨⟨s0, hp0, rfl⟩, hz⟩ := hq
    refine ⟨hPd W M a s0 _ hp0, ?_⟩
    rw [hev]
    simpa [RMState.setReg] using hz
  · refine mono h2 (fun W M a s _ hq => ?_) (fun _ _ _ _ _ hq => hq)
    obtain ⟨⟨s0, hp0, rfl⟩, hz⟩ := hq
    refine ⟨hPd W M a s0 _ hp0, ?_⟩
    rw [hev]
    simpa [RMState.setReg] using hz

/-- Switch on the value of a register. -/
theorem switch (E : Env R) (d r : Fin R) (K : ℕ)
    (hK : ∀ W M a s, RMInv B W M s → P W M a s → K ≤ W) (hr : E.Plain r)
    (hd : ∀ i, i < E.D → E.tmp i ≠ d) (hdr : d ≠ r) (hD : 5 ≤ E.D)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean E 0 s.reg)
    (hPd : ∀ W M a s v, P W M a s → P W M a (s.setReg d v))
    (h : ∀ i < K, RT B (fun W M a s => P W M a s ∧ s.reg r = i) Q) :
    RT B (fun W M a s => P W M a s ∧ s.reg r < K) Q := by
  have key : ∀ m i : ℕ, i + m = K →
      RT B (fun W M a s => P W M a s ∧ s.reg r < K ∧ i ≤ s.reg r) Q := by
    intro m
    induction m with
    | zero =>
      intro i hi
      exact mono (skip (P := fun (_ : ℕ) (_ : ℕ) (_ : α) (_ : RMState R S) => False))
        (fun W M a s _ hp => by have := hp.2.1; have := hp.2.2; omega)
        (fun _ _ _ _ _ hq => hq.elim)
    | succ m ih =>
      intro i hi
      refine ifE E d (Ex.neq (.reg r) (.const i)) ?_ ?_ hd ?_ ?_ ?_ ?_ ?_
      · intro r' hr'
        simp [Ex.regs, Ex.neq] at hr'
        rw [hr']
        exact hr
      · exact le_trans (Ex.dep_neq_reg_const r i) hD
      · simp [Ex.regs, Ex.neq]; exact hdr
      · intro W M a s hs hp
        exact ⟨hP W M a s hs hp.1, Ex.ok_neq_reg_const _ r i (hs.1 r)
          (by have := hK W M a s hs hp.1; omega)⟩
      · intro W M a s v hp
        refine ⟨hPd W M a s v hp.1, ?_, ?_⟩
        · simpa [RMState.setReg, Function.update_of_ne hdr.symm] using hp.2.1
        · simpa [RMState.setReg, Function.update_of_ne hdr.symm] using hp.2.2
      · refine mono (h i (by omega)) (fun W M a s _ hp => ⟨hp.1.1, ?_⟩)
          (fun _ _ _ _ _ hq => hq)
        have := (Ex.eval_neq s.reg (.reg r) (.const i)).mp hp.2
        simpa [Ex.eval] using this
      · refine mono (ih (i + 1) (by omega)) (fun W M a s _ hp => ⟨hp.1.1, hp.1.2.1, ?_⟩)
          (fun _ _ _ _ _ hq => hq)
        have h0 : ¬ Ex.eval s.reg (Ex.neq (.reg r) (.const i)) = 0 := by omega
        have h1 : ¬ Ex.eval s.reg (.reg r) = Ex.eval s.reg (.const i) :=
          fun h => h0 ((Ex.eval_neq s.reg (.reg r) (.const i)).mpr h)
        simp only [Ex.eval] at h1
        have := hp.1.2.2
        omega
  exact mono (key K 0 (by omega)) (fun W M a s _ hp => ⟨hp.1, hp.2, Nat.zero_le _⟩)
    (fun _ _ _ _ _ hq => hq)

/-- Iterate over a list, with an invariant indexed by the processed prefix. -/
theorem forEach {ι : Type} (l : List ι) (I : List ι → ℕ → ℕ → α → RMState R S → Prop)
    (h : ∀ pre i post, l = pre ++ i :: post →
      RT B (I pre) (I (pre ++ [i]))) : RT B (I []) (I l) := by
  have key : ∀ k, k ≤ l.length → RT B (I []) (I (l.take k)) := by
    intro k
    induction k with
    | zero => intro _; exact skip
    | succ k ih =>
      intro hk
      have hlt : k < l.length := by omega
      refine seq (ih (by omega)) ?_
      have e : l.take (k + 1) = l.take k ++ [l[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        rfl
      rw [e]
      refine h (l.take k) l[k] (l.drop (k + 1)) ?_
      have := List.take_append_drop k l
      rw [List.drop_eq_getElem_cons hlt] at this
      simp
  simpa using key l.length le_rfl

end RT

end Agafonov.Holzer
