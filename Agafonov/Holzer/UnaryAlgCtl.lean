module
public import Agafonov.Holzer.UnaryAlgIter
public import Agafonov.Holzer.UnaryAlgEx
@[expose] public section

/-!
# Tests and switches that leave the flag register at zero (Theorem 17, register layer)

`RT.ifE0` and `RT.switch0` are `RT.ifE` and `RT.switch` for predicates that do not have to be
closed under changing the flag register `d`: the flag register is zero before and is reset to
zero before the branches run.
-/


namespace Agafonov.Holzer

variable {R S : ℕ} {α : Type}

local notation "upd" => Function.update

theorem clean_of_upd {E : Env R} {k : ℕ} {x : Fin R → ℕ} {d : Fin R} {v : ℕ}
    (h : Ex.Clean E k (upd x d v)) (p : E.Plain d) : Ex.Clean E k x := by
  have := Clean.upd_other h p.1 p.2.1 p.2.2 (x d)
  rwa [Function.update_idem, Function.update_eq_self] at this

theorem setReg_setReg_same (s : RMState R S) (d : Fin R) (v w : ℕ) :
    (s.setReg d v).setReg d w = s.setReg d w := by
  apply RMState.ext'
  · simp [RMState.setReg]
  · simp [RMState.setReg]

theorem setReg_zero_of (s : RMState R S) (d : Fin R) (h : s.reg d = 0) : s.setReg d 0 = s := by
  apply RMState.ext'
  · funext r
    by_cases hr : r = d
    · subst hr; simp [RMState.setReg, h]
    · simp [RMState.setReg, Function.update_of_ne hr]
  · simp [RMState.setReg]

namespace RT

variable {B : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}

/-- Reset the flag register `d` to zero. -/
theorem resetFlag (E : Env R) (d : Fin R) (p : E.Plain d)
    (Pr : ℕ → ℕ → α → RMState R S → Prop)
    (hP : ∀ W M a s, RMInv B W M s → Pr W M a s → Ex.Clean E 0 s.reg)
    (hD : 1 ≤ E.D) :
    RT B Pr (fun W M a s => ∃ s0, Pr W M a s0 ∧ s = s0.setReg d 0) := by
  refine RT.assign E d (.const 0) ?_ ?_ p.1 ?_ ?_
  · intro r hr; simp [Ex.regs] at hr
  · simp [Ex.dep]; omega
  · intro W M a s hs hp
    exact ⟨hP W M a s hs hp, by simp [Ex.ok]⟩
  · intro W M a s _ hp
    exact ⟨s, hp, by simp [Ex.eval]⟩

theorem ifE0 (E : Env R) (d : Fin R) (e : Ex R) (hr : E.RegsOk e) (hD : Ex.dep e ≤ E.D)
    (hD1 : 1 ≤ E.D) (p : E.Plain d) (hde : d ∉ e.regs)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean E 0 s.reg ∧ Ex.ok W s.reg e)
    (hd0 : ∀ W M a s, RMInv B W M s → P W M a s → s.reg d = 0)
    (h1 : RT B (fun W M a s => P W M a s ∧ Ex.eval s.reg e = 0) Q)
    (h2 : RT B (fun W M a s => P W M a s ∧ 0 < Ex.eval s.reg e) Q) : RT B P Q := by
  have hev : ∀ (s : RMState R S) v, Ex.eval (s.setReg d v).reg e = Ex.eval s.reg e := by
    intro s v
    refine Ex.eval_congr (fun r hr' => ?_)
    have : r ≠ d := fun h => hde (h ▸ hr')
    simp [RMState.setReg, Function.update_of_ne this]
  have hok : ∀ W (s : RMState R S) v, Ex.ok W s.reg e → Ex.ok W (s.setReg d v).reg e := by
    intro W s v hk
    refine Ex.ok_congr (fun r hr' => ?_) hk
    have : r ≠ d := fun h => hde (h ▸ hr')
    simp [RMState.setReg, Function.update_of_ne this]
  have hok' : ∀ W (s : RMState R S) v, Ex.ok W (s.setReg d v).reg e → Ex.ok W s.reg e := by
    intro W s v hk
    refine Ex.ok_congr (fun r hr' => ?_) hk
    have : r ≠ d := fun h => hde (h ▸ hr')
    simp [RMState.setReg, Function.update_of_ne this]
  let P' : ℕ → ℕ → α → RMState R S → Prop := fun W M a s => P W M a (s.setReg d 0)
  have hP' : ∀ W M a s, RMInv B W M s → P' W M a s →
      Ex.Clean E 0 s.reg ∧ Ex.ok W s.reg e := by
    intro W M a s hs hp
    have hs' : RMInv B W M (s.setReg d 0) := hs.setReg d (Nat.zero_le _)
    obtain ⟨hc, hk⟩ := hP W M a _ hs' hp
    exact ⟨clean_of_upd (d := d) (v := 0) hc p, hok' W s 0 hk⟩
  have hPd : ∀ W M a s v, P' W M a s → P' W M a (s.setReg d v) := by
    intro W M a s v hp
    show P W M a ((s.setReg d v).setReg d 0)
    rw [setReg_setReg_same]
    exact hp
  have branch : ∀ (cond : RMState R S → Prop)
      (hq : RT B (fun W M a s => P W M a s ∧ cond s) Q),
      (∀ s : RMState R S, cond (s.setReg d 0) ↔ cond s) →
      RT B (fun W M a s => P' W M a s ∧ cond s) Q := by
    intro cond hq hcond
    refine RT.seq (Q := fun W M a s => P W M a s ∧ cond s) ?_ hq
    refine RT.assign E d (.const 0) ?_ ?_ p.1 ?_ ?_
    · intro r hr; simp [Ex.regs] at hr
    · simp [Ex.dep]; omega
    · intro W M a s hs hp
      exact ⟨(hP' W M a s hs hp.1).1, by simp [Ex.ok]⟩
    · intro W M a s _ hp
      exact ⟨hp.1, (hcond s).mpr hp.2⟩
  have hb1 := branch (fun s => Ex.eval s.reg e = 0) h1 (fun s => by rw [hev])
  have hb2 := branch (fun s => 0 < Ex.eval s.reg e) h2 (fun s => by rw [hev])
  refine RT.mono (RT.ifE (P := P') E d e hr hD p.1 hde hP' hPd hb1 hb2)
    (fun W M a s hs hp => ?_) (fun _ _ _ _ _ hq => hq)
  show P W M a (s.setReg d 0)
  rw [setReg_zero_of s d (hd0 W M a s hs hp)]
  exact hp

theorem switch0 (E : Env R) (d r : Fin R) (K : ℕ)
    (hK : ∀ W M a s, RMInv B W M s → P W M a s → K ≤ W) (hr : E.Plain r) (pd : E.Plain d)
    (hdr : d ≠ r) (hD : 5 ≤ E.D)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean E 0 s.reg)
    (hd0 : ∀ W M a s, RMInv B W M s → P W M a s → s.reg d = 0)
    (h : ∀ i < K, RT B (fun W M a s => P W M a s ∧ s.reg r = i) Q) :
    RT B (fun W M a s => P W M a s ∧ s.reg r < K) Q := by
  let P' : ℕ → ℕ → α → RMState R S → Prop := fun W M a s => P W M a (s.setReg d 0)
  have hs' : ∀ W M (s : RMState R S), RMInv B W M s → RMInv B W M (s.setReg d 0) :=
    fun W M s hs => hs.setReg d (Nat.zero_le _)
  have hK' : ∀ W M a s, RMInv B W M s → P' W M a s → K ≤ W :=
    fun W M a s hs hp => hK W M a _ (hs' W M s hs) hp
  have hP' : ∀ W M a s, RMInv B W M s → P' W M a s → Ex.Clean E 0 s.reg :=
    fun W M a s hs hp => clean_of_upd (d := d) (v := 0) (hP W M a _ (hs' W M s hs) hp) pd
  have hPd : ∀ W M a s v, P' W M a s → P' W M a (s.setReg d v) := by
    intro W M a s v hp
    show P W M a ((s.setReg d v).setReg d 0)
    rw [setReg_setReg_same]
    exact hp
  have hi : ∀ i < K, RT B (fun W M a s => P' W M a s ∧ s.reg r = i) Q := by
    intro i hiK
    refine RT.seq (Q := fun W M a s => P W M a s ∧ s.reg r = i) ?_ (h i hiK)
    refine RT.assign E d (.const 0) ?_ ?_ pd.1 ?_ ?_
    · intro r hr; simp [Ex.regs] at hr
    · simp [Ex.dep]; omega
    · intro W M a s hs hp
      exact ⟨hP' W M a s hs hp.1, by simp [Ex.ok]⟩
    · intro W M a s _ hp
      refine ⟨hp.1, ?_⟩
      show Function.update s.reg d (Ex.eval s.reg (.const 0)) r = i
      rw [Function.update_of_ne hdr.symm]
      exact hp.2
  refine RT.mono (RT.switch (P := P') E d r K hK' hr pd.1 hdr hD hP' hPd hi)
    (fun W M a s hs hp => ?_) (fun _ _ _ _ _ hq => hq)
  refine ⟨?_, hp.2⟩
  show P W M a (s.setReg d 0)
  rw [setReg_zero_of s d (hd0 W M a s hs hp.1)]
  exact hp.1

end RT

end Agafonov.Holzer
