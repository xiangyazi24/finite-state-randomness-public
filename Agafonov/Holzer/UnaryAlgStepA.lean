module
public import Agafonov.Holzer.UnaryAlgLookSpec
public import Agafonov.Holzer.UnaryAlgCtl
@[expose] public section

/-!
# Infrastructure for the register program of the upper bound (Theorem 17)

Register names for the per-head arrays, the global register invariant `Good`, a safe
assignment `RT.asgG`, and the dynamic array operations `RT.gather` / `RT.scatter`
(a register selects the array entry; realised by a switch).
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

local notation "upd" => Function.update

abbrev rFl (n : ℕ) : Fin (Rn n) := rg n 29
abbrev rBad (n : ℕ) : Fin (Rn n) := rg n 30
abbrev rOut (n : ℕ) : Fin (Rn n) := rg n 31
abbrev rFin (n : ℕ) : Fin (Rn n) := rg n 32
/-- The head hosted at location `j` (`j = n`: the anchor). -/
abbrev rHd (n j : ℕ) : Fin (Rn n) := rg n (80 + 8 * j + 1)
/-- The view of head `h`. -/
abbrev rVw (n h : ℕ) : Fin (Rn n) := rg n (80 + 8 * h + 2)
/-- The view of location `j`. -/
abbrev rVl (n j : ℕ) : Fin (Rn n) := rg n (80 + 8 * j + 3)
/-- The move of location `j`. -/
abbrev rMl (n j : ℕ) : Fin (Rn n) := rg n (80 + 8 * j + 4)
/-- Positive part of the drift of head `h`. -/
abbrev rDp (n h : ℕ) : Fin (Rn n) := rg n (80 + 8 * h + 5)
/-- Negative part of the drift of head `h`. -/
abbrev rDn (n h : ℕ) : Fin (Rn n) := rg n (80 + 8 * h + 6)

theorem plain_arr {n h c : ℕ} (hh : h ≤ n) (hc : c < 8) : (registerEnv n).Plain (rg n (80 + 8 * h + c)) :=
  plain_ge (by omega) (by omega)

theorem plain_fl (n : ℕ) : (registerEnv n).Plain (rFl n) := plain_ge (by omega) (by omega)

/-- The twelve scratch registers of the affine passes. -/
def Lr (n : ℕ) : Fin 12 ↪ Fin (Rn n) :=
  ⟨fun i => rg n (40 + i.val), fun i j h => by
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by have := rg_inj (by omega) (by omega) h; omega)⟩

theorem Lr_def (n : ℕ) (i : Fin 12) : Lr n i = rg n (40 + i.val) := rfl

theorem plain_Lr (n : ℕ) (i : Fin 12) : (registerEnv n).Plain (Lr n i) := by
  have hi := i.isLt
  exact plain_ge (by omega) (by omega)

/-- An index outside the position and pass scratch registers differs from each of them. -/
theorem hnp_idx {n i : ℕ} (hi : i < Rn n) (h1 : i ≠ 24) (h2 : ¬ (40 ≤ i ∧ i < 52)) :
    rg n i ≠ rPos n ∧ ∀ j, rg n i ≠ Lr n j := by
  refine ⟨rg_ne hi (by omega) h1, fun j => ?_⟩
  have hj := j.isLt
  rw [Lr_def]
  exact rg_ne hi (by omega) (by omega)

/-- Registers subject to the table-dependent bound, with the width, position and pass scratch
registers subject only to the compiler cap. -/
def SmallReg (n : ℕ) (r : Fin (Rn n)) : Prop :=
  r ≠ rWd n ∧ r ≠ rPos n ∧ ∀ i, r ≠ Lr n i

/-- A register index outside the width, position and pass scratch registers is small. -/
theorem smallReg_rg {n i : ℕ} (hi : i < 80 + 8 * (n + 1)) (hWd : i ≠ 6) (hPos : i ≠ 24)
    (hScratch : ¬ (40 ≤ i ∧ i < 52)) : SmallReg n (rg n i) :=
  ⟨rg_ne hi (by omega) hWd, hnp_idx hi hPos hScratch⟩

/-- The global register invariant: clean temporaries, a bound `Z` on small registers, and a zero
flag register. -/
structure Good (n W Z : ℕ) (ρ : Fin (Rn n) → ℕ) : Prop where
  hc : Ex.Clean (registerEnv n) 0 ρ
  hZ : 4 ≤ Z
  hW : Z ^ 6 ≤ W
  hb : ∀ r, SmallReg n r → ρ r ≤ Z
  hf : ρ (rFl n) = 0

theorem rFl_ne_Lr (n : ℕ) (i : Fin 12) : rFl n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]
  exact rg_ne (by omega) (by omega) (by omega)

theorem rPos_ne_Lr (n : ℕ) (i : Fin 12) : rPos n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]
  exact rg_ne (by omega) (by omega) (by omega)

theorem Good.upd {n W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Good n W Z ρ) {d : Fin (Rn n)}
    (hd : (registerEnv n).Plain d) (hdf : d ≠ rFl n) {v : ℕ} (hv : v ≤ Z) : Good n W Z (upd ρ d v) := by
  refine ⟨clean_updP h.hc hd v, h.hZ, h.hW, fun r hr => ?_, ?_⟩
  · by_cases hrd : r = d
    · subst hrd; simpa using hv
    · rw [Function.update_of_ne hrd]; exact h.hb r hr
  · rw [Function.update_of_ne hdf.symm]; exact h.hf

theorem Good.updL {n W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Good n W Z ρ) (i : Fin 12) (v : ℕ) :
    Good n W Z (upd ρ (Lr n i) v) := by
  refine ⟨clean_updP h.hc (plain_Lr n i) v, h.hZ, h.hW, fun r hr => ?_, ?_⟩
  · rw [Function.update_of_ne (hr.2.2 i)]; exact h.hb r hr
  · rw [Function.update_of_ne (rFl_ne_Lr n i)]; exact h.hf

theorem Good.updPos {n W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Good n W Z ρ) (v : ℕ) :
    Good n W Z (upd ρ (rPos n) v) := by
  refine ⟨clean_updP h.hc (plain_ge (by omega) (by omega)) v, h.hZ, h.hW, fun r hr => ?_, ?_⟩
  · rw [Function.update_of_ne hr.2.1]; exact h.hb r hr
  · rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]; exact h.hf

namespace RT

variable {S : ℕ} {α : Type} {B : ℕ} {P Q : ℕ → ℕ → α → RMState (Rn n) S → Prop}

/-- Safe assignment of an arithmetic expression whose registers are bounded by `Z`. -/
theorem asgG (Zf : α → ℕ) (d : Fin (Rn n)) (e : Ex (Rn n)) (hr : (registerEnv n).RegsOk e)
    (hD : Ex.dep e ≤ 12) (hd : (registerEnv n).Plain d) (hpo : Ex.po e ≤ 6)
    (hnp : ∀ r ∈ e.regs, SmallReg n r)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s →
      Good n W (Zf a) s.reg ∧ Ex.cle (Zf a) e ∧ Ex.dpos s.reg e)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setReg d (Ex.eval s.reg e))) :
    RT B P Q := by
  refine RT.assign (registerEnv n) d e hr hD hd.1 (fun W M a s hs hp => ?_) hQ
  obtain ⟨hg, hc, hdp⟩ := hP W M a s hs hp
  refine ⟨hg.hc, Ex.ok_of_po (by have := hg.hZ; omega) (fun r hr' => hg.hb r (hnp r hr')) hc hdp
    (le_trans (Nat.pow_le_pow_right (by have := hg.hZ; omega) hpo) hg.hW)⟩

/-- `dst := arr[idx]` for an array of registers `src 0 .. src (K - 1)`. -/
theorem gather (d idx dst : Fin (Rn n)) (src : ℕ → Fin (Rn n)) (K : ℕ)
    (hK : ∀ W M a s, RMInv B W M s → P W M a s → K ≤ W)
    (pidx : (registerEnv n).Plain idx) (pd : (registerEnv n).Plain d) (pdst : (registerEnv n).Plain dst)
    (hdi : d ≠ idx) (psrc : ∀ i < K, (registerEnv n).Plain (src i))
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean (registerEnv n) 0 s.reg)
    (hd0 : ∀ W M a s, RMInv B W M s → P W M a s → s.reg d = 0)
    (hidx : ∀ W M a s, RMInv B W M s → P W M a s → s.reg idx < K)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s →
      Q W M a (s.setReg dst (s.reg (src (s.reg idx))))) :
    RT B P Q := by
  have hD : 5 ≤ (registerEnv n).D := by show 5 ≤ 12; omega
  have hsw := RT.switch0 (P := P) (Q := Q) (registerEnv n) d idx K hK pidx pd hdi hD hP hd0
    (fun i hi => by
      refine RT.assign (registerEnv n) dst (.reg (src i)) ?_ (by simp [Ex.dep]; omega) pdst.1
        (fun W M a s hs hp => ⟨hP W M a s hs hp.1, hs.1 _⟩) (fun W M a s hs hp => ?_)
      · intro r hr
        simp [Ex.regs] at hr
        subst hr
        exact psrc i hi
      · have := hQ W M a s hs hp.1
        simp only [Ex.eval]
        rw [hp.2] at this
        exact this)
  exact RT.mono hsw (fun W M a s hs hp => ⟨hp, hidx W M a s hs hp⟩) (fun _ _ _ _ _ hq => hq)

/-- `arr[idx] := val` for an array of registers `arr 0 .. arr (K - 1)`. -/
theorem scatter (d idx val : Fin (Rn n)) (arr : ℕ → Fin (Rn n)) (K : ℕ)
    (hK : ∀ W M a s, RMInv B W M s → P W M a s → K ≤ W)
    (pidx : (registerEnv n).Plain idx) (pd : (registerEnv n).Plain d) (pval : (registerEnv n).Plain val)
    (hdi : d ≠ idx) (parr : ∀ i < K, (registerEnv n).Plain (arr i))
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Ex.Clean (registerEnv n) 0 s.reg)
    (hd0 : ∀ W M a s, RMInv B W M s → P W M a s → s.reg d = 0)
    (hidx : ∀ W M a s, RMInv B W M s → P W M a s → s.reg idx < K)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s →
      Q W M a (s.setReg (arr (s.reg idx)) (s.reg val))) :
    RT B P Q := by
  have hD : 5 ≤ (registerEnv n).D := by show 5 ≤ 12; omega
  have hsw := RT.switch0 (P := P) (Q := Q) (registerEnv n) d idx K hK pidx pd hdi hD hP hd0
    (fun i hi => by
      refine RT.assign (registerEnv n) (arr i) (.reg val) ?_ (by simp [Ex.dep]; omega) (parr i hi).1
        (fun W M a s hs hp => ⟨hP W M a s hs hp.1, hs.1 _⟩) (fun W M a s hs hp => ?_)
      · intro r hr
        simp [Ex.regs] at hr
        subst hr
        exact pval
      · have := hQ W M a s hs hp.1
        simp only [Ex.eval]
        rw [hp.2] at this
        exact this)
  exact RT.mono hsw (fun W M a s hs hp => ⟨hp, hidx W M a s hs hp⟩) (fun _ _ _ _ _ hq => hq)

/-- Make the initial register file a ghost variable. -/
theorem fix {R : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}
    {Q' : ℕ → ℕ → α × (Fin R → ℕ) → RMState R S → Prop}
    (h : RT (α := α × (Fin R → ℕ)) B (fun W M p s => P W M p.1 s ∧ s.reg = p.2) Q')
    (hQ : ∀ W M a ρ0 sl s', P W M a ⟨ρ0, sl⟩ → Q' W M (a, ρ0) s' → Q W M a s') :
    RT B P Q := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun W M a s hs hp => ?_⟩
  obtain ⟨s', hq', he⟩ := hc W M (a, s.reg) s hs ⟨hp, rfl⟩
  exact ⟨s', hQ W M a s.reg s.slot s' hp hq', he⟩

end RT

end Agafonov.Holzer.Alg
