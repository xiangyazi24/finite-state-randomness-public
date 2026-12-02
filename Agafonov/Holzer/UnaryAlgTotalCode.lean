import Agafonov.Holzer.UnaryDiagDfsNumber
import Agafonov.Holzer.UnaryAlgLoopPadding

/-!
# The code produced by numbering reverse-search states

For Holzer's Theorem 17 the encoder writes the rows of a particular table.
Its controls use the arithmetic numbering of the search phases and its sole
reachable nonfinal terminal is the successful search outcome.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Diag Agafonov.Holzer.Sim

/-- The table whose rows the encoder writes, with the diagonal finality convention. -/
noncomputable def transformTable (k e : ℕ) : Tab k :=
  flipFin (numberedTotalTab (flipFin (codeTab k e)))

/-- Numeric output of the encoder. -/
noncomputable def transformCode (k e : ℕ) : ℕ := codeNum (transformTable k e)

theorem transformTable_count (k e : ℕ) :
    (transformTable k e).q = totalStateCount k (codeQ e) := by
  exact dfsNumberSize_eq (codeQ e + 1) ((codeQ e + 1) * 3 ^ k)

private theorem numbered_yes_bit {k : ℕ} (t : Tab k) (s : ℕ)
    (hs : s < (numberedTotalTab t).q) :
    (numberedTotalTab t).fin s = decide (s = 1) := by
  let D := dfsCtl (tbar t) (rootS t)
  let f := dfsNumberEquiv (tbar t).q ((tbar t).q * 3 ^ k)
  let i : Fin (dfsNumberSize (tbar t).q ((tbar t).q * 3 ^ k)) := ⟨s, hs⟩
  have atControl (c : DState (tbar t).q ((tbar t).q * 3 ^ k)) :
      D.fin c = decide ((f c).val = 1) := by
    cases c <;> simp [D, dfsCtl, f, dfsNumberEquiv, dfsStateNumber, dfsScanBase, dfsProbeBase] <;> omega
  have ha := (numberedCtlTab_fin D f (f.symm i)).trans (atControl (f.symm i))
  rw [f.apply_symm_apply] at ha
  exact ha

/-- State one is the sole nonfinal search state in the encoded interval. -/
theorem transformTable_fin {k e s : ℕ} (hs : s < (transformTable k e).q) :
    (transformTable k e).fin s = decide (s ≠ 1) := by
  change Bool.not ((numberedTotalTab (flipFin (codeTab k e))).fin s) = decide (s ≠ 1)
  rw [numbered_yes_bit _ _ hs]
  by_cases h : s = 1 <;> simp [h]

private theorem fieldsOne (m : ℕ) (g : ℕ → ℕ) (h : ∀ i, i < m → g i = 1) :
    fieldPack 1 m g = 2 ^ m - 1 := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [fieldPack, h 0 (by omega), ih _ (fun i hi => h (i + 1) (by omega)), pow_succ]
    have := Nat.two_pow_pos m
    omega

/-- Closed form of the final-state field written immediately above the header. -/
theorem transform_finPack (k e : ℕ) :
    finPack (transformTable k e) = 2 ^ (transformTable k e).q - 3 := by
  let t := transformTable k e
  have hge : 2 ≤ t.q := by rw [show t.q = _ from transformTable_count k e]; unfold totalStateCount; omega
  let f := fun i => if t.fin i then 1 else 0
  change fieldPack 1 t.q f = _
  have h₀ : f 0 = 1 := by simp [f, t, transformTable_fin (k := k) (e := e) (s := 0) (by change 0 < t.q; omega)]
  have h₁ : f 1 = 0 := by simp [f, t, transformTable_fin (k := k) (e := e) (s := 1) (by change 1 < t.q; omega)]
  have hlen : t.q = (t.q - 2) + 1 + 1 := by omega
  conv_lhs => rw [hlen, fieldPack, fieldPack]
  simp only [Nat.zero_add, h₀, h₁, pow_one]
  rw [fieldsOne _ _ (by
    intro i hi
    have hi' : i + 1 + 1 < t.q := by omega
    dsimp only [f, t]
    rw [transformTable_fin hi']
    simp (disch := omega))]
  have hpow := congrArg (fun v => 2 ^ v) hlen
  simp only [pow_succ] at hpow
  have := Nat.two_pow_pos (t.q - 2)
  change _ = 2 ^ t.q - 3
  omega

theorem transformTable_spec {k e : ℕ} (hq : 0 < codeQ e) :
    TabOk (transformTable k e) ∧ ∀ N, 1 ≤ N →
      (AccTab N (transformTable k e) ∨ BlocksNon N (transformTable k e)) ∧
        (BlocksNon N (transformTable k e) ↔ BlocksNon N (codeTab k e)) := by
  obtain ⟨ht, hacc, hhalt⟩ := numberedTotalTab_spec (flipFin_ok (codeTab_ok_of_pos k e hq))
  refine ⟨flipFin_ok ht, fun N hN => ?_⟩
  have hyes := flipFin_blocks_iff N (numberedTotalTab (flipFin (codeTab k e)))
  have hno := flipFin_acc_iff N (numberedTotalTab (flipFin (codeTab k e)))
  refine ⟨?_, hyes.trans ((hacc N hN).trans (flipFin_acc_iff N _))⟩
  exact (hhalt N hN).elim (fun h => Or.inr (hyes.mpr h)) (fun h => Or.inl (hno.mpr h))

/-- Bounds, header, halting and source-language correspondence for the concrete output. -/
theorem transformCode_spec {n B e : ℕ} (hq : 0 < codeQ e) :
    let E := transformCode (n + 1) e
    Odd E ∧ codeQ E = totalStateCount (n + 1) (codeQ e) ∧
      initCutoff n B E ≤ paddedCutoff n B e ∧ ∀ N, 1 ≤ N →
      (AccTab N (codeTab (n + 1) E) ∨ BlocksNon N (codeTab (n + 1) E)) ∧
        (BlocksNon N (codeTab (n + 1) E) ↔ BlocksNon N (codeTab (n + 1) e)) := by
  let t := transformTable (n + 1) e
  obtain ⟨hT, hhalt⟩ := transformTable_spec (k := n + 1) hq
  obtain ⟨ho, hcount, ha, hf⟩ := codeNum_spec t hT
  have hsize := transformTable_count (n + 1) e
  have hlt := codeNum_lt t hT
  change t.q = _ at hsize
  rw [hsize] at hlt
  refine ⟨ho, hcount.trans hsize, ?_, fun N hN => ?_⟩
  · unfold paddedCutoff
    rw [if_neg (Nat.ne_of_gt hq)]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 12)) (le_max_right _ _)
  · have hyes := accTab_congr (t' := codeTab (n + 1) (codeNum t)) N hT hcount.symm (fun a v => (ha a v).symm) hf
    have hno := blocksNon_congr (t' := codeTab (n + 1) (codeNum t)) N hT hcount.symm (fun a v => (ha a v).symm) hf
    obtain ⟨h, hiff⟩ := hhalt N hN
    exact ⟨h.imp hyes.mp hno.mp, hno.symm.trans hiff⟩

#print axioms transformTable_count
#print axioms transformTable_spec
#print axioms transformCode_spec

#print axioms transformTable_fin
#print axioms transform_finPack

end Agafonov.Holzer.Alg
