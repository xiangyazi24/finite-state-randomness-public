import Agafonov.Holzer.UnaryAlgWin
import Agafonov.Holzer.UnaryAlgLoopRun
import Agafonov.Holzer.UnaryAlgStep

/-!
# Select a winner in a represented far checkpoint (Holzer, Theorem 17)

The represented register bounds suffice for the affine comparison. After the
selector returns, its cleared work registers and its bounded output indices
restore the ordinary-step invariant.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n B W M Z : ℕ}

private theorem winner_abs_bound {p m z : ℕ} (hp : p ≤ z) (hm : m ≤ z) :
    ((p : ℤ) - (m : ℤ)).natAbs ≤ z := by
  by_cases h : m ≤ p
  · have hv : (p : ℤ) - (m : ℤ) = ((p - m : ℕ) : ℤ) := by omega
    rw [hv, Int.natAbs_natCast]
    exact (Nat.sub_le _ _).trans hp
  · have hv : (p : ℤ) - (m : ℤ) = -((m - p : ℕ) : ℤ) := by omega
    rw [hv, Int.natAbs_neg, Int.natAbs_natCast]
    exact (Nat.sub_le _ _).trans hm

private theorem winner_capacity {q e a b : ℕ} (u v : Bool) (hZ : 4 ≤ Z)
    (hB : B ≤ Z) (hq : q + 1 ≤ Z) (he : e ≤ Z) (ha : a ≤ Z) (hb : b ≤ Z) :
    winPairCap B q e a b u v ≤ Z ^ 6 := by
  let S := (if u then b else 0) + (if v then a else 0)
  let K := S + (a + b) * (q + 1) + (if u then 0 else b * e) + (if v then 0 else a * e)
  change (S + K + 2) * B + 2 * K ≤ Z ^ 6
  have hS : S ≤ 2 * Z := by
    change (if u then b else 0) + (if v then a else 0) ≤ 2 * Z
    split_ifs <;> omega
  have habq : (a + b) * (q + 1) ≤ 2 * Z ^ 2 := by
    calc
      (a + b) * (q + 1) ≤ (2 * Z) * Z := Nat.mul_le_mul (by omega) hq
      _ = 2 * Z ^ 2 := by ring
  have hbe : (if u then 0 else b * e) ≤ Z ^ 2 := by
    split
    · exact Nat.zero_le _
    · rw [pow_two]
      exact Nat.mul_le_mul hb he
  have hae : (if v then 0 else a * e) ≤ Z ^ 2 := by
    split
    · exact Nat.zero_le _
    · rw [pow_two]
      exact Nat.mul_le_mul ha he
  have hsq : 4 * Z ≤ Z ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right Z hZ
  have hK : K ≤ 5 * Z ^ 2 := by
    change S + (a + b) * (q + 1) + (if u then 0 else b * e) +
      (if v then 0 else a * e) ≤ 5 * Z ^ 2
    omega
  have hSK : S + K + 2 ≤ 6 * Z ^ 2 := by omega
  have hCube : 4 * Z ^ 2 ≤ Z ^ 3 := by
    calc
      4 * Z ^ 2 ≤ Z * Z ^ 2 := Nat.mul_le_mul_right _ hZ
      _ = Z ^ 3 := by ring
  have hNine : 9 ≤ Z ^ 2 := by omega
  calc
    (S + K + 2) * B + 2 * K ≤ (6 * Z ^ 2) * Z + 2 * (5 * Z ^ 2) :=
      Nat.add_le_add (Nat.mul_le_mul hSK hB) (Nat.mul_le_mul_left 2 hK)
    _ = 6 * Z ^ 3 + 10 * Z ^ 2 := by ring
    _ ≤ 9 * Z ^ 3 := by omega
    _ ≤ Z ^ 2 * Z ^ 3 := Nat.mul_le_mul_right _ hNine
    _ = Z ^ 5 := by ring
    _ ≤ Z ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)

private theorem winnerKeeps {i : ℕ} (hi : i < Rn n) (hf : i ≤ 32 ∨ 68 ≤ i) :
    ¬ WinClobber (rg n i) := by
  unfold WinClobber
  rw [rg_val hi]
  omega

private theorem winner_good {N : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    (hg : Good n W Z a.entry.reg) (hz : n + 2 ≤ Z)
    (hp : WinPost N a s) (hc : WinCleared s) : Good n W Z s.reg := by
  have hval : s.reg (rWinHead n) ≤ Z ∧ s.reg (rWinLoc n) ≤ Z ∧
      s.reg (rWinNone n) ≤ Z := by
    rcases hp.2 with ⟨hflag, hloc, hhead, _⟩ | ⟨hflag, j, hhead, hloc, _⟩
    · rw [hflag, hloc, hhead]
      exact ⟨Nat.zero_le _, by omega, by omega⟩
    · have hj := j.isLt
      have hj' := (a.st.f j).isLt
      rw [hflag, hloc, hhead]
      exact ⟨by omega, by omega, Nat.zero_le _⟩
  refine ⟨hp.1.clean, hg.hZ, hg.hW, ?_, ?_⟩
  · intro r hr
    by_cases hchange : WinClobber r
    · let i := r.val
      have hi : i < Rn n := r.isLt
      have hrg : rg n i = r := Fin.ext (rg_val hi)
      change (33 ≤ i ∧ i ≤ 38) ∨ (40 ≤ i ∧ i ≤ 51) ∨ (62 ≤ i ∧ i ≤ 67) at hchange
      rcases hchange with hleft | hpass | hright
      · rw [← hrg, hc i (Or.inl hleft)]
        exact Nat.zero_le _
      · let j : Fin 12 := ⟨i - 40, by omega⟩
        have hLj : r = Lr n j := by
          apply Fin.ext
          rw [Lr_def, rg_val (by have := j.isLt; omega)]
          change i = 40 + (i - 40)
          omega
        exact (hr.2.2 j hLj).elim
      · by_cases hsmall : i ≤ 64
        · rw [← hrg, hc i (Or.inr ⟨hright.1, hsmall⟩)]
          exact Nat.zero_le _
        · have heq : i = 65 ∨ i = 66 ∨ i = 67 := by omega
          rw [← hrg]
          rcases heq with h | h | h
          · rw [h]; exact hval.1
          · rw [h]; exact hval.2.1
          · rw [h]; exact hval.2.2
    · rw [hp.1.regs r hchange]
      exact hg.hb r hr
  · exact (hp.1.regs _ (winnerKeeps (i := 29) (rn_lt n (by omega)) (by omega))).trans hg.hf

/-- The small-register bound in the loop includes the packing radix. -/
theorem LoopBounds.radix_le {e : ℕ} (hb : LoopBounds n B W M e Z) : B ≤ Z := by
  rw [hb.2.2.2]
  have hbase : B ≤ initScale n B := by
    unfold initScale
    generalize (3 : ℕ) ^ (n + 1) = views
    omega
  exact hbase.trans ((Nat.le_mul_of_pos_right _ hb.2.1.pos).trans
    (Nat.le_self_pow (by omega) _))

private theorem winner_pre {e : ℕ} {st : St n} {s : RMState (Rn n) n} (hB : 2 ≤ B)
    (hb : LoopBounds n B W M e Z) (h : Rep n W Z e (B * M) st s)
    (hoff : 2 * codeQ e + 2 < st.e) (hnear : ∀ j, ¬ near (B * M) (codeQ e) (st.xs j))
    (hd : ∀ j : Fin (n + 1), (s.reg (rDp n j.val) : ℤ) - s.reg (rDn n j.val) =
      hdr (codeTab (n + 1) e) st.s j) :
    WinPre B W M ⟨codeTab (n + 1) e, st, W, s⟩ := by
  have hWZ := h.zW
  have hnZ : n + 2 ≤ Z := by have := h.hz2; omega
  have hw : 0 < W := by have := h.good.hZ; omega
  have hBZ : B ≤ Z := hb.radix_le
  have he : st.e ≤ Z := by
    rw [← h.re]
    exact h.good.hb _ (smallReg_rg (i := 2) (by omega) (by omega) (by omega) (by omega))
  have hq : codeQ e + 1 ≤ Z := by have := h.hz4; omega
  have hm (j : Fin (n + 1)) : (hdr (codeTab (n + 1) e) st.s j).natAbs ≤ Z := by
    have hj := j.isLt
    rw [← hd j]
    apply winner_abs_bound
    · exact h.good.hb _ (smallReg_rg (i := 80 + 8 * j.val + 5) (by omega) (by omega)
        (by omega) (by omega))
    · exact h.good.hb _ (smallReg_rg (i := 80 + 8 * j.val + 6) (by omega) (by omega)
        (by omega) (by omega))
  refine ⟨h.good.hc, h.good.hf, hB, hw, hb.1, h.rwd, hnZ.trans hWZ, h.rq,
    h.re, h.ral, h.rhd, hd, h.sl, ?_, ?_⟩
  · have hfar := far_of_not_near h.hI h.hN hoff hnear
    intro j
    have h := hfar j
    change codeQ e + 1 ≤ st.lp (B * M) j ∧ codeQ e + 1 ≤ B * M - st.lp (B * M) j
    change 2 * codeQ e + 2 < st.lp (B * M) j ∧
      2 * codeQ e + 2 < B * M - st.lp (B * M) j at h
    omega
  · intro i j _ _ _
    exact (winner_capacity _ _ h.good.hZ hBZ hq he (hm (st.f.symm i)) (hm (st.f.symm j))).trans
      h.good.hW

/-- At a far checkpoint, choose a drifting winner or certify that every drift vanishes.
The selector preserves the represented state and the signed drift registers. -/
theorem winSelect_of_rep (B : ℕ) (hB : 2 ≤ B) :
    RT (S := n) B
      (fun W M (a : Gh n) s =>
        LoopBounds n B W M a.e a.Z ∧ Rep n W a.Z a.e (B * M) a.st s ∧
          2 * codeQ a.e + 2 < a.st.e ∧ (∀ j, ¬ near (B * M) (codeQ a.e) (a.st.xs j)) ∧
          ∀ j : Fin (n + 1), (s.reg (rDp n j.val) : ℤ) - s.reg (rDn n j.val) =
            hdr (codeTab (n + 1) a.e) a.st.s j)
      (fun W M a s =>
        Rep n W a.Z a.e (B * M) a.st s ∧
          (∀ j : Fin (n + 1), (s.reg (rDp n j.val) : ℤ) - s.reg (rDn n j.val) =
            hdr (codeTab (n + 1) a.e) a.st.s j) ∧
          ((s.reg (rWinNone n) = 1 ∧ ∀ j, hdr (codeTab (n + 1) a.e) a.st.s j = 0) ∨
            (s.reg (rWinNone n) = 0 ∧ ∃ j : Fin (n + 1),
              s.reg (rWinHead n) = j.val ∧ s.reg (rWinLoc n) = (a.st.f j).val ∧
              IsWin (B * M) (codeTab (n + 1) a.e) a.st j))) := by
  obtain ⟨c, hc⟩ := winSelect (n := n) B
  refine ⟨c, ?_⟩
  rintro W M a s hs ⟨hb, hrep, hoff, hnear, hd⟩
  let x : WinInput n := ⟨codeTab (n + 1) a.e, a.st, W, s⟩
  have hpre : WinPre B W M x := winner_pre hB hb hrep hoff hnear hd
  obtain ⟨t, ⟨ht, hclear⟩, hrun⟩ := hc W M x s hs ⟨rfl, hpre⟩
  have hnZ : n + 2 ≤ a.Z := by have := hrep.hz2; omega
  have hg : Good n W a.Z t.reg := winner_good hrep.good hnZ ht hclear
  have hf (i : ℕ) (hi : i < Rn n) (hc : i ≤ 32 ∨ 68 ≤ i) :
      t.reg (rg n i) = s.reg (rg n i) := ht.1.regs _ (winnerKeeps hi hc)
  have hRep' : Rep n W a.Z a.e (B * M) a.st t := by
    refine hrep.frame t ht.1.slots (fun i hi hi' => hf i hi (by omega)) hg
  have hDrift' (j : Fin (n + 1)) :
      (t.reg (rDp n j.val) : ℤ) - t.reg (rDn n j.val) = hdr (codeTab (n + 1) a.e) a.st.s j := by
    have hj := j.isLt
    rw [hf (80 + 8 * j.val + 5) (by change _ < 80 + 8 * (n + 1); omega) (by omega),
      hf (80 + 8 * j.val + 6) (by change _ < 80 + 8 * (n + 1); omega) (by omega)]
    exact hd j
  refine ⟨t, ⟨hRep', hDrift', ?_⟩, hrun⟩
  rcases ht.2 with ⟨hn, _, _, hz⟩ | hw
  · exact Or.inl ⟨hn, hz⟩
  · exact Or.inr hw

#print axioms LoopBounds.radix_le
#print axioms winSelect_of_rep

end Agafonov.Holzer.Alg
