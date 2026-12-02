import Agafonov.Holzer.UniformCursorEnv

/-!
# Digit bounds along the address scan

Holzer (2002), Theorem 8. Every cursor description reached by the scan has all
its fields below a common bound, so that the scan state packs into a bounded
mixed-radix number.
-/

namespace Agafonov.Holzer

noncomputable section

theorem absent_ok {M dep : ℕ} (_hM : 11 ≤ M) : NumOK M dep absentN :=
  ⟨by simp [absentN], by simp [absentN], by simp [absentN], by simp [absentN],
    by simp [absentN], by simp [absentN], by simp [absentN], by simp [absentN]⟩

theorem icurN_ok {M : ℕ} {E : CurEnv} (hE : EnvBnd M E) (h a len s r : ℕ)
    (hh : h ≤ M + 1) (ha : a ≤ M) (hl : len ≤ M) (hs : s ≤ M) (hr : r ≤ M)
    (hab : a + len ≤ E.dep) : NumOK M E.dep (icurN E h a len s r) := by
  unfold icurN
  split_ifs with hc
  · exact (hE.leaf a len s r).1
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem lit_ok {M dep k a b c d e f : ℕ} (hk : k ≤ 10) (ha : a ≤ M) (hb : b ≤ M)
    (hc : c ≤ M) (hd : d ≤ M) (he : e ≤ M) (hf : f ≤ M)
    (hab : (k = 8 ∨ k = 9) → b + c ≤ dep) : NumOK M dep ⟨k, a, b, c, d, e, f⟩ :=
  ⟨hk, ha, hb, hc, hd, he, hf, hab⟩

set_option maxHeartbeats 1000000 in
theorem childN_ok {M : ℕ} {E : CurEnv} (hE : EnvBnd M E) (x : CurN)
    (hx : NumOK M E.dep x) (bt : ℕ) : NumOK M E.dep (childN E x bt) := by
  obtain ⟨k0, a0, b0, c0, d0, e0, f0, ab0⟩ := hx
  have h11 := hE.M11
  have hb := hE.b
  have hd := hE.dep
  have hg := hE.hgt
  have hst := hE.st
  have hacc := hE.acc x.ua
  have hab9 : x.kd = 9 → x.ub + x.uc ≤ E.dep := fun h => ab0 (Or.inr h)
  have hab8 : x.kd = 8 → x.ub + x.uc ≤ E.dep := fun h => ab0 (Or.inl h)
  unfold childN
  split_ifs <;> first
    | exact absent_ok h11
    | exact lit_ok (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    | exact icurN_ok hE _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)

theorem pow2floor_le (p : ℕ) : pow2floor p ≤ p + 1 := by
  by_cases hp : p = 0
  · subst hp
    simp [pow2floor]
  · rw [pow2floor_eq (by omega)]
    have := Nat.pow_log_le_self 2 hp
    omega

theorem pathRun_ok {M : ℕ} {E : CurEnv} (hE : EnvBnd M E) (p : ℕ) (i : ℕ) :
    NumOK M E.dep (pathRun E p i).1 ∧ (pathRun E p i).2 ≤ p + 1 := by
  induction i with
  | zero =>
      have h : pathRun E p 0 = (⟨6, 0, 0, 0, 0, 0, 0⟩, pow2floor p) := rfl
      rw [h]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, pow2floor_le p⟩ <;> simp
  | succ i ih =>
      have hrun : pathRun E p (i + 1) = pathStep E p (pathRun E p i) := by
        unfold pathRun
        exact Function.iterate_succ_apply' _ _ _
      rw [hrun]
      unfold pathStep
      split_ifs with h2
      · exact ⟨childN_ok hE _ ih.1 _, by simp only; omega⟩
      · exact ih

end

end Agafonov.Holzer
