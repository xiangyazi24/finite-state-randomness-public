module
public import Agafonov.Holzer.UniformCursorEnv
@[expose] public section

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

theorem childN_ok {M : ℕ} {E : CurEnv} (hE : EnvBnd M E) (x : CurN)
    (hx : NumOK M E.dep x) (bt : ℕ) : NumOK M E.dep (childN E x bt) := by
  have hz : 0 ≤ M := Nat.zero_le _
  have short (k a b c : ℕ) (hk : k ≤ 7) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
      NumOK M E.dep ⟨k, a, b, c, 0, 0, 0⟩ := by
    refine lit_ok (hk.trans (by decide)) ha hb hc hz hz hz ?_
    rintro (h | h)
    · exact (ne_of_lt (lt_of_le_of_lt hk (by decide : (7 : ℕ) < 8)) h).elim
    · exact (ne_of_lt (lt_of_le_of_lt hk (by decide : (7 : ℕ) < 9)) h).elim
  have okIf (p : Prop) [Decidable p] {a b : CurN}
      (ha : p → NumOK M E.dep a) (hb : ¬ p → NumOK M E.dep b) :
      NumOK M E.dep (if p then a else b) := by
    by_cases hp : p
    · rw [ite_eq_left hp]
      exact ha hp
    · rw [ite_eq_right hp]
      exact hb hp
  have hAbsent : NumOK M E.dep absentN := absent_ok hE.M11
  have inc_le (u : ℕ) (hu : ¬ E.b ≤ u) : u + 1 ≤ M :=
    (Nat.succ_le_of_lt (Nat.lt_of_not_ge hu)).trans hE.b
  have hAcc : E.acc x.ua ≤ M := (hE.acc x.ua).trans ((by decide : (1 : ℕ) ≤ 11).trans hE.M11)
  have hHalve : x.uc / 2 ≤ x.uc := Nat.div_le_self _ _
  have hLeft (hk : x.kd = 9) :
      NumOK M E.dep (icurN E x.ua x.ub (x.uc / 2) x.ud x.uf) := by
    have hab := hx.ab (Or.inr hk)
    exact icurN_ok hE _ _ _ _ _ (hx.ua.trans (Nat.le_succ M)) hx.ub
      (hHalve.trans hx.uc) hx.ud hx.uf ((Nat.add_le_add_left hHalve x.ub).trans hab)
  have hRight (hk : x.kd = 9) :
      NumOK M E.dep (icurN E x.ua (x.ub + x.uc / 2) (x.uc - x.uc / 2) x.uf x.ue) := by
    have hab := hx.ab (Or.inr hk)
    have hstart := (Nat.add_le_add_left hHalve x.ub).trans hab
    have hsum : x.ub + x.uc / 2 + (x.uc - x.uc / 2) ≤ E.dep := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hHalve]
      exact hab
    exact icurN_ok hE _ _ _ _ _ (hx.ua.trans (Nat.le_succ M)) (hstart.trans hE.dep)
      ((Nat.sub_le _ _).trans hx.uc) hx.uf hx.ue hsum
  have h9 := okIf (x.kd = 9)
    (fun hk => okIf (bt = 0) (fun _ => hLeft hk) (fun _ => hRight hk))
    (fun _ => hAbsent)
  have h8 := okIf (x.kd = 8)
    (fun hk => okIf (E.b ≤ x.uf)
      (fun _ => hAbsent)
      (fun hb => okIf (bt = 0)
        (fun _ => lit_ok (k := 9) (by decide) hx.ua hx.ub hx.uc hx.ud hx.ue hx.uf
          (fun _ => hx.ab (Or.inl hk)))
        (fun _ => lit_ok (k := 8) (by decide) hx.ua hx.ub hx.uc hx.ud hx.ue (inc_le _ hb)
          (fun _ => hx.ab (Or.inl hk)))))
    (fun _ => h9)
  have h7 := okIf (x.kd = 7)
    (fun _ => okIf (bt = 0)
      (fun _ => short 0 _ 0 0 (by decide) hAcc hz hz)
      (fun _ => icurN_ok hE _ 0 _ _ _ (hE.hgt.trans (Nat.le_succ M)) hz hE.dep hE.st hx.ua
        (by simp)))
    (fun _ => h8)
  have h6 := okIf (x.kd = 6)
    (fun _ => okIf (E.b ≤ x.ua) (fun _ => hAbsent)
      (fun hb => okIf (bt = 0)
        (fun _ => short 7 _ 0 0 (by decide) hx.ua hz hz)
        (fun _ => short 6 _ 0 0 (by decide) (inc_le _ hb) hz hz)))
    (fun _ => h7)
  have h5 := okIf (x.kd = 5)
    (fun _ => okIf (bt = 0)
      (fun _ => short 3 _ _ 0 (by decide) hx.ua hx.ub hz)
      (fun _ => short 4 _ _ 0 (by decide) hx.ua hx.uc hz))
    (fun _ => h6)
  have h4 := okIf (x.kd = 4)
    (fun _ => okIf (bt = 0)
      (fun _ => short 0 _ 0 0 (by decide) hx.ub hz hz)
      (fun _ => short 1 _ 0 0 (by decide) hx.ua hz hz))
    (fun _ => h5)
  have h3 := okIf (x.kd = 3)
    (fun _ => okIf (bt = 0)
      (fun _ => short 0 _ 0 0 (by decide) hx.ub hz hz)
      (fun _ => short 2 _ 0 0 (by decide) hx.ua hz hz))
    (fun _ => h4)
  have h2 := okIf (x.kd = 2)
    (fun _ => okIf (bt = 0)
      (fun _ => short 1 _ 0 0 (by decide) hx.ua hz hz)
      (fun _ => hAbsent))
    (fun _ => h3)
  have h := okIf (x.kd = 0 ∨ x.kd = 1) (fun _ => hAbsent) (fun _ => h2)
  exact h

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
