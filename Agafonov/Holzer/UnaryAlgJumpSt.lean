module
public import Agafonov.Holzer.UnaryAlgInv
@[expose] public section

/-!
# The jump on algorithm states (Theorem 17, upper bound)

`St.jump N t st hw` skips the largest number of periods that keeps the winning head `hw` at
distance at least `q + 1` from its approached marker; the winning head becomes the anchor.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim

variable {n : ℕ}

/-- The position of head `h`. -/
def St.hp (N : ℕ) (st : St n) (h : Fin (n + 1)) : ℕ := st.lp N (st.f h)

/-- The distance of a head at `x` with drift `d` from its approached marker, minus `q + 1`. -/
def hV (N q : ℕ) (d : ℤ) (x : ℕ) : ℕ := (if 0 < d then N - x else x) - (q + 1)

/-- `hw` reaches its marker first: it minimises `hV / |drift|` among drifting heads. -/
noncomputable def IsWin (N : ℕ) (t : Tab (n + 1)) (st : St n) (hw : Fin (n + 1)) : Prop :=
  hdr t st.s hw ≠ 0 ∧ ∀ h, hdr t st.s h ≠ 0 →
    hV N t.q (hdr t st.s hw) (st.hp N hw) * (hdr t st.s h).natAbs ≤
      hV N t.q (hdr t st.s h) (st.hp N h) * (hdr t st.s hw).natAbs

/-- The number of periods skipped. -/
noncomputable def jT (N : ℕ) (t : Tab (n + 1)) (st : St n) (hw : Fin (n + 1)) : ℕ :=
  hV N t.q (hdr t st.s hw) (st.hp N hw) / (hdr t st.s hw).natAbs

/-- The position of head `h` after the jump. -/
noncomputable def jNew (N : ℕ) (t : Tab (n + 1)) (st : St n) (hw h : Fin (n + 1)) : ℕ :=
  ((st.hp N h : ℤ) + (jT N t st hw : ℤ) * hdr t st.s h).toNat

/-- The state after the jump: the winner is the new anchor. -/
noncomputable def St.jump (N : ℕ) (t : Tab (n + 1)) (st : St n) (hw : Fin (n + 1)) : St n :=
  St.mk st.s 0 (st.f.trans (Equiv.swap (st.f hw) (Fin.last n)))
    (fun j => jNew N t st hw (st.f.symm (Equiv.swap (st.f hw) (Fin.last n) j.castSucc)))
    (decide (0 < hdr t st.s hw))
    (t.q + 1 + hV N t.q (hdr t st.s hw) (st.hp N hw) % (hdr t st.s hw).natAbs)

theorem safe_of_le {N q x T : ℕ} {d : ℤ} (hf1 : 2 * q + 2 < x) (hf2 : 2 * q + 2 < N - x)
    (hT : T * d.natAbs ≤ hV N q d x) :
    ((q : ℤ) + 1 ≤ x + T * d ∧ (x : ℤ) + T * d + (q + 1) ≤ N) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rw [Int.natAbs_natCast] at hT
    have e : (T : ℤ) * (m : ℤ) = ((T * m : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    unfold hV at hT
    by_cases hm : (0 : ℤ) < m
    · rw [ite_eq_left hm] at hT
      generalize T * m = P at hT ⊢
      omega
    · have : m = 0 := by omega
      subst this
      simp only [Nat.mul_zero, Nat.cast_zero, add_zero]
      omega
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hT
    have e : (T : ℤ) * -(m : ℤ) = -((T * m : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    unfold hV at hT
    have hm : ¬ (0 : ℤ) < -(m : ℤ) := by omega
    rw [ite_eq_right hm] at hT
    generalize T * m = P at hT ⊢
    omega

theorem anchor_arith {N q x : ℕ} {d : ℤ} (hd : d ≠ 0) (h1 : 2 * q + 2 < x)
    (h2 : 2 * q + 2 < N - x) :
    apos N (decide (0 < d)) (q + 1 + hV N q d x % d.natAbs) =
      ((x : ℤ) + ((hV N q d x / d.natAbs : ℕ) : ℤ) * d).toNat := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact absurd rfl hd
      · exact h
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    rw [Int.natAbs_natCast]
    have hdiv := Nat.div_add_mod (hV N q (m : ℤ) x) m
    have hV' : hV N q (m : ℤ) x = N - x - (q + 1) := by
      unfold hV; rw [ite_eq_left hm']
    have e : ((hV N q (m : ℤ) x / m : ℕ) : ℤ) * (m : ℤ) =
        ((m * (hV N q (m : ℤ) x / m) : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    have hd1 : decide (0 < (m : ℤ)) = true := decide_eq_true hm'
    rw [hd1]
    unfold apos
    simp only [ite_true]
    generalize hV N q (m : ℤ) x / m = P at hdiv ⊢
    generalize hV N q (m : ℤ) x % m = R at hdiv ⊢
    omega
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact absurd (by simp) hd
      · exact h
    have hm' : ¬ (0 : ℤ) < -(m : ℤ) := by omega
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hdiv := Nat.div_add_mod (hV N q (-(m : ℤ)) x) m
    have hV' : hV N q (-(m : ℤ)) x = x - (q + 1) := by
      unfold hV; rw [ite_eq_right hm']
    have e : ((hV N q (-(m : ℤ)) x / m : ℕ) : ℤ) * -(m : ℤ) =
        -((m * (hV N q (-(m : ℤ)) x / m) : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    have hd1 : decide (0 < -(m : ℤ)) = false := decide_eq_false hm'
    rw [hd1]
    unfold apos
    simp only [Bool.false_eq_true, ite_false]
    generalize hV N q (-(m : ℤ)) x / m = P at hdiv ⊢
    generalize hV N q (-(m : ℤ)) x % m = R at hdiv ⊢
    omega

theorem jump_lp {N : ℕ} {t : Tab (n + 1)} {st : St n} {hw : Fin (n + 1)}
    (hd : hdr t st.s hw ≠ 0) (h1 : 2 * t.q + 2 < st.hp N hw) (h2 : 2 * t.q + 2 < N - st.hp N hw)
    (l : Fin (n + 1)) :
    (st.jump N t hw).lp N (Equiv.swap (st.f hw) (Fin.last n) l) =
      jNew N t st hw (st.f.symm l) := by
  rcases Fin.eq_castSucc_or_eq_last (Equiv.swap (st.f hw) (Fin.last n) l) with ⟨j, hj⟩ | hj
  · rw [hj, lp_cast]
    show jNew N t st hw (st.f.symm (Equiv.swap (st.f hw) (Fin.last n) j.castSucc)) = _
    rw [← hj, Equiv.swap_apply_self]
  · have hl : l = st.f hw := by
      have := congrArg (Equiv.swap (st.f hw) (Fin.last n)) hj
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact this
    rw [hj, lp_last, hl, Equiv.symm_apply_apply]
    exact anchor_arith hd h1 h2

theorem jump_cfg {N : ℕ} {t : Tab (n + 1)} {st : St n} {hw : Fin (n + 1)}
    (hd : hdr t st.s hw ≠ 0) (h1 : 2 * t.q + 2 < st.hp N hw) (h2 : 2 * t.q + 2 < N - st.hp N hw) :
    (st.jump N t hw).cfg N = (st.s, fun h => jNew N t st hw h) := by
  refine Prod.ext rfl ?_
  funext h
  show (st.jump N t hw).lp N (Equiv.swap (st.f hw) (Fin.last n) (st.f h)) = _
  rw [jump_lp hd h1 h2, Equiv.symm_apply_apply]

/-- The jump is a genuine run of the machine and preserves the invariant. -/
theorem jump_spec {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    {st : St n} (hI : Inv N t st) (hm : st.m = t.q + 1) (he : 2 * t.q + 2 < st.e)
    (hn : ∀ j, ¬ near N t.q (st.xs j)) {hw : Fin (n + 1)} (hW : IsWin N t st hw) :
    Inv N t (st.jump N t hw) ∧
      ∃ d, runS N t (st.cfg N) d = some ((st.jump N t hw).cfg N) := by
  have hfar := far_of_not_near hI hN he hn
  have hl := lookback_of_inv hv hI hm hfar
  obtain ⟨hp0, hpq, hdabs, hrun⟩ := jump_safe (N := N) hv hl (fun h => st.lp N (st.f h))
    (fun h => hfar (st.f h))
  have hdw := hW.1
  have hwf := hfar (st.f hw)
  have hpos : 0 < (hdr t st.s hw).natAbs := Int.natAbs_pos.mpr hdw
  have hTall : ∀ h, jT N t st hw * (hdr t st.s h).natAbs ≤
      hV N t.q (hdr t st.s h) (st.hp N h) := by
    intro h
    by_cases hd : hdr t st.s h = 0
    · simp [hd]
    · have h1 := hW.2 h hd
      have h2 : jT N t st hw * (hdr t st.s hw).natAbs ≤
          hV N t.q (hdr t st.s hw) (st.hp N hw) := by
        unfold jT
        rw [Nat.mul_comm]
        exact Nat.mul_div_le _ _
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc jT N t st hw * (hdr t st.s h).natAbs * (hdr t st.s hw).natAbs
          = (jT N t st hw * (hdr t st.s hw).natAbs) * (hdr t st.s h).natAbs := by ring
        _ ≤ hV N t.q (hdr t st.s hw) (st.hp N hw) * (hdr t st.s h).natAbs :=
          Nat.mul_le_mul_right _ h2
        _ ≤ _ := h1
  have hsafe : ∀ h, (t.q : ℤ) + 1 ≤ st.lp N (st.f h) + (jT N t st hw : ℤ) * hdr t st.s h ∧
      (st.lp N (st.f h) : ℤ) + (jT N t st hw : ℤ) * hdr t st.s h + (t.q + 1) ≤ N :=
    fun h => safe_of_le (hfar (st.f h)).1 (hfar (st.f h)).2 (hTall h)
  have hrun' := hrun (jT N t st hw) hsafe
  have hcfg := jump_cfg (N := N) (st := st) hdw hwf.1 hwf.2
  refine ⟨⟨hI.hs, by show 0 ≤ t.q + 1; omega, ?_, ?_, ⟨(st.jump N t hw).cfg N, hI.hs, rfl⟩⟩,
    jT N t st hw * jper t st.s, ?_⟩
  · show t.q + 1 + hV N t.q (hdr t st.s hw) (st.hp N hw) % (hdr t st.s hw).natAbs ≤
      2 * t.q + 2 + 0
    have h3 := Nat.mod_lt (hV N t.q (hdr t st.s hw) (st.hp N hw)) hpos
    have h4 := hdabs hw
    rw [Int.abs_eq_natAbs] at h4
    have h5 : (hdr t st.s hw).natAbs ≤ jper t st.s := by exact_mod_cast h4
    omega
  · intro j
    show jNew N t st hw (st.f.symm (Equiv.swap (st.f hw) (Fin.last n) j.castSucc)) ≤ N
    unfold jNew
    have := hsafe (st.f.symm (Equiv.swap (st.f hw) (Fin.last n) j.castSucc))
    show ((st.lp N (st.f _) : ℤ) + (jT N t st hw : ℤ) * hdr t st.s _).toNat ≤ N
    omega
  · rw [hcfg]
    exact hrun'

end Agafonov.Holzer.Alg
