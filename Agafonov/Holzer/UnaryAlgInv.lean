module
public import Agafonov.Holzer.UnaryAlgJump
public import Agafonov.Holzer.UnaryAlgSt
@[expose] public section

/-!
# The invariant of the upper-bound algorithm (Theorem 17)

`Inv N t st` collects what is needed of an algorithm state: the register bounds, and the
history witness (`m` genuine steps led to the current configuration), used for the jump.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim

variable {n : ℕ}

/-- A slot value is within `2q + 2` of a marker. -/
def near (N q y : ℕ) : Prop := y ≤ 2 * q + 2 ∨ N - y ≤ 2 * q + 2

/-- The invariant of the algorithm. -/
structure Inv (N : ℕ) (t : Tab (n + 1)) (st : St n) : Prop where
  hs : st.s < t.q
  hm : st.m ≤ t.q + 1
  he : st.e ≤ 2 * t.q + 2 + st.m
  hx : ∀ j, st.xs j ≤ N
  hist : ∃ c0 : Cfg (n + 1), c0.1 < t.q ∧ runS N t c0 st.m = some (st.cfg N)

/-- The same state with another step counter. -/
def St.setM (st : St n) (m : ℕ) : St n := St.mk st.s m st.f st.xs st.α st.e

theorem setM_cfg (N : ℕ) (st : St n) (m : ℕ) : (st.setM m).cfg N = st.cfg N := rfl

theorem step_eq {N : ℕ} {t : Tab (n + 1)} {st st' : St n} (h : st.step N t = some st') :
    ∃ s' mv, t.act st.s (fun h => vw N (st.lp N (st.f h))) = some (s', mv) ∧
      Legal N mv (fun h => st.lp N (st.f h)) ∧
      st' = St.mk s' (st.m + 1) st.f
        (fun j => st.xs j + (mv (st.f.symm j.castSucc)).val - 1) st.α
        (if st.α then st.e + 1 - (mv (st.f.symm (Fin.last n))).val
         else st.e + (mv (st.f.symm (Fin.last n))).val - 1) := by
  unfold St.step at h
  split at h
  · exact absurd h (by simp)
  · rename_i s' mv hact
    split at h
    · rename_i hleg
      cases h
      exact ⟨s', mv, hact, hleg, rfl⟩
    · exact absurd h (by simp)

theorem Inv.step {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    {st st' : St n} (hI : Inv N t st) (hm : st.m ≤ t.q) (h : st.step N t = some st') :
    Inv N t st' := by
  have hN' : st.e + 1 ≤ N := by have := hI.he; omega
  have hcfg := step_some hN' h
  obtain ⟨s', mv, hact, hleg, hst⟩ := step_eq h
  subst hst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hv.2 st.s hI.hs _ _ _ hact
  · show st.m + 1 ≤ t.q + 1
    omega
  · show (if st.α then st.e + 1 - (mv (st.f.symm (Fin.last n))).val
         else st.e + (mv (st.f.symm (Fin.last n))).val - 1) ≤ 2 * t.q + 2 + (st.m + 1)
    have := hI.he
    have h3 := (mv (st.f.symm (Fin.last n))).isLt
    split_ifs <;> omega
  · intro j
    show st.xs j + (mv (st.f.symm j.castSucc)).val - 1 ≤ N
    have h2 : mv (st.f.symm j.castSucc) = 2 →
        st.lp N (st.f (st.f.symm j.castSucc)) ≠ N := (hleg (st.f.symm j.castSucc)).2
    rw [Equiv.apply_symm_apply, lp_cast] at h2
    have h2' : (mv (st.f.symm j.castSucc)).val = 2 → st.xs j ≠ N :=
      fun hv => h2 (Fin.ext (by simpa using hv))
    have h3 := (mv (st.f.symm j.castSucc)).isLt
    have := hI.hx j
    omega
  · obtain ⟨c0, hc0, hrun⟩ := hI.hist
    refine ⟨c0, hc0, ?_⟩
    show (runS N t c0 st.m).bind (stepS N t) = _
    rw [hrun]
    exact hcfg

theorem Inv.setM {N : ℕ} {t : Tab (n + 1)} {st : St n} (hI : Inv N t st)
    (he : st.e ≤ 2 * t.q + 2) : Inv N t (st.setM 0) := by
  refine ⟨hI.hs, by show 0 ≤ t.q + 1; omega, ?_, hI.hx, ⟨st.cfg N, hI.hs, rfl⟩⟩
  show st.e ≤ 2 * t.q + 2 + 0
  omega

theorem apos_le (N : ℕ) (α : Bool) (e : ℕ) (he : e ≤ N) : apos N α e ≤ N := by
  unfold apos
  split_ifs <;> omega

theorem Inv.reanchor {N : ℕ} {t : Tab (n + 1)} {st : St n} (hI : Inv N t st)
    (hN : 10 * (t.q + 1) ≤ N) (j : Fin n) (hj : near N t.q (st.xs j)) :
    Inv N t (st.reanchor N j) := by
  have hej : st.e ≤ N := by have := hI.he; have := hI.hm; omega
  have hxj := hI.hx j
  have hcfg := reanchor_cfg (N := N) (st := st) j hxj
  refine ⟨hI.hs, by show 0 ≤ t.q + 1; omega, ?_, ?_, ⟨st.cfg N, hI.hs, ?_⟩⟩
  · show (if N - st.xs j < st.xs j then N - st.xs j else st.xs j) ≤ 2 * t.q + 2 + 0
    unfold near at hj
    split_ifs <;> omega
  · intro i
    show Function.update st.xs j (apos N st.α st.e) i ≤ N
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact apos_le N _ _ hej
    · rw [Function.update_of_ne hij]
      exact hI.hx i
  · show (some (st.cfg N)) = some ((st.reanchor N j).cfg N)
    rw [hcfg]

/-- No slot is near a marker and the anchor is far: every location is far from both markers. -/
theorem far_of_not_near {N : ℕ} {t : Tab (n + 1)} {st : St n} (hI : Inv N t st)
    (hN : 10 * (t.q + 1) ≤ N) (he : 2 * t.q + 2 < st.e)
    (hn : ∀ j, ¬ near N t.q (st.xs j)) :
    ∀ l : Fin (n + 1), 2 * t.q + 2 < st.lp N l ∧ 2 * t.q + 2 < N - st.lp N l := by
  intro l
  refine Fin.lastCases ?_ (fun j => ?_) l
  · rw [lp_last]
    have := hI.he
    have := hI.hm
    unfold apos
    split_ifs <;> omega
  · rw [lp_cast]
    have := hn j
    unfold near at this
    omega

theorem step_state_lt {N : ℕ} {t : Tab k} (hv : t.Valid) {c c' : Cfg k} (hc : c.1 < t.q)
    (h : stepS N t c = some c') : c'.1 < t.q := by
  unfold stepS at h
  split at h
  · exact absurd h (by simp)
  · rename_i s' mv hact
    split at h
    · cases h
      exact hv.2 _ hc _ _ _ hact
    · exact absurd h (by simp)

/-- A full step counter and a far configuration give the lookback needed for a jump. -/
theorem lookback_of_inv {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) {st : St n}
    (hI : Inv N t st) (hm : st.m = t.q + 1)
    (hfar : ∀ l : Fin (n + 1), 2 * t.q + 2 < st.lp N l ∧ 2 * t.q + 2 < N - st.lp N l) :
    Lookback t st.s := by
  obtain ⟨c0, hc0, hrun⟩ := hI.hist
  rw [hm] at hrun
  have hq : t.q + 1 = 1 + t.q := Nat.add_comm _ _
  have hsplit : runS N t c0 (1 + t.q) = some (st.cfg N) := by
    rw [hq] at hrun
    exact hrun
  rw [runS_add] at hsplit
  cases h1 : runS N t c0 1 with
  | none => rw [h1] at hsplit; simp at hsplit
  | some c1 =>
    rw [h1] at hsplit
    simp only [Option.bind_some] at hsplit
    have hstep : stepS N t c0 = some c1 := by simpa [runS] using h1
    have hu : c1.1 < t.q := step_state_lt hv hc0 hstep
    have hor := orb_of_run hsplit (by
      intro m hm' cm hcm i
      have hsum : runS N t c1 (m + (t.q - m)) = some (st.cfg N) := by
        rw [Nat.add_sub_cancel' hm'.le]
        exact hsplit
      rw [runS_add, hcm] at hsum
      simp only [Option.bind_some] at hsum
      have hd := run_dist hsum i
      have hf := hfar (st.f i)
      simp only [St.cfg] at hd
      omega)
    exact ⟨c1.1, hu, hor.1.symm, hor.2⟩

end Agafonov.Holzer.Alg
