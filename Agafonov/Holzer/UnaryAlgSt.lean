module
public import Agafonov.Holzer.UnarySimCycle
@[expose] public section

/-!
# The simulation state of the upper-bound algorithm (Theorem 17)

A table machine with `n + 1` heads is simulated by keeping `n` head positions exactly (the
slots) and one head, the anchor, as a small offset `e` from a marker.  The permutation `f`
sends each head to its location: locations `0, …, n - 1` are slots, location `n` is the
anchor.  `St.cfg` is the configuration of the simulated machine that a state represents.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim

variable {n : ℕ}

/-- Algorithm state. -/
structure St (n : ℕ) where
  s : ℕ
  m : ℕ
  f : Equiv.Perm (Fin (n + 1))
  xs : Fin n → ℕ
  α : Bool
  e : ℕ

/-- Position of the anchor: `e` from the left marker, or `e` from the right one. -/
def apos (N : ℕ) (α : Bool) (e : ℕ) : ℕ := if α then N - e else e

/-- Positions by location. -/
def St.lp (N : ℕ) (st : St n) : Fin (n + 1) → ℕ :=
  Fin.lastCases (motive := fun _ => ℕ) (apos N st.α st.e) st.xs

/-- The configuration of the simulated machine represented by a state. -/
def St.cfg (N : ℕ) (st : St n) : Cfg (n + 1) := (st.s, fun h => st.lp N (st.f h))

theorem lp_last (N : ℕ) (st : St n) : st.lp N (Fin.last n) = apos N st.α st.e := by
  simp [St.lp]

theorem lp_cast (N : ℕ) (st : St n) (j : Fin n) : st.lp N j.castSucc = st.xs j := by
  simp [St.lp]

/-- One ordinary step of the simulated machine, on the state. -/
def St.step (N : ℕ) (t : Tab (n + 1)) (st : St n) : Option (St n) :=
  match t.act st.s (fun h => vw N (st.lp N (st.f h))) with
  | none => none
  | some (s', mv) =>
    if Legal N mv (fun h => st.lp N (st.f h)) then
      some (St.mk s' (st.m + 1) st.f
        (fun j => st.xs j + (mv (st.f.symm j.castSucc)).val - 1) st.α
        (if st.α then st.e + 1 - (mv (st.f.symm (Fin.last n))).val
         else st.e + (mv (st.f.symm (Fin.last n))).val - 1))
    else none

theorem step_none {N : ℕ} {t : Tab (n + 1)} {st : St n}
    (h : st.step N t = none) : stepS N t (st.cfg N) = none := by
  unfold St.step at h
  split at h
  · rename_i hact
    simp only [stepS, St.cfg, hact]
  · rename_i s' mv hact
    split at h
    · exact absurd h (by simp)
    · rename_i hleg
      simp only [stepS, St.cfg, hact]
      change (if Legal N mv (fun h => st.lp N (st.f h)) then
        some (s', fun i => mvp (mv i) (st.lp N (st.f i))) else none) = none
      exact ite_eq_right hleg

theorem step_some {N : ℕ} {t : Tab (n + 1)} {st st' : St n}
    (hN : st.e + 1 ≤ N)
    (h : st.step N t = some st') : stepS N t (st.cfg N) = some (st'.cfg N) := by
  unfold St.step at h
  split at h
  · exact absurd h (by simp)
  · rename_i s' mv hact
    split at h
    · rename_i hleg
      cases h
      simp only [stepS, St.cfg, hact]
      change (if Legal N mv (fun h => st.lp N (st.f h)) then
        some (s', fun i => mvp (mv i) (st.lp N (st.f i))) else none) = _
      rw [ite_eq_left hleg]
      apply congrArg some
      refine Prod.ext rfl ?_
      funext h0
      show mvp (mv h0) (st.lp N (st.f h0)) = St.lp N _ (st.f h0)
      rcases Fin.eq_castSucc_or_eq_last (st.f h0) with ⟨j, hj⟩ | hj
      · have hs : st.f.symm j.castSucc = h0 := (Equiv.symm_apply_eq _).mpr hj.symm
        rw [hj, lp_cast, lp_cast]
        simp only [mvp, hs]
      · have hs : st.f.symm (Fin.last n) = h0 := (Equiv.symm_apply_eq _).mpr hj.symm
        have h1 : mv h0 = 0 → st.lp N (st.f h0) ≠ 0 := (hleg h0).1
        have h2 : mv h0 = 2 → st.lp N (st.f h0) ≠ N := (hleg h0).2
        rw [hj, lp_last] at h1 h2
        have h1' : (mv h0).val = 0 → apos N st.α st.e ≠ 0 :=
          fun hv => h1 (Fin.ext (by simpa using hv))
        have h2' : (mv h0).val = 2 → apos N st.α st.e ≠ N :=
          fun hv => h2 (Fin.ext (by simpa using hv))
        have h3 := (mv h0).isLt
        rw [hj, lp_last, lp_last]
        simp only [mvp, hs]
        cases hA : st.α
        · simp only [apos, hA, Bool.false_eq_true, ite_false] at h1' h2' ⊢
        · simp only [apos, hA, ite_true] at h1' h2' ⊢
          omega
    · exact absurd h (by simp)

/-- Re-anchoring: the slot `j` becomes the anchor and the old anchor takes its place. -/
def St.reanchor (N : ℕ) (st : St n) (j : Fin n) : St n :=
  St.mk st.s 0 (st.f.trans (Equiv.swap j.castSucc (Fin.last n)))
    (Function.update st.xs j (apos N st.α st.e))
    (decide (N - st.xs j < st.xs j))
    (if N - st.xs j < st.xs j then N - st.xs j else st.xs j)

theorem reanchor_cfg {N : ℕ} {st : St n} (j : Fin n) (hx : st.xs j ≤ N) :
    (st.reanchor N j).cfg N = st.cfg N := by
  unfold St.cfg
  refine Prod.ext rfl ?_
  funext h0
  show (st.reanchor N j).lp N ((st.reanchor N j).f h0) = st.lp N (st.f h0)
  have hf : (st.reanchor N j).f h0 = Equiv.swap j.castSucc (Fin.last n) (st.f h0) := rfl
  rw [hf]
  rcases Fin.eq_castSucc_or_eq_last (st.f h0) with ⟨i, hi⟩ | hi
  · by_cases hij : i = j
    · subst hij
      rw [hi, Equiv.swap_apply_left, lp_last, lp_cast]
      show apos N (decide (N - st.xs i < st.xs i))
        (if N - st.xs i < st.xs i then N - st.xs i else st.xs i) = st.xs i
      by_cases hlt : N - st.xs i < st.xs i
      · simp only [apos, hlt, decide_true, ite_true]
        omega
      · simp [apos, hlt]
    · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
      rw [hi, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_lt_last i).ne, lp_cast, lp_cast]
      show Function.update st.xs j _ i = _
      rw [Function.update_of_ne hij]
  · rw [hi, Equiv.swap_apply_right, lp_last, lp_cast]
    show Function.update st.xs j _ j = _
    rw [Function.update_self]

end Agafonov.Holzer.Alg
