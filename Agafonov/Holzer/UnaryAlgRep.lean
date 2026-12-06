module
public import Agafonov.Holzer.UnaryAlgStepA
public import Agafonov.Holzer.UnaryAlgLookSpec
public import Agafonov.Holzer.UnaryAlgRound
public import Agafonov.Holzer.UnaryAlgIter
@[expose] public section

/-!
# Representation of an algorithm state by registers and slots (Theorem 17)

`Rep` says that a register/slot state represents the algorithm state `st` of the simulated
table machine with code `e`. The scalar registers hold the state, the step counter, the anchor
offset and side, the code, the state count and the input width. The array `rHd` holds the
permutation and the slots hold the positions. `Free` names the registers a block may overwrite
without disturbing `Rep`.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim Agafonov.Holzer.Diag

local notation "upd" => Function.update

variable {n : ℕ}

/-- Register indices that carry no structural meaning (scratch scalars and array columns other
than the head array). -/
def Free (n i : ℕ) : Prop :=
  7 ≤ i ∧ i < Rn n ∧ ¬ (10 ≤ i ∧ i < 24) ∧ i ≠ 24 ∧ i ≠ 29 ∧ ¬ (40 ≤ i ∧ i < 52) ∧
    ¬ (80 ≤ i ∧ (i - 80) % 8 = 1)

theorem Free.plain {n i : ℕ} (h : Free n i) : (registerEnv n).Plain (rg n i) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  by_cases hi : i < 10
  · exact plain_lt hi
  · exact plain_ge h2 (by omega)

/-- The state `s` represents `st`. -/
structure Rep (n W Z e N : ℕ) (st : St n) (s : RMState (Rn n) n) : Prop where
  good : Good n W Z s.reg
  rs : s.reg (rS n) = st.s
  rm : s.reg (rM n) = st.m
  re : s.reg (rE n) = st.e
  ral : s.reg (rAl n) = (if st.α then 1 else 0)
  re0 : s.reg (rE0 n) = e
  rq : s.reg (rQ n) = codeQ e
  rwd : s.reg (rWd n) = W
  rhd : ∀ j : Fin (n + 1), s.reg (rHd n j.val) = (st.f.symm j).val
  sl : ∀ j : Fin n, s.slot j = st.xs j
  hq0 : 0 < codeQ e
  hz1 : 3 ^ (n + 1) ≤ Z
  hz2 : 1 + 2 * (n + 1) ≤ Z
  hz3 : 2 ^ codeQ e ≤ Z
  hz4 : 4 * codeQ e + 4 ≤ Z
  hN : 10 * (codeQ e + 1) ≤ N
  hI : Inv N (codeTab (n + 1) e) st

theorem Rep.upd {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s)
    {i : ℕ} (hi : Free n i) {v : ℕ} (hv : v ≤ Z) : Rep n W Z e N st (s.setReg (rg n i) v) := by
  have hf := hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hi
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hne : ∀ k, k < Rn n → k ≠ i → rg n k ≠ rg n i := fun k hk hki =>
    rg_ne (by omega) h2 hki
  have key : ∀ k, k < Rn n → k ≠ i → (s.setReg (rg n i) v).reg (rg n k) = s.reg (rg n k) := by
    intro k hk hki
    simp only [RMState.setReg]
    rw [Function.update_of_ne (hne k hk hki)]
  have hgood : Good n W Z (s.setReg (rg n i) v).reg :=
    h.good.upd hf.plain (fun hh => h5 (by
      have := rg_inj h2 (by omega) hh
      exact this)) hv
  refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN, h.hI⟩
  · rw [key 0 (by omega) (by omega)]; exact h.rs
  · rw [key 1 (by omega) (by omega)]; exact h.rm
  · rw [key 2 (by omega) (by omega)]; exact h.re
  · rw [key 3 (by omega) (by omega)]; exact h.ral
  · rw [key 4 (by omega) (by omega)]; exact h.re0
  · rw [key 5 (by omega) (by omega)]; exact h.rq
  · rw [key 6 (by omega) (by omega)]; exact h.rwd
  · intro j
    have hj := j.isLt
    rw [key (80 + 8 * j.val + 1) (by omega) (by omega)]; exact h.rhd j
  · intro j; exact h.sl j

theorem Rep.setSlot {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s)
    (j : Fin n) (v : ℕ) (st' : St n) (hs : st'.s = st.s) (hm : st'.m = st.m)
    (he : st'.e = st.e) (hal : st'.α = st.α) (hf : st'.f = st.f)
    (hx : ∀ i, st'.xs i = if i = j then v else st.xs i)
    (hI : Inv N (codeTab (n + 1) e) st') : Rep n W Z e N st' (s.setSlot j v) := by
  refine ⟨h.good, ?_, ?_, ?_, ?_, h.re0, h.rq, h.rwd, ?_, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN, hI⟩
  · rw [hs]; exact h.rs
  · rw [hm]; exact h.rm
  · rw [he]; exact h.re
  · rw [hal]; exact h.ral
  · intro i; rw [hf]; exact h.rhd i
  · intro i
    simp only [RMState.setSlot]
    rw [hx i]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne hij, ite_eq_right hij]; exact h.sl i

namespace RT

variable {α : Type} {S : ℕ} {B : ℕ} {P Q : ℕ → ℕ → α → RMState (Rn n) S → Prop}

/-- A loop over `k = 0 .. K - 1`. -/
theorem loopRange {R : ℕ} (K : ℕ)
    (I : ℕ → ℕ → ℕ → α → RMState R S → Prop)
    (h : ∀ k < K, RT B (I k) (I (k + 1))) : RT B (I 0) (I K) := by
  have key : ∀ k ≤ K, RT B (I 0) (I k) := by
    intro k
    induction k with
    | zero => intro _; exact RT.skip
    | succ k ih => intro hk; exact RT.seq (ih (by omega)) (h k (by omega))
  exact key K le_rfl

/-- Assign a constant. -/
theorem setC {Zf : α → ℕ} (d : Fin (Rn n)) (v : ℕ) (hd : (registerEnv n).Plain d)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → Good n W (Zf a) s.reg ∧ v ≤ Zf a)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setReg d v)) : RT B P Q := by
  refine RT.asgG Zf d (.const v) (fun r hr => by simp [Ex.regs] at hr) (by simp [Ex.dep]) hd
    (by simp [Ex.po]) (fun r hr => by simp [Ex.regs] at hr)
    (fun W M a s hs hp => ?_) (fun W M a s hs hp => ?_)
  · obtain ⟨hg, hv⟩ := hP W M a s hs hp
    exact ⟨hg, by simpa [Ex.cle] using hv, by simp [Ex.dpos]⟩
  · simpa [Ex.eval] using hQ W M a s hs hp

end RT

/-- The ghost data of a block. -/
structure Gh (n : ℕ) where
  st : St n
  e : ℕ
  Z : ℕ

theorem vw_zero (N : ℕ) : (vw N 0).val = 0 := by simp [vw]

theorem vw_N (N : ℕ) (hN : 0 < N) : (vw N N).val = 2 := by
  have : N ≠ 0 := by omega
  simp [vw, this]

theorem vw_mid (N x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ N) : (vw N x).val = 1 := by
  simp [vw, h0, h1]

theorem anchor_vw (N e : ℕ) (α : Bool) (hN : 0 < N) (he : e < N) :
    (vw N (apos N α e)).val = if e = 0 then (if α then 2 else 0) else 1 := by
  cases α
  · by_cases h0 : e = 0
    · subst h0; simp [apos, vw_zero]
    · have : e ≠ N := by omega
      simp [apos, h0, vw_mid N e h0 this]
  · by_cases h0 : e = 0
    · subst h0; simp [apos, vw_N N hN]
    · have h1 : N - e ≠ 0 := by omega
      have h2 : N - e ≠ N := by omega
      simp [apos, h0, vw_mid N _ h1 h2]

theorem rep_e_lt {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s) :
    st.e < N := by
  have h1 := h.hI.he
  have h2 := h.hI.hm
  have h3 := h.hN
  show st.e < N
  have : (codeTab (n + 1) e).q = codeQ e := rfl
  omega

theorem rep_N_pos {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s) :
    0 < N := by
  have := h.hN
  omega

theorem Rep.zle {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s) :
    4 ≤ Z := h.good.hZ

theorem free_vl {n k : ℕ} (hk : k ≤ n) : Free n (80 + 8 * k + 3) := by
  unfold Free
  have : Rn n = 80 + 8 * (n + 1) := rfl
  omega

theorem plain_vl {n k : ℕ} (hk : k ≤ n) : (registerEnv n).Plain (rVl n k) := (free_vl hk).plain

theorem ne_vl {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (h : j ≠ k) : rVl n j ≠ rVl n k :=
  rg_ne (by have : Rn n = 80 + 8 * (n + 1) := rfl; omega)
    (by have : Rn n = 80 + 8 * (n + 1) := rfl; omega) (by omega)

theorem anc_set {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s)
    (v : ℕ) (hv : v ≤ Z)
    (hprev : ∀ j : Fin n, s.reg (rVl n j.val) = (vw N (st.xs j)).val)
    (hval : v = (vw N (apos N st.α st.e)).val) :
    Rep n W Z e N st (s.setReg (rVl n n) v) ∧
      (∀ j : Fin n, (s.setReg (rVl n n) v).reg (rVl n j.val) = (vw N (st.xs j)).val) ∧
      (s.setReg (rVl n n) v).reg (rVl n n) = (vw N (apos N st.α st.e)).val := by
  refine ⟨h.upd (free_vl le_rfl) hv, fun j => ?_, ?_⟩
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (ne_vl j.isLt.le le_rfl (by have := j.isLt; omega))]
    exact hprev j
  · simp only [RMState.setReg, Function.update_self]
    exact hval

/-- The views of all locations are written to the registers `rVl`. -/
theorem views (B : ℕ) :
    RT (S := n) B (fun W M (a : Gh n) s => Rep n W a.Z a.e (B * M) a.st s)
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin (n + 1), s.reg (rVl n j.val) = (vw (B * M) (a.st.lp (B * M) j)).val) := by
  -- the slot locations
  have hslots : RT (S := n) B (fun W M (a : Gh n) s => Rep n W a.Z a.e (B * M) a.st s)
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin n, s.reg (rVl n j.val) = (vw (B * M) (a.st.xs j)).val) := by
    have hl := RT.loopRange (R := Rn n) (S := n) (B := B) (α := Gh n) n
      (fun k W M a s => Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin n, j.val < k → s.reg (rVl n j.val) = (vw (B * M) (a.st.xs j)).val) ?_
    · exact RT.mono hl (fun W M a s _ hp => ⟨hp, fun j hj => by omega⟩)
        (fun W M a s _ hq => ⟨hq.1, fun j => hq.2 j j.isLt⟩)
    · intro k hk
      have hset : ∀ (v : ℕ) (hv : v ≤ 2) (c : ℕ → ℕ → Prop),
          (∀ N x, 0 < N → c N x → (vw N x).val = v) →
          RT (S := n) B (fun W M (a : Gh n) s => (Rep n W a.Z a.e (B * M) a.st s ∧
            ∀ j : Fin n, j.val < k → s.reg (rVl n j.val) =
              (vw (B * M) (a.st.xs j)).val) ∧ c (B * M) (s.slot ⟨k, hk⟩))
            (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧
              ∀ j : Fin n, j.val < k + 1 → s.reg (rVl n j.val) =
                (vw (B * M) (a.st.xs j)).val) := by
        intro v hv c hc
        refine RT.setC (Zf := fun a => a.Z) (rVl n k) v (plain_vl hk.le) ?_ ?_
        · intro W M a s _ hp
          exact ⟨hp.1.1.good, by have := hp.1.1.zle; omega⟩
        · intro W M a s _ hp
          refine ⟨hp.1.1.upd (free_vl hk.le) (by have := hp.1.1.zle; omega), ?_⟩
          intro j hj
          by_cases hjk : j.val = k
          · have hj' : j = ⟨k, hk⟩ := Fin.ext hjk
            subst hj'
            simp only [RMState.setReg]
            rw [Function.update_self]
            exact (hc _ _ (rep_N_pos hp.1.1)
              (by rw [← hp.1.1.sl ⟨k, hk⟩]; exact hp.2)).symm
          · have hj2 : j.val < k := by omega
            simp only [RMState.setReg]
            rw [Function.update_of_ne (ne_vl (by have := j.isLt; omega) hk.le (by omega))]
            exact hp.1.2 j hj2
      refine RT.ifSlot ⟨k, hk⟩ ?_ ?_ ?_
      · exact RT.mono (hset 0 (by omega) (fun _ x => x = 0)
          (fun N x _ hx => by subst hx; exact vw_zero N))
          (fun W M a s _ hp => ⟨hp.1, hp.2⟩) (fun _ _ _ _ _ hq => hq)
      · exact RT.mono (hset 2 (by omega) (fun N x => x = N)
          (fun N x hN hx => by subst hx; exact vw_N x hN))
          (fun W M a s _ hp => ⟨hp.1, hp.2⟩) (fun _ _ _ _ _ hq => hq)
      · exact RT.mono (hset 1 (by omega) (fun N x => x ≠ 0 ∧ x ≠ N)
          (fun N x _ hx => vw_mid N x hx.1 hx.2))
          (fun W M a s _ hp => ⟨hp.1, hp.2⟩) (fun _ _ _ _ _ hq => hq)
  -- the anchor location
  have hanc : RT (S := n) B
      (fun W M (a : Gh n) s => Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin n, s.reg (rVl n j.val) = (vw (B * M) (a.st.xs j)).val)
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧
        (∀ j : Fin n, s.reg (rVl n j.val) = (vw (B * M) (a.st.xs j)).val) ∧
        s.reg (rVl n n) = (vw (B * M) (apos (B * M) a.st.α a.st.e)).val) := by
    have hRn : Rn n = 80 + 8 * (n + 1) := rfl
    refine RT.ifE0 (registerEnv n) (rFl n) (.reg (rE n)) (regsOk_reg _ (plain_lt (by omega)))
      (by show Ex.dep (Ex.reg (rE n)) ≤ 12; simp [Ex.dep]) (by show 1 ≤ 12; omega)
      (plain_fl n) ?_ ?_ ?_ ?_ ?_
    · simp only [Ex.regs, List.mem_singleton]
      exact rg_ne (n := n) (i := 29) (j := 2) (by omega) (by omega) (by omega)
    · intro W M a s hs hp
      exact ⟨hp.1.good.hc, hs.1 _⟩
    · intro W M a s hs hp
      exact hp.1.good.hf
    · refine RT.asgG (fun a : Gh n => a.Z) (rVl n n) (.mul (.const 2) (.reg (rAl n))) ?_ ?_
        (plain_vl le_rfl) (by simp [Ex.po]) ?_ ?_ ?_
      · intro r hr
        simp [Ex.regs] at hr
        subst hr
        exact plain_lt (i := 3) (by omega)
      · simp [Ex.dep]
      · intro r hr
        simp [Ex.regs] at hr
        subst hr
        exact smallReg_rg (i := 3) (by omega) (by omega) (by omega) (by omega)
      · intro W M a s _ hp
        refine ⟨hp.1.1.good, ?_, by simp [Ex.dpos]⟩
        have := hp.1.1.zle
        simp [Ex.cle]
        omega
      · intro W M a s _ hp
        have hr := hp.1.1
        have hal := hr.ral
        have he0 : a.st.e = 0 := by
          have := hp.2
          simp only [Ex.eval] at this
          rw [← hr.re]; exact this
        simp only [Ex.eval]
        refine anc_set hr _ ?_ hp.1.2 ?_
        · rw [hal]
          have := hr.zle
          split <;> simp
          omega
        · rw [anchor_vw _ _ _ (rep_N_pos hr) (rep_e_lt hr), ite_eq_left he0, hal]
          cases a.st.α <;> simp
    · refine RT.setC (Zf := fun a : Gh n => a.Z) (rVl n n) 1 (plain_vl le_rfl) ?_ ?_
      · intro W M a s _ hp
        exact ⟨hp.1.1.good, by have := hp.1.1.zle; omega⟩
      · intro W M a s _ hp
        have hr := hp.1.1
        have hne : a.st.e ≠ 0 := by
          have := hp.2
          simp only [Ex.eval] at this
          rw [hr.re] at this; omega
        refine anc_set hr 1 (by have := hr.zle; omega) hp.1.2 ?_
        rw [anchor_vw _ _ _ (rep_N_pos hr) (rep_e_lt hr), ite_eq_right hne]
  have hall := RT.seq hslots hanc
  refine RT.mono hall (fun _ _ _ _ _ hp => hp) (fun W M a s _ hq => ⟨hq.1, fun j => ?_⟩)
  obtain ⟨hr, hs, ha⟩ := hq
  induction j using Fin.lastCases with
  | last => simpa [lp_last] using ha
  | cast i => simpa [lp_cast] using hs i

end Agafonov.Holzer.Alg
