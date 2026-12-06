module
public import Agafonov.Holzer.UnaryAlgRep
@[expose] public section

/-!
# The ordinary step on registers and slots (Theorem 17, register layer)

Part A: after the lookup program the register file is `lkF a`; it still satisfies the global
invariant, and it agrees with the old file on every register that `Rep` mentions.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim Agafonov.Holzer.Diag

local notation "upd" => Function.update

variable {n : ℕ}

/-- Clean temporaries and the bound `Z` on small registers. -/
def Bd (n Z : ℕ) (ρ : Fin (Rn n) → ℕ) : Prop :=
  Ex.Clean (registerEnv n) 0 ρ ∧ ∀ r, SmallReg n r → ρ r ≤ Z

theorem Bd.upd {Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Bd n Z ρ) {d : Fin (Rn n)}
    (hd : (registerEnv n).Plain d) {v : ℕ} (hv : v ≤ Z) : Bd n Z (upd ρ d v) := by
  refine ⟨clean_updP h.1 hd v, fun r hr => ?_⟩
  by_cases hrd : r = d
  · subst hrd; simpa using hv
  · rw [Function.update_of_ne hrd]; exact h.2 r hr

theorem Bd.updPos {Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Bd n Z ρ) (v : ℕ) :
    Bd n Z (upd ρ (rPos n) v) := by
  refine ⟨clean_updP h.1 (plain_ge (by omega) (by omega)) v, fun r hr => ?_⟩
  rw [Function.update_of_ne hr.2.1]; exact h.2 r hr

theorem Bd.at {Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Bd n Z ρ) {i : ℕ} (hi : i < Rn n) (hWd : i ≠ 6)
    (hPos : i ≠ 24) (hScratch : ¬ (40 ≤ i ∧ i < 52)) : ρ (rg n i) ≤ Z :=
  h.2 _ (smallReg_rg hi hWd hPos hScratch)

theorem lkF_bd (a : LkG n) (hZ : 4 ≤ a.2) (hb : Bd n a.2 a.1) (hp2 : 2 ^ a.1 (rQ n) ≤ a.2) :
    Bd n a.2 (lkF a) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have b1 : Bd n a.2 (lk1 a) := hb.updPos _
  have b2 : Bd n a.2 (lk2 a) :=
    b1.upd (plain_ge (by omega) (by omega)) (by simp only [Ex.eval, ltE]; omega)
  have e2 : lk2 a (rE0 n) ≤ a.2 := b2.at (i := 4) (by omega) (by omega) (by omega) (by omega)
  have b3 : Bd n a.2 (lk3 a) :=
    (b2.upd (plain_ge (by omega) (by omega)) (le_trans (Nat.div_le_self _ _) e2)).upd
      (plain_ge (by omega) (by omega)) (by omega)
  have hlt : lk3 a (rLt n) ≤ 1 := by
    rw [lk3_Lt]; simp only [Ex.eval, ltE]; omega
  have b4 : Bd n a.2 (lk4 a) := by
    refine b3.upd (plain_lt (by omega)) ?_
    simp only [Ex.eval, defE]
    have h1 : lk3 a (rX n) % 2 ≤ 1 := by have := Nat.mod_lt (lk3 a (rX n)) (by norm_num : 0 < 2); omega
    have := Nat.mul_le_mul h1 hlt
    omega
  have x4 : lk4 a (rX n) ≤ a.2 := b4.at (i := 25) (by omega) (by omega) (by omega) (by omega)
  have b5 : Bd n a.2 (lk5 a) :=
    b4.upd (plain_ge (by omega) (by omega)) (by
      simp only [Ex.eval, halfE]; exact le_trans (Nat.div_le_self _ _) x4)
  have b6 : Bd n a.2 (lk6 a) :=
    (b5.upd (plain_ge (by omega) (by omega)) (by rw [lk5_Q]; exact hp2)).upd
      (plain_ge (by omega) (by omega)) (by omega)
  have x6 : lk6 a (rX n) ≤ a.2 := b6.at (i := 25) (by omega) (by omega) (by omega) (by omega)
  have b7 : Bd n a.2 (lk7 a) :=
    b6.upd (plain_lt (by omega)) (by
      simp only [Ex.eval, dstE]
      exact le_trans (le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)) x6)
  have x7 : lk7 a (rX n) ≤ a.2 := b7.at (i := 25) (by omega) (by omega) (by omega) (by omega)
  have b8 : Bd n a.2 (lk8 a) :=
    b7.upd (plain_ge (by omega) (by omega)) (by
      simp only [Ex.eval, divP2E]; exact le_trans (Nat.div_le_self _ _) x7)
  have key : ∀ m, m ≤ n + 1 → Bd n a.2 (lkG m a) := by
    intro m
    induction m with
    | zero => intro _; exact b8
    | succ m ih0 =>
      intro hm
      have ih := ih0 (by omega)
      rw [lkG_succ]
      simp only [mvStep]
      have hx : lkG m a (rX n) ≤ a.2 := ih.at (i := 25) (by omega) (by omega) (by omega) (by omega)
      refine (ih.upd (plain_arr (h := m) (c := 0) (by omega) (by omega)) ?_).upd
        (plain_ge (by omega) (by omega)) (le_trans (Nat.div_le_self _ _) hx)
      · have := Nat.mod_lt (lkG m a (rX n) % 4) (by norm_num : 0 < 3); omega
  exact key (n + 1) le_rfl

theorem lkF_frame (a : LkG n) {i : ℕ} (hi : i < Rn n) (h8 : i ≠ 8) (h9 : i ≠ 9) (h24 : i ≠ 24)
    (h25 : i ≠ 25) (h26 : i ≠ 26) (h27 : i ≠ 27) (h28 : i ≠ 28)
    (hmv : ¬ (80 ≤ i ∧ (i - 80) % 8 = 0)) : lkF a (rg n i) = a.1 (rg n i) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have key : ∀ m, m ≤ n + 1 → lkG m a (rg n i) = lk8 a (rg n i) := by
    intro m
    induction m with
    | zero => intro _; rw [lkG_zero]
    | succ m ih =>
      intro hm
      rw [lkG_succ]
      simp only [mvStep]
      rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
        Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
      exact ih (by omega)
  unfold lkF
  rw [key (n + 1) le_rfl]
  simp (disch := omega) [lk8, lk7, lk6, lk5, lk4, lk3, lk2, lk1, Function.update_apply, rg_eq_iff, h8, h9, h24, h25, h26, h27, h28]

theorem Rep.frame {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s)
    (s' : RMState (Rn n) n) (hs : s'.slot = s.slot)
    (hr : ∀ i, i < Rn n → (i ≤ 6 ∨ (80 ≤ i ∧ (i - 80) % 8 = 1)) →
      s'.reg (rg n i) = s.reg (rg n i))
    (hg : Good n W Z s'.reg) : Rep n W Z e N st s' := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  exact {
  good := hg
  rs := by rw [hr 0 (by omega) (by omega)]; exact h.rs
  rm := by rw [hr 1 (by omega) (by omega)]; exact h.rm
  re := by rw [hr 2 (by omega) (by omega)]; exact h.re
  ral := by rw [hr 3 (by omega) (by omega)]; exact h.ral
  re0 := by rw [hr 4 (by omega) (by omega)]; exact h.re0
  rq := by rw [hr 5 (by omega) (by omega)]; exact h.rq
  rwd := by rw [hr 6 (by omega) (by omega)]; exact h.rwd
  rhd := fun j => by
    have hj := j.isLt
    rw [hr (80 + 8 * j.val + 1) (by have : Rn n = 80 + 8 * (n + 1) := rfl; omega) (by omega)]
    exact h.rhd j
  sl := fun j => by rw [hs]; exact h.sl j
  hq0 := h.hq0
  hz1 := h.hz1
  hz2 := h.hz2
  hz3 := h.hz3
  hz4 := h.hz4
  hN := h.hN
  hI := h.hI }

theorem Rep.zW {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s) :
    Z ≤ W := by
  have h1 := h.good.hZ
  have h2 := h.good.hW
  have : Z ≤ Z ^ 6 := Nat.le_self_pow (by norm_num) Z
  omega

theorem Rep.nW {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s) :
    n + 1 ≤ W := by
  have := h.zW
  have := h.hz2
  omega

theorem free_arr {n h c : ℕ} (hh : h ≤ n) (hc : 2 ≤ c) (_hc2 : c ≠ 1) (hc3 : c < 8) :
    Free n (80 + 8 * h + c) := by
  unfold Free
  have : Rn n = 80 + 8 * (n + 1) := rfl
  omega

/-- The views of the heads, scattered from the views of the locations. -/
theorem headViews (B : ℕ) :
    RT (S := n) B
      (fun W M (a : Gh n) s => Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin (n + 1), s.reg (rVl n j.val) = (vw (B * M) (a.st.lp (B * M) j)).val)
      (fun W M a s => (Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin (n + 1), s.reg (rVl n j.val) = (vw (B * M) (a.st.lp (B * M) j)).val) ∧
        ∀ h : Fin (n + 1), s.reg (rVw n h.val) =
          (vw (B * M) (a.st.lp (B * M) (a.st.f h))).val) := by
  have hl := RT.loopRange (R := Rn n) (S := n) (B := B) (α := Gh n) (n + 1)
    (fun k W M a s => (Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin (n + 1), s.reg (rVl n j.val) = (vw (B * M) (a.st.lp (B * M) j)).val) ∧
      ∀ j : Fin (n + 1), j.val < k →
        s.reg (rVw n (a.st.f.symm j).val) = (vw (B * M) (a.st.lp (B * M) j)).val) ?_
  · refine RT.mono hl (fun W M a s _ hp => ⟨hp, fun j hj => by omega⟩)
      (fun W M a s _ hq => ⟨hq.1, fun h => ?_⟩)
    simpa using hq.2 (a.st.f h) (a.st.f h).isLt
  · intro k hk
    have hRn : Rn n = 80 + 8 * (n + 1) := rfl
    refine RT.scatter (n := n) (rFl n) (rHd n k) (rVl n k) (fun i => rVw n i) (n + 1) ?_
      (plain_arr (by omega) (by omega)) (plain_fl n) (plain_vl (by omega)) ?_
      (fun i hi => plain_arr (by omega) (by omega)) ?_ ?_ ?_ ?_
    · intro W M a s _ hp
      exact hp.1.1.nW
    · exact rg_ne (n := n) (i := 29) (j := 80 + 8 * k + 1) (by omega) (by omega) (by omega)
    · intro W M a s _ hp
      exact hp.1.1.good.hc
    · intro W M a s _ hp
      exact hp.1.1.good.hf
    · intro W M a s _ hp
      have := hp.1.1.rhd ⟨k, hk⟩
      have hh := (a.st.f.symm ⟨k, hk⟩).isLt
      show s.reg (rHd n k) < n + 1
      rw [show s.reg (rHd n k) = _ from this]
      exact hh
    · intro W M a s _ hp
      have hr := hp.1.1
      have hidxv : s.reg (rHd n k) = (a.st.f.symm ⟨k, hk⟩).val := hr.rhd ⟨k, hk⟩
      have hvl : s.reg (rVl n k) = (vw (B * M) (a.st.lp (B * M) ⟨k, hk⟩)).val :=
        hp.1.2 ⟨k, hk⟩
      have hh := (a.st.f.symm ⟨k, hk⟩).isLt
      have hv2 := (vw (B * M) (a.st.lp (B * M) ⟨k, hk⟩)).isLt
      have hz := hr.zle
      simp only [hidxv, hvl]
      refine ⟨⟨hr.upd (free_arr (by omega) (by omega) (by omega) (by omega)) (by omega), ?_⟩, ?_⟩
      · intro j
        simp only [RMState.setReg]
        rw [Function.update_of_ne (rg_ne (by have := j.isLt; omega) (by omega) (by have := j.isLt; omega))]
        exact hp.1.2 j
      · intro j hj
        simp only [RMState.setReg]
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          simp
        · have hne : (a.st.f.symm j).val ≠ (a.st.f.symm ⟨k, hk⟩).val :=
            fun h => hjk (a.st.f.symm.injective (Fin.ext h))
          have hjk' : j.val < k := by
            have : j.val ≠ k := fun h => hjk (Fin.ext h)
            omega
          rw [Function.update_of_ne (rg_ne (by have := (a.st.f.symm j).isLt; omega) (by omega) (by omega))]
          exact hp.2 j hjk'

/-- The state after the head views have been computed. -/
def HV (n B W M : ℕ) (a : Gh n) (s : RMState (Rn n) n) : Prop :=
  (Rep n W a.Z a.e (B * M) a.st s ∧
    ∀ j : Fin (n + 1), s.reg (rVl n j.val) = (vw (B * M) (a.st.lp (B * M) j)).val) ∧
  ∀ h : Fin (n + 1), s.reg (rVw n h.val) = (vw (B * M) (a.st.lp (B * M) (a.st.f h))).val

theorem HV.upd {B W M : ℕ} {a : Gh n} {s : RMState (Rn n) n} (h : HV n B W M a s) {i : ℕ}
    (hi : Free n i) (h80 : i < 80) {v : ℕ} (hv : v ≤ a.Z) : HV n B W M a (s.setReg (rg n i) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨⟨hr, hl⟩, hw⟩ := h
  refine ⟨⟨hr.upd hi hv, fun j => ?_⟩, fun j => ?_⟩
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by have := j.isLt; omega) (by omega) (by omega))]
    exact hl j
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by have := j.isLt; omega) (by omega) (by omega))]
    exact hw j

/-- Horner evaluation of a base-3 view index, most significant head first. -/
def hor (w : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * hor w n k + w (n - k)

theorem hor_lt (w : ℕ → ℕ) (n : ℕ) (hw : ∀ i, w i ≤ 2) : ∀ k, hor w n k < 3 ^ k
  | 0 => by simp [hor]
  | k + 1 => by
    have := hor_lt w n hw k
    have := hw (n - k)
    simp only [hor, pow_succ]
    omega

theorem hor_eq (w : ℕ → ℕ) (n : ℕ) :
    ∀ k, k ≤ n + 1 → hor w n k = ∑ i ∈ Finset.range k, w (n + 1 - k + i) * 3 ^ i
  | 0, _ => by simp [hor]
  | k + 1, hk => by
    rw [hor, hor_eq w n k (by omega), Finset.sum_range_succ' _ k, Finset.mul_sum]
    have h1 : ∀ i ∈ Finset.range k, 3 * (w (n + 1 - k + i) * 3 ^ i) =
        w (n + 1 - (k + 1) + (i + 1)) * 3 ^ (i + 1) := by
      intro i _
      have : n + 1 - (k + 1) + (i + 1) = n + 1 - k + i := by omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_congr rfl h1]
    have : n + 1 - (k + 1) + 0 = n - k := by omega
    rw [this]
    simp

/-- The head views of the ghost state, as a function of the head index. -/
def wf (N : ℕ) (st : St n) (i : ℕ) : ℕ :=
  if h : i < n + 1 then (vw N (st.lp N (st.f ⟨i, h⟩))).val else 0

theorem wf_le (N : ℕ) (st : St n) (i : ℕ) : wf N st i ≤ 2 := by
  unfold wf
  split
  · have := (vw N (st.lp N (st.f ⟨i, ‹_›⟩))).isLt; omega
  · omega

theorem hor_viewIdx (N : ℕ) (st : St n) :
    hor (wf N st) n (n + 1) = viewIdx (fun h : Fin (n + 1) => vw N (st.lp N (st.f h))) := by
  rw [hor_eq _ _ _ le_rfl]
  unfold viewIdx
  rw [← Fin.sum_univ_eq_sum_range (fun i => wf N st (n + 1 - (n + 1) + i) * 3 ^ i) (n + 1)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [wf, i.isLt]

/-- The view index of the heads is written to the register `rV`. -/
theorem hornerV (B : ℕ) :
    RT (S := n) B (fun W M a s => HV n B W M a s)
      (fun W M a s => HV n B W M a s ∧
        s.reg (rV n) = viewIdx (fun h : Fin (n + 1) => vw (B * M) (a.st.lp (B * M) (a.st.f h)))) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hset : RT (S := n) B (fun W M a s => HV n B W M a s)
      (fun W M a s => HV n B W M a s ∧ s.reg (rV n) = 0) := by
    refine RT.setC (Zf := fun a : Gh n => a.Z) (rV n) 0 (plain_lt (by omega)) ?_ ?_
    · intro W M a s _ hp
      exact ⟨hp.1.1.good, by omega⟩
    · intro W M a s _ hp
      refine ⟨hp.upd (i := 7) ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by omega⟩ (by omega) (by omega), ?_⟩
      simp [RMState.setReg]
  have hl := RT.loopRange (R := Rn n) (S := n) (B := B) (α := Gh n) (n + 1)
    (fun k W M a s => HV n B W M a s ∧ s.reg (rV n) = hor (wf (B * M) a.st) n k) ?_
  · refine RT.seq hset (RT.mono hl (fun W M a s _ hp => ⟨hp.1, by simpa [hor] using hp.2⟩)
      (fun W M a s _ hq => ⟨hq.1, ?_⟩))
    rw [hq.2, hor_viewIdx]
  · intro k hk
    have hnk : n - k < n + 1 := by omega
    refine RT.asgG (fun a : Gh n => a.Z) (rV n)
      (.add (.mul (.const 3) (.reg (rV n))) (.reg (rVw n (n - k)))) ?_ ?_
      (plain_lt (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
    · intro r hr
      simp [Ex.regs] at hr
      rcases hr with rfl | rfl
      · exact plain_lt (i := 7) (by omega)
      · exact plain_arr (by omega) (by omega)
    · simp [Ex.dep]
    · intro r hr
      simp [Ex.regs] at hr
      rcases hr with rfl | rfl
      · exact smallReg_rg (i := 7) (by omega) (by omega) (by omega) (by omega)
      · exact smallReg_rg (i := 80 + 8 * (n - k) + 2) (by omega) (by omega) (by omega) (by omega)
    · intro W M a s _ hp
      refine ⟨hp.1.1.1.good, ?_, by simp [Ex.dpos]⟩
      have := hp.1.1.1.zle
      simp [Ex.cle]
      omega
    · intro W M a s _ hp
      have hz1 := hp.1.1.1.hz1
      have hw : s.reg (rVw n (n - k)) = wf (B * M) a.st (n - k) := by
        have := hp.1.2 ⟨n - k, hnk⟩
        simp only [wf, dite_eq_left hnk]
        exact this
      have hlt := hor_lt (wf (B * M) a.st) n (wf_le _ _) (k + 1)
      have hpw : 3 ^ (k + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hev : Ex.eval s.reg (.add (.mul (.const 3) (.reg (rV n))) (.reg (rVw n (n - k)))) =
          hor (wf (B * M) a.st) n (k + 1) := by
        simp only [Ex.eval, hor, hp.2, hw]
      rw [hev]
      refine ⟨hp.1.upd (i := 7) ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by omega⟩ (by omega) (by omega), ?_⟩
      simp [RMState.setReg]

theorem RT.fixS {R S : ℕ} {α : Type} {B : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}
    {Q' : ℕ → ℕ → α × RMState R S → RMState R S → Prop}
    (h : RT (α := α × RMState R S) B (fun W M p s => P W M p.1 s ∧ s = p.2) Q')
    (hQ : ∀ W M a s0 s', P W M a s0 → Q' W M (a, s0) s' → Q W M a s') : RT B P Q := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun W M a s hs hp => ?_⟩
  obtain ⟨s', hq', he⟩ := hc W M (a, s) s hs ⟨hp, rfl⟩
  exact ⟨s', hQ W M a s s' hp hq', he⟩

theorem lkH_of_rep {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s)
    (X : Prop) (hX : X) : LkH n W (s.reg, Z) X := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hb : ∀ i : ℕ, i < Rn n → i ≠ 6 → i ≠ 24 → ¬ (40 ≤ i ∧ i < 52) → s.reg (rg n i) ≤ Z :=
    fun i hi hWd hPos hScratch => h.good.hb _ (smallReg_rg hi hWd hPos hScratch)
  exact ⟨h.good.hc, h.good.hZ, by show 0 < s.reg (rQ n); rw [h.rq]; exact h.hq0,
    hb 0 (by omega) (by omega) (by omega) (by omega), hb 7 (by omega) (by omega) (by omega) (by omega),
    hb 5 (by omega) (by omega) (by omega) (by omega), hb 4 (by omega) (by omega) (by omega) (by omega),
    h.hz1, h.hz2, by show 2 ^ s.reg (rQ n) ≤ Z; rw [h.rq]; exact h.hz3, h.good.hW, hX⟩

/-- The state after the lookup. -/
def LK (n B W M : ℕ) (a : Gh n) (s : RMState (Rn n) n) : Prop :=
  HV n B W M a s ∧
  ((codeAct (n + 1) a.e a.st.s (fun h => vw (B * M) (a.st.lp (B * M) (a.st.f h))) = none ∧
      s.reg (rDef n) = 0) ∨
   (∃ s' mv, codeAct (n + 1) a.e a.st.s (fun h => vw (B * M) (a.st.lp (B * M) (a.st.f h))) =
      some (s', mv) ∧ s.reg (rDef n) = 1 ∧ s.reg (rDst n) = s' ∧
      ∀ h : Fin (n + 1), s.reg (rMv n h.val) = (mv h).val))

theorem lookupStep (B : ℕ) :
    RT (S := n) B
      (fun W M a s => HV n B W M a s ∧
        s.reg (rV n) = viewIdx (fun h : Fin (n + 1) => vw (B * M) (a.st.lp (B * M) (a.st.f h))))
      (fun W M a s => LK n B W M a s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hc := lookup_chain n B (S := n) (γ := Gh n × RMState (Rn n) n)
    (fun p => (p.2.reg, p.1.Z))
    (fun W M p sl => sl = p.2.slot ∧ HV n B W M p.1 p.2 ∧
      p.2.reg (rV n) = viewIdx (fun h : Fin (n + 1) => vw (B * M) (p.1.st.lp (B * M) (p.1.st.f h))))
  refine RT.fixS (RT.mono hc ?_ (fun _ _ _ _ _ hq => hq)) ?_
  · rintro W M ⟨a, s0⟩ s hs ⟨hp, rfl⟩
    exact ⟨rfl, lkH_of_rep hp.1.1.1 _ ⟨rfl, hp⟩⟩
  · intro W M a s0 s' hp hq
    obtain ⟨hreg, hlk⟩ := hq
    obtain ⟨hsl, -⟩ := hlk.hX
    obtain ⟨⟨hrep, hvl⟩, hvw⟩ := hp.1
    have hbd : Bd n a.Z s0.reg := ⟨hrep.good.hc, hrep.good.hb⟩
    have hp2 : 2 ^ s0.reg (rQ n) ≤ a.Z := by
      rw [show s0.reg (rQ n) = codeQ a.e from hrep.rq]; exact hrep.hz3
    have hbd' := lkF_bd (s0.reg, a.Z) hrep.good.hZ hbd hp2
    have hfr : ∀ i, i < Rn n → (i ≤ 6 ∨ (80 ≤ i ∧ (i - 80) % 8 = 1) ∨
        (80 ≤ i ∧ (i - 80) % 8 = 2) ∨ (80 ≤ i ∧ (i - 80) % 8 = 3) ∨ i = 29) →
        s'.reg (rg n i) = s0.reg (rg n i) := by
      intro i hi h
      rw [hreg]
      exact lkF_frame (s0.reg, a.Z) hi (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    have hgood : Good n W a.Z s'.reg := by
      rw [hreg]
      refine ⟨hbd'.1, hrep.good.hZ, hrep.good.hW, hbd'.2, ?_⟩
      have := hfr 29 (by omega) (by omega)
      rw [hreg] at this
      rw [this]; exact hrep.good.hf
    have hrep' : Rep n W a.Z a.e (B * M) a.st s' :=
      hrep.frame s' hsl (fun i hi h => hfr i hi (by omega)) hgood
    refine ⟨⟨⟨hrep', fun j => ?_⟩, fun h => ?_⟩, ?_⟩
    · have hj := j.isLt
      rw [hfr (80 + 8 * j.val + 3) (by omega) (by omega)]; exact hvl j
    · have hj := h.isLt
      rw [hfr (80 + 8 * h.val + 2) (by omega) (by omega)]; exact hvw h
    · have := lkF_spec (s0.reg, a.Z) a.e a.st.s
        (fun h : Fin (n + 1) => vw (B * M) (a.st.lp (B * M) (a.st.f h)))
        hrep.re0 hrep.rq hrep.rs hp.2 hrep.hq0
      rw [hreg]
      exact this

end Agafonov.Holzer.Alg
