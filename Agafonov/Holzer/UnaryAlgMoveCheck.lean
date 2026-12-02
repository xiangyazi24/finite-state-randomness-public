import Agafonov.Holzer.UnaryAlgStep

/-!
# Move checks in the ordinary step of the unary simulation

The scalar representation remains valid while the program inspects and moves
individual slots. After lookup, the program can test whether all proposed moves
stay on the tape, as required for Holzer's Theorem 17.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim Agafonov.Holzer.Diag

variable {n : ℕ}

/-- The scalar representation used while slot positions are being updated. -/
structure RepC (n W Z e N : ℕ) (st : St n) (s : RMState (Rn n) n) : Prop where
  good : Good n W Z s.reg
  rs : s.reg (rS n) = st.s
  rm : s.reg (rM n) = st.m
  re : s.reg (rE n) = st.e
  ral : s.reg (rAl n) = (if st.α then 1 else 0)
  re0 : s.reg (rE0 n) = e
  rq : s.reg (rQ n) = codeQ e
  rwd : s.reg (rWd n) = W
  rhd : ∀ j : Fin (n + 1), s.reg (rHd n j.val) = (st.f.symm j).val
  hq0 : 0 < codeQ e
  hz1 : 3 ^ (n + 1) ≤ Z
  hz2 : 1 + 2 * (n + 1) ≤ Z
  hz3 : 2 ^ codeQ e ≤ Z
  hz4 : 4 * codeQ e + 4 ≤ Z
  hN : 10 * (codeQ e + 1) ≤ N

/-- A full representation determines the scalar representation. -/
theorem Rep.toC {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : Rep n W Z e N st s) :
    RepC n W Z e N st s :=
  ⟨h.good, h.rs, h.rm, h.re, h.ral, h.re0, h.rq, h.rwd, h.rhd, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN⟩

/-- Correct slot positions and a valid simulation history complete the representation. -/
theorem RepC.toRep {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    (hsl : ∀ j : Fin n, s.slot j = st.xs j) (hI : Inv N (codeTab (n + 1) e) st) :
    Rep n W Z e N st s :=
  ⟨h.good, h.rs, h.rm, h.re, h.ral, h.re0, h.rq, h.rwd, h.rhd, hsl, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4,
    h.hN, hI⟩

/-- Changing a slot preserves the scalar representation. -/
theorem RepC.setSlot {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    (j : Fin n) (v : ℕ) : RepC n W Z e N st (s.setSlot j v) :=
  ⟨h.good, h.rs, h.rm, h.re, h.ral, h.re0, h.rq, h.rwd, h.rhd, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN⟩

/-- A bounded write to a free register preserves the scalar representation. -/
theorem RepC.upd {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    {i : ℕ} (hi : Free n i) {v : ℕ} (hv : v ≤ Z) : RepC n W Z e N st (s.setReg (rg n i) v) := by
  have hf := hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hi
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have key : ∀ k, k < Rn n → k ≠ i → (s.setReg (rg n i) v).reg (rg n k) = s.reg (rg n k) := by
    intro k hk hki
    simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) h2 hki)]
  have hgood : Good n W Z (s.setReg (rg n i) v).reg :=
    h.good.upd hf.plain (fun hh => h5 (by
      have := rg_inj h2 (by omega) hh
      exact this)) hv
  refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN⟩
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

/-- The three scalar registers of the state are overwritten. -/
theorem RepC.scal {W Z e N : ℕ} {st st2 : St n} {s : RMState (Rn n) n}
    (h : RepC n W Z e N st s) (v1 v2 v3 : ℕ) (h1 : v1 ≤ Z) (h2 : v2 ≤ Z) (h3 : v3 ≤ Z)
    (hs : st2.s = v1) (hm : st2.m = v2) (he : st2.e = v3) (hf : st2.f = st.f)
    (ha : st2.α = st.α) :
    RepC n W Z e N st2 (((s.setReg (rS n) v1).setReg (rM n) v2).setReg (rE n) v3) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hne : ∀ i, 5 ≤ i → i < Rn n → rg n i ≠ rS n ∧ rg n i ≠ rM n ∧ rg n i ≠ rE n := by
    intro i hi hi2
    exact ⟨rg_ne (by omega) (by omega) (by omega), rg_ne (by omega) (by omega) (by omega),
      rg_ne (by omega) (by omega) (by omega)⟩
  have hg : Good n W Z (((s.setReg (rS n) v1).setReg (rM n) v2).setReg (rE n) v3).reg := by
    simp only [RMState.setReg]
    refine ((h.good.upd (plain_lt (by omega)) (rg_ne (by omega) (by omega) (by omega)) h1).upd
      (plain_lt (by omega)) (rg_ne (by omega) (by omega) (by omega)) h2).upd
      (plain_lt (by omega)) (rg_ne (by omega) (by omega) (by omega)) h3
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN⟩
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    rw [hs, Function.update_self]
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    rw [hm, Function.update_self]
  · simp only [RMState.setReg, he, Function.update_self]
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    rw [ha]; exact h.ral
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    exact h.re0
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    exact h.rq
  · obtain ⟨hs, hm, he⟩ := hne 6 (by omega) (by omega)
    simp only [RMState.setReg, Function.update_of_ne hs, Function.update_of_ne hm,
      Function.update_of_ne he]
    exact h.rwd
  · intro j
    have hj := j.isLt
    simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    rw [hf]; exact h.rhd j

/-! ### the stage after the lookup -/

/-- A bounded write outside the view arrays preserves the recorded views. -/
theorem HV.updG {B W M : ℕ} {a : Gh n} {s : RMState (Rn n) n} (h : HV n B W M a s) {i : ℕ}
    (hi : Free n i) (hcol : ¬ (80 ≤ i ∧ ((i - 80) % 8 = 2 ∨ (i - 80) % 8 = 3))) {v : ℕ}
    (hv : v ≤ a.Z) : HV n B W M a (s.setReg (rg n i) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hi2 := hi.2.1
  obtain ⟨⟨hr, hl⟩, hw⟩ := h
  refine ⟨⟨hr.upd hi hv, fun j => ?_⟩, fun j => ?_⟩
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by have := j.isLt; omega) (by omega) (by
      have := j.isLt; omega))]
    exact hl j
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by have := j.isLt; omega) (by omega) (by
      have := j.isLt; omega))]
    exact hw j

/-- The ghost of the ordinary step: the ghost block, the moves and the destination state. -/
abbrev Gp (n : ℕ) := Gh n × ((Fin (n + 1) → Fin 3) × ℕ)

/-- Registers after a successful lookup. -/
def Stg (n B W M : ℕ) (p : Gp n) (s : RMState (Rn n) n) : Prop :=
  HV n B W M p.1 s ∧ (∀ h : Fin (n + 1), s.reg (rMv n h.val) = (p.2.1 h).val) ∧
  s.reg (rDef n) = 1 ∧ s.reg (rDst n) = p.2.2 ∧
  codeAct (n + 1) p.1.e p.1.st.s (fun h => vw (B * M) (p.1.st.lp (B * M) (p.1.st.f h))) =
    some (p.2.2, p.2.1)

/-- Registers that may be overwritten without disturbing `Stg`. -/
def SFree (n i : ℕ) : Prop :=
  Free n i ∧ i ≠ 8 ∧ i ≠ 9 ∧
    ¬ (80 ≤ i ∧ ((i - 80) % 8 = 0 ∨ (i - 80) % 8 = 2 ∨ (i - 80) % 8 = 3))

/-- A bounded write outside the lookup registers preserves its result. -/
theorem Stg.upd {B W M : ℕ} {p : Gp n} {s : RMState (Rn n) n} (h : Stg n B W M p s) {i : ℕ}
    (hi : SFree n i) {v : ℕ} (hv : v ≤ p.1.Z) : Stg n B W M p (s.setReg (rg n i) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hi2 := hi.1.2.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.updG hi.1 (by have := hi.2.2.2; omega) hv, fun hh => ?_, ?_, ?_, h5⟩
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by have := hh.isLt; omega) (by omega) (by
      have := hh.isLt; have := hi.2.2.2; omega))]
    exact h2 hh
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by have := hi.2.1; omega))]
    exact h3
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by have := hi.2.2.1; omega))]
    exact h4

/-- Existential ghost variables: the program does not depend on them. -/
theorem RT.exG {R S : ℕ} {α β : Type} {B : ℕ} {P Q : ℕ → ℕ → α × β → RMState R S → Prop}
    (h : RT B P Q) :
    RT B (fun W M a s => ∃ b, P W M (a, b) s) (fun W M a s => ∃ b, Q W M (a, b) s) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun W M a s hs ⟨b, hp⟩ => ?_⟩
  obtain ⟨s', hq, he⟩ := hc W M (a, b) s hs hp
  exact ⟨s', ⟨b, hq⟩, he⟩

/-- The badness of a head: the move leaves the tape. -/
def bv (m v : ℕ) : ℕ := (1 - m) * (1 - v) + (m - 1) * (v - 1)

/-- An individual move contributes at most one to the count of moves leaving the tape. -/
theorem bv_le (m v : ℕ) (hm : m ≤ 2) (hv : v ≤ 2) : bv m v ≤ 1 := by
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  all_goals obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  all_goals simp [bv]

/-- The move contributes zero exactly when it stays within both tape markers. -/
theorem bv_eq_zero (m v : ℕ) (hm : m ≤ 2) (hv : v ≤ 2) :
    bv m v = 0 ↔ ¬ (m = 0 ∧ v = 0) ∧ ¬ (m = 2 ∧ v = 2) := by
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  all_goals obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  all_goals simp [bv]

/-- Sum the first entries of a sequence of move checks. -/
def bsum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bsum f k + f k

/-- The count of failing checks is at most the number of checks. -/
theorem bsum_le (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (k : ℕ) : bsum f k ≤ k := by
  induction k with
  | zero => simp [bsum]
  | succ k ih => have := hf k; simp only [bsum]; omega

/-- The count is zero exactly when every included check contributes zero. -/
theorem bsum_eq_zero (f : ℕ → ℕ) (k : ℕ) : bsum f k = 0 ↔ ∀ i < k, f i = 0 := by
  induction k with
  | zero => simp [bsum]
  | succ k ih =>
    simp only [bsum, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · subst hik; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- The move of head `i`, by index. -/
def mvN (mv : Fin (n + 1) → Fin 3) (i : ℕ) : ℕ := if h : i < n + 1 then (mv ⟨i, h⟩).val else 0

/-- A move retrieved by index still lies in the range of move codes. -/
theorem mvN_le (mv : Fin (n + 1) → Fin 3) (i : ℕ) : mvN mv i ≤ 2 := by
  unfold mvN
  split
  · have := (mv ⟨i, ‹_›⟩).isLt; omega
  · omega

/-- The badness of head `i`. -/
def bvF (N : ℕ) (st : St n) (mv : Fin (n + 1) → Fin 3) (i : ℕ) : ℕ := bv (mvN mv i) (wf N st i)

/-- Each indexed head contributes at most one to the count of illegal moves. -/
theorem bvF_le (N : ℕ) (st : St n) (mv : Fin (n + 1) → Fin 3) (i : ℕ) : bvF N st mv i ≤ 1 :=
  bv_le _ _ (mvN_le mv i) (wf_le N st i)

/-- A free scalar that holds neither lookup flag nor destination can be overwritten. -/
theorem sfree_idx {i : ℕ} (h1 : 7 ≤ i) (h2 : i < 80) (h3 : ¬ (10 ≤ i ∧ i < 24)) (h4 : i ≠ 24)
    (h5 : i ≠ 29) (h6 : ¬ (40 ≤ i ∧ i < 52)) (h7 : i ≠ 8) (h8 : i ≠ 9) : SFree n i := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  exact ⟨⟨h1, by omega, h3, h4, h5, h6, by omega⟩, h7, h8, by omega⟩

#print axioms Rep.toC
#print axioms RepC.toRep
#print axioms RepC.setSlot
#print axioms RepC.upd
#print axioms RepC.scal
#print axioms HV.updG
#print axioms Stg.upd
#print axioms RT.exG
#print axioms bv_le
#print axioms bv_eq_zero
#print axioms bsum_le
#print axioms bsum_eq_zero
#print axioms mvN_le
#print axioms bvF_le
#print axioms sfree_idx

end Agafonov.Holzer.Alg
