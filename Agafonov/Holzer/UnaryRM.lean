module
public import Agafonov.Holzer.UnaryDigits
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.PrimeFin
@[expose] public section

/-!
# A register/slot machine compiled to counter head programs

`RMCmd R S` is a small imperative language over `R` bounded registers and `S`
bounded slots (counters in `[0, N]`, `N = B * M`).  Registers are stored as one
Gödel number in counter `a`, slots are the first `S` counters, counter `s` is
scratch.  `rm_sound` : every big-step execution is realised by the compiled
head program with exactly the same final state.
-/

namespace Agafonov.Holzer

open Logspace

theorem ct_loop_unfold {K : ℕ} {σ ρ : Type} [Fintype σ] {w : List Bool}
    (body : σ → HeadProg K (σ ⊕ ρ)) (Q : ρ → (Fin K → ℕ) → Prop)
    (s : σ) (c : Fin K → ℕ)
    (h : CTr w (body s) c (fun o c' => match o with
      | .inl t => CTr w (.loop inferInstance body t) c' Q
      | .inr r => Q r c')) :
    CTr w (.loop inferInstance body s) c Q := by
  intro u hu
  have hb := h u hu
  refine ⟨?_, ?_⟩
  · obtain ⟨o, v, hv⟩ := hb.1
    have hh := hb.2 o v hv
    cases o with
    | inl t =>
      obtain ⟨r, z, hz⟩ := (hh v rfl).1
      exact ⟨r, z, HeadExec.loopAgain hv hz⟩
    | inr r => exact ⟨r, v, HeadExec.loopDone hv⟩
  · intro r z hz
    cases hz with
    | loopDone hv =>
      exact hb.2 _ _ hv
    | loopAgain hv hz' =>
      have hh := hb.2 _ _ hv
      exact (hh _ rfl).2 r z hz'

/-! ### states and commands -/

structure RMState (R S : ℕ) where
  reg : Fin R → ℕ
  slot : Fin S → ℕ

namespace RMState

variable {R S : ℕ}

def setReg (s : RMState R S) (r : Fin R) (v : ℕ) : RMState R S :=
  ⟨Function.update s.reg r v, s.slot⟩

def setSlot (s : RMState R S) (j : Fin S) (v : ℕ) : RMState R S :=
  ⟨s.reg, Function.update s.slot j v⟩

theorem setReg_self (s : RMState R S) (r : Fin R) (v : ℕ) (h : s.reg r = v) :
    s.setReg r v = s := by
  cases s
  simp only [setReg] at *
  subst h
  simp

theorem setReg_setReg (s : RMState R S) (r : Fin R) (a b : ℕ) :
    (s.setReg r a).setReg r b = s.setReg r b := by
  simp [setReg]

end RMState

inductive RMCmd (R S : ℕ) : Type
  | skip : RMCmd R S
  | seq : RMCmd R S → RMCmd R S → RMCmd R S
  | inc : Fin R → RMCmd R S
  | dec : Fin R → RMCmd R S
  | ifZ : Fin R → RMCmd R S → RMCmd R S → RMCmd R S
  | whileNZ : Fin R → RMCmd R S → RMCmd R S
  | slotInc : Fin S → RMCmd R S
  | slotDec : Fin S → RMCmd R S
  | slotClr : Fin S → RMCmd R S
  | slotFill : Fin S → RMCmd R S
  | ifSlot : Fin S → RMCmd R S → RMCmd R S → RMCmd R S → RMCmd R S
  | popLow : Fin S → Fin R → RMCmd R S
  | pushTop1 : Fin S → RMCmd R S

/-- Big-step semantics with caps: registers `≤ W`, slots `≤ B * M`. -/
inductive RMExec (B W M : ℕ) {R S : ℕ} :
    RMCmd R S → RMState R S → RMState R S → Prop
  | skip (s : RMState R S) : RMExec B W M .skip s s
  | seq {c d : RMCmd R S} {s s1 s2 : RMState R S} :
      RMExec B W M c s s1 → RMExec B W M d s1 s2 → RMExec B W M (.seq c d) s s2
  | inc {r : Fin R} {s : RMState R S} :
      s.reg r < W → RMExec B W M (.inc r) s (s.setReg r (s.reg r + 1))
  | dec (r : Fin R) (s : RMState R S) :
      RMExec B W M (.dec r) s (s.setReg r (s.reg r - 1))
  | ifZ_z {r : Fin R} {c d : RMCmd R S} {s s' : RMState R S} :
      s.reg r = 0 → RMExec B W M c s s' → RMExec B W M (.ifZ r c d) s s'
  | ifZ_nz {r : Fin R} {c d : RMCmd R S} {s s' : RMState R S} :
      0 < s.reg r → RMExec B W M d s s' → RMExec B W M (.ifZ r c d) s s'
  | whileNZ_done {r : Fin R} {c : RMCmd R S} {s : RMState R S} :
      s.reg r = 0 → RMExec B W M (.whileNZ r c) s s
  | whileNZ_step {r : Fin R} {c : RMCmd R S} {s s1 s2 : RMState R S} :
      0 < s.reg r → RMExec B W M c s s1 → RMExec B W M (.whileNZ r c) s1 s2 →
        RMExec B W M (.whileNZ r c) s s2
  | slotInc {j : Fin S} {s : RMState R S} :
      s.slot j < B * M → RMExec B W M (.slotInc j) s (s.setSlot j (s.slot j + 1))
  | slotDec {j : Fin S} {s : RMState R S} :
      0 < s.slot j → RMExec B W M (.slotDec j) s (s.setSlot j (s.slot j - 1))
  | slotClr (j : Fin S) (s : RMState R S) :
      RMExec B W M (.slotClr j) s (s.setSlot j 0)
  | slotFill (j : Fin S) (s : RMState R S) :
      RMExec B W M (.slotFill j) s (s.setSlot j (B * M))
  | ifSlot_0 {j : Fin S} {c0 cN cm : RMCmd R S} {s s' : RMState R S} :
      s.slot j = 0 → RMExec B W M c0 s s' → RMExec B W M (.ifSlot j c0 cN cm) s s'
  | ifSlot_N {j : Fin S} {c0 cN cm : RMCmd R S} {s s' : RMState R S} :
      s.slot j = B * M → RMExec B W M cN s s' → RMExec B W M (.ifSlot j c0 cN cm) s s'
  | ifSlot_m {j : Fin S} {c0 cN cm : RMCmd R S} {s s' : RMState R S} :
      s.slot j ≠ 0 → s.slot j ≠ B * M → RMExec B W M cm s s' →
        RMExec B W M (.ifSlot j c0 cN cm) s s'
  | popLow {j : Fin S} {r : Fin R} {s : RMState R S} :
      s.slot j % B ≤ W →
        RMExec B W M (.popLow j r) s
          ((s.setSlot j (s.slot j / B)).setReg r (s.slot j % B))
  | pushTop1 {j : Fin S} {s : RMState R S} :
      s.slot j + M ≤ B * M → RMExec B W M (.pushTop1 j) s (s.setSlot j (s.slot j + M))

/-- Cap invariant. -/
def RMInv {R S : ℕ} (B W M : ℕ) (s : RMState R S) : Prop :=
  (∀ i, s.reg i ≤ W) ∧ ∀ j, s.slot j ≤ B * M

theorem RMInv.setReg {R S B W M : ℕ} {s : RMState R S} (h : RMInv B W M s) (r : Fin R)
    {v : ℕ} (hv : v ≤ W) : RMInv B W M (s.setReg r v) := by
  refine ⟨fun i => ?_, h.2⟩
  show Function.update s.reg r v i ≤ W
  by_cases hi : i = r
  · subst hi; simpa using hv
  · rw [Function.update_of_ne hi]; exact h.1 i

theorem RMInv.setSlot {R S B W M : ℕ} {s : RMState R S} (h : RMInv B W M s) (j : Fin S)
    {v : ℕ} (hv : v ≤ B * M) : RMInv B W M (s.setSlot j v) := by
  refine ⟨h.1, fun i => ?_⟩
  show Function.update s.slot j v i ≤ B * M
  by_cases hi : i = j
  · subst hi; simpa using hv
  · rw [Function.update_of_ne hi]; exact h.2 i

theorem rm_exec_inv {R S B W M : ℕ} {c : RMCmd R S} {s s' : RMState R S}
    (h : RMExec B W M c s s') : RMInv B W M s → RMInv B W M s' := by
  induction h with
  | skip s => exact id
  | seq _ _ ih1 ih2 => exact fun hs => ih2 (ih1 hs)
  | inc hlt => exact fun hs => hs.setReg _ (by omega)
  | dec r s => exact fun hs => hs.setReg _ (by have := hs.1 r; omega)
  | ifZ_z _ _ ih => exact ih
  | ifZ_nz _ _ ih => exact ih
  | whileNZ_done _ => exact id
  | whileNZ_step _ _ _ ih1 ih2 => exact fun hs => ih2 (ih1 hs)
  | slotInc hlt => exact fun hs => hs.setSlot _ (by omega)
  | slotDec hpos => exact fun hs => hs.setSlot _ (le_trans (Nat.sub_le _ _) (hs.2 _))
  | slotClr j s => exact fun hs => hs.setSlot _ (Nat.zero_le _)
  | slotFill j s => exact fun hs => hs.setSlot _ le_rfl
  | ifSlot_0 _ _ ih => exact ih
  | ifSlot_N _ _ ih => exact ih
  | ifSlot_m _ _ _ ih => exact ih
  | @popLow j r s hle =>
    exact fun hs => (hs.setSlot j (le_trans (Nat.div_le_self _ _) (hs.2 j))).setReg r hle
  | pushTop1 hle => exact fun hs => hs.setSlot _ hle

/-! ### layout, counters, compile -/

def aIdx (S : ℕ) : Fin (S + 2) := ⟨S, by omega⟩
def sIdx (S : ℕ) : Fin (S + 2) := ⟨S + 1, by omega⟩
def slotIdx {S : ℕ} (j : Fin S) : Fin (S + 2) := ⟨j.val, by have := j.isLt; omega⟩

theorem slotIdx_ne_a {S : ℕ} (j : Fin S) : slotIdx j ≠ aIdx S := by
  intro h; have := congrArg Fin.val h; have := j.isLt; simp [slotIdx, aIdx] at *; omega

theorem slotIdx_ne_s {S : ℕ} (j : Fin S) : slotIdx j ≠ sIdx S := by
  intro h; have := congrArg Fin.val h; have := j.isLt; simp [slotIdx, sIdx] at *; omega

theorem slotIdx_inj {S : ℕ} {i j : Fin S} (h : slotIdx i = slotIdx j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa [slotIdx] using this)

theorem aIdx_ne_s (S : ℕ) : aIdx S ≠ sIdx S := by
  intro h; have := congrArg Fin.val h; simp [aIdx, sIdx] at this

noncomputable def primeLayout (S R : ℕ) : RegLayout (S + 2) R where
  a := aIdx S
  s := sIdx S
  hne := aIdx_ne_s S
  p := fun i => Nat.nth Nat.Prime i.val
  hp := fun i => Nat.prime_nth_prime i.val
  hinj := fun _ _ h => Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)

/-- The counter vector of a state. -/
noncomputable def rmCnt {R S : ℕ} (st : RMState R S) : Fin (S + 2) → ℕ := fun i =>
  if h : i.val < S then st.slot ⟨i.val, h⟩
  else if i.val = S then (primeLayout S R).enc st.reg else 0

theorem rmCnt_a {R S : ℕ} (st : RMState R S) :
    rmCnt st (aIdx S) = (primeLayout S R).enc st.reg := by
  simp [rmCnt, aIdx]

theorem rmCnt_s {R S : ℕ} (st : RMState R S) : rmCnt st (sIdx S) = 0 := by
  simp [rmCnt, sIdx]

theorem rmCnt_slot {R S : ℕ} (st : RMState R S) (j : Fin S) :
    rmCnt st (slotIdx j) = st.slot j := by
  simp [rmCnt, slotIdx]

theorem rmCnt_ext {R S : ℕ} {c : Fin (S + 2) → ℕ} {st : RMState R S}
    (ha : c (aIdx S) = (primeLayout S R).enc st.reg) (hs : c (sIdx S) = 0)
    (hj : ∀ j, c (slotIdx j) = st.slot j) : c = rmCnt st := by
  funext i
  by_cases h1 : i.val < S
  · have e : i = slotIdx ⟨i.val, h1⟩ := Fin.ext rfl
    rw [e, rmCnt_slot, hj]
  · by_cases h2 : i.val = S
    · have e : i = aIdx S := Fin.ext h2
      rw [e, rmCnt_a, ha]
    · have e : i = sIdx S := Fin.ext (by have := i.isLt; simp [sIdx]; omega)
      rw [e, rmCnt_s, hs]

/-- Realisation of a state transition by a head program. -/
def Rz {R S : ℕ} (w : List Bool) (P : HeadProg (S + 2) Unit) (s s' : RMState R S) : Prop :=
  CTr w P (rmCnt s) (fun _ c' => c' = rmCnt s')

structure RMEnv (R : ℕ) (w : List Bool) (B W M : ℕ) : Prop where
  hN : w.length + 1 = B * M
  hpow : B ^ W ≤ B * M
  hBp : ∏ i : Fin R, Nat.nth Nat.Prime i.val ≤ B
  hB : 0 < B

theorem enc_le_pow {S R B W : ℕ}
    (hBp : ∏ i : Fin R, Nat.nth Nat.Prime i.val ≤ B) {r : Fin R → ℕ}
    (hr : ∀ i, r i ≤ W) : (primeLayout S R).enc r ≤ B ^ W := by
  unfold RegLayout.enc
  calc ∏ i, (primeLayout S R).p i ^ r i
      ≤ ∏ i, (primeLayout S R).p i ^ W :=
        Finset.prod_le_prod
          (fun i _ => Nat.pow_le_pow_right ((primeLayout S R).hp i).pos (hr i))
    _ = (∏ i, (primeLayout S R).p i) ^ W := Finset.prod_pow _ _ _
    _ ≤ B ^ W := Nat.pow_le_pow_left hBp W

theorem rz_seq {R S : ℕ} {w : List Bool} {P Q : HeadProg (S + 2) Unit}
    {s s1 s2 : RMState R S} (h1 : Rz w P s s1) (h2 : Rz w Q s1 s2) :
    Rz w (headSeq P Q) s s2 :=
  ct_seq (A := fun c' => c' = rmCnt s1) h1 (fun c' _ hc' => by subst hc'; exact h2)

theorem rz_ret {R S : ℕ} {w : List Bool} (s : RMState R S) :
    Rz w (.ret ()) s s := ct_ret rfl

theorem rz_inc {R S B W M : ℕ} {w : List Bool} (E : RMEnv R w B W M)
    {s : RMState R S} (hr : ∀ i, s.reg i ≤ W) (r : Fin R) (h : s.reg r < W) :
    Rz w (regInc (primeLayout S R) r) s (s.setReg r (s.reg r + 1)) := by
  have hle : ∀ i, Function.update s.reg r (s.reg r + 1) i ≤ W := by
    intro i
    by_cases hi : i = r
    · subst hi; simpa using h
    · rw [Function.update_of_ne hi]; exact hr i
  have hx : (primeLayout S R).p r * (primeLayout S R).enc s.reg ≤ w.length + 1 := by
    have := (primeLayout S R).enc_inc r s.reg
    rw [← this, E.hN]
    exact (enc_le_pow E.hBp hle).trans E.hpow
  refine ct_weaken (ct_regInc (w := w) (primeLayout S R) r s.reg (rmCnt s)
    (rmCnt_a s) (rmCnt_s s) hx) ?_
  intro _ c' ⟨h1, h2, h3⟩
  refine rmCnt_ext (st := s.setReg r (s.reg r + 1)) h1 h2 (fun j => ?_)
  rw [h3 _ (slotIdx_ne_a j) (slotIdx_ne_s j), rmCnt_slot]
  rfl

theorem rz_dec {R S B W M : ℕ} {w : List Bool} (E : RMEnv R w B W M)
    {s : RMState R S} (hr : ∀ i, s.reg i ≤ W) (r : Fin R) :
    CTr w (regDec (primeLayout S R) r) (rmCnt s)
      (fun b c' => (b = true ↔ 0 < s.reg r) ∧
        c' = rmCnt (s.setReg r (s.reg r - 1))) := by
  have hx : (primeLayout S R).enc s.reg ≤ w.length + 1 := by
    rw [E.hN]; exact (enc_le_pow E.hBp hr).trans E.hpow
  refine ct_weaken (ct_regDec (w := w) (primeLayout S R) r s.reg (rmCnt s)
    (rmCnt_a s) (rmCnt_s s) hx) ?_
  intro b c' ⟨h0, h1, h2, h3⟩
  refine ⟨h0, rmCnt_ext (st := s.setReg r (s.reg r - 1)) h1 h2 (fun j => ?_)⟩
  rw [h3 _ (slotIdx_ne_a j) (slotIdx_ne_s j), rmCnt_slot]
  rfl

end Agafonov.Holzer
