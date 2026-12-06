module
public import Agafonov.Holzer.UnaryAlgStepA
public import Agafonov.Holzer.UnaryAlgIter
@[expose] public section

/-!
# Frame bookkeeping and primitive commands for the slot passes (Theorem 17, register layer)

`FrameT n W Z T J s0 s` says that `s` is a `Good` state that agrees with `s0` on every register
whose index is not in `T` and on every slot not in `J`.  The primitive commands of the
register machine (`popLow`, `pushTop1`, `dec`, `inc`) are wrapped as `RT` programs.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

local notation "upd" => Function.update

variable {n : ℕ}

theorem rn_lt (n : ℕ) {i : ℕ} (h : i < 80) : i < Rn n := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  omega

/-- `s` is good and differs from `s0` only on the registers with index in `T` and the slots in
`J`. -/
structure FrameT (n W Z : ℕ) (T : ℕ → Prop) (J : Fin n → Prop) (s0 s : RMState (Rn n) n) :
    Prop where
  good : Good n W Z s.reg
  reg : ∀ i, i < Rn n → ¬ T i → s.reg (rg n i) = s0.reg (rg n i)
  slot : ∀ j, ¬ J j → s.slot j = s0.slot j

theorem FrameT.refl {W Z : ℕ} {T : ℕ → Prop} {J : Fin n → Prop} {s0 : RMState (Rn n) n}
    (h : Good n W Z s0.reg) : FrameT n W Z T J s0 s0 :=
  ⟨h, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem FrameT.mono {W Z : ℕ} {T T' : ℕ → Prop} {J J' : Fin n → Prop}
    {s0 s : RMState (Rn n) n} (h : FrameT n W Z T J s0 s) (hT : ∀ i, T i → T' i)
    (hJ : ∀ j, J j → J' j) : FrameT n W Z T' J' s0 s :=
  ⟨h.good, fun i hi hn => h.reg i hi (fun ht => hn (hT i ht)),
    fun j hn => h.slot j (fun hj => hn (hJ j hj))⟩

theorem FrameT.setReg {W Z : ℕ} {T : ℕ → Prop} {J : Fin n → Prop} {s0 s : RMState (Rn n) n}
    (h : FrameT n W Z T J s0 s) {i : ℕ} (hi : i < Rn n) (h24 : 24 ≤ i) (h29 : i ≠ 29)
    (hT : T i) {v : ℕ} (hv : v ≤ Z) : FrameT n W Z T J s0 (s.setReg (rg n i) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  refine ⟨?_, fun k hk hn => ?_, fun j hj => h.slot j hj⟩
  · exact h.good.upd (plain_ge (by omega) h24) (fun hh => h29 (rg_inj (by omega) (by omega) hh)) hv
  · have hki : k ≠ i := fun e => hn (e ▸ hT)
    simp only [RMState.setReg]
    rw [Function.update_of_ne (rg_ne hk hi hki)]
    exact h.reg k hk hn

theorem FrameT.setPos {W Z : ℕ} {T : ℕ → Prop} {J : Fin n → Prop} {s0 s : RMState (Rn n) n}
    (h : FrameT n W Z T J s0 s) (hT : T 24) (v : ℕ) :
    FrameT n W Z T J s0 (s.setReg (rPos n) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  refine ⟨h.good.updPos v, fun k hk hn => ?_, fun j hj => h.slot j hj⟩
  have hki : k ≠ 24 := fun e => hn (e ▸ hT)
  simp only [RMState.setReg]
  rw [Function.update_of_ne (rg_ne hk (by omega) hki)]
  exact h.reg k hk hn

theorem FrameT.setLr {W Z : ℕ} {T : ℕ → Prop} {J : Fin n → Prop} {s0 s : RMState (Rn n) n}
    (h : FrameT n W Z T J s0 s) (i : Fin 12) (hT : T (40 + i.val)) (v : ℕ) :
    FrameT n W Z T J s0 (s.setReg (Lr n i) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hi := i.isLt
  refine ⟨h.good.updL i v, fun k hk hn => ?_, fun j hj => h.slot j hj⟩
  have hki : k ≠ 40 + i.val := fun e => hn (e ▸ hT)
  simp only [RMState.setReg, Lr_def]
  rw [Function.update_of_ne (rg_ne hk (by omega) hki)]
  exact h.reg k hk hn

theorem FrameT.setSlot {W Z : ℕ} {T : ℕ → Prop} {J : Fin n → Prop} {s0 s : RMState (Rn n) n}
    (h : FrameT n W Z T J s0 s) {j : Fin n} (hJ : J j) (v : ℕ) :
    FrameT n W Z T J s0 (s.setSlot j v) := by
  refine ⟨h.good, fun k hk hn => h.reg k hk hn, fun j' hj' => ?_⟩
  have hne : j' ≠ j := fun e => hj' (e ▸ hJ)
  simp only [RMState.setSlot]
  rw [Function.update_of_ne hne]
  exact h.slot j' hj'

namespace RT

variable {S R : ℕ} {α : Type} {B : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}

/-- Pop the lowest digit of slot `j` into register `r`. -/
theorem popLowDigit (j : Fin S) (r : Fin R)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → s.slot j % B ≤ W)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s →
      Q W M a ((s.setSlot j (s.slot j / B)).setReg r (s.slot j % B))) :
    RT B P Q :=
  RT.ofFun (.popLow j r) (fun _ _ _ s => (s.setSlot j (s.slot j / B)).setReg r (s.slot j % B))
    (fun W M a s hs hp => RMExec.popLow (hP W M a s hs hp)) hQ

/-- Add `M` (a digit one at the top) to slot `j`. -/
theorem pushTopOne (j : Fin S)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → s.slot j + M ≤ B * M)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setSlot j (s.slot j + M))) :
    RT B P Q :=
  RT.ofFun (.pushTop1 j) (fun _ M _ s => s.setSlot j (s.slot j + M))
    (fun W M a s hs hp => RMExec.pushTop1 (hP W M a s hs hp)) hQ

/-- Decrement a register. -/
theorem decrementRegister (r : Fin R)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setReg r (s.reg r - 1))) :
    RT B P Q :=
  RT.ofFun (.dec r) (fun _ _ _ s => s.setReg r (s.reg r - 1))
    (fun _ _ _ s _ _ => RMExec.dec r s) hQ

/-- Increment a register. -/
theorem incrementRegister (r : Fin R)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → s.reg r < W)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setReg r (s.reg r + 1))) :
    RT B P Q :=
  RT.ofFun (.inc r) (fun _ _ _ s => s.setReg r (s.reg r + 1))
    (fun W M a s hs hp => RMExec.inc (hP W M a s hs hp)) hQ

end RT

end Agafonov.Holzer.Alg
