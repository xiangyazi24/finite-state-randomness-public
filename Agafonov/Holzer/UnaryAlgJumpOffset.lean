module
public import Agafonov.Holzer.UnaryAlgJumpResidue
@[expose] public section

/-!
# Computing the new anchor offset (Holzer, Theorem 17)

The jumped head stops one state-count margin from its approached marker, plus
the remainder of its old distance after subtracting that margin.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- Entry file and full positions used to characterize the new anchor offset. -/
structure JumpOffsetInput (n : ℕ) where
  entry : RMState (Rn n) n
  Z : ℕ
  count : ℕ
  coordinate : ℕ

/-- The marker distance of the chosen coordinate for this register pass. -/
def JumpOffsetInput.distance (a : JumpOffsetInput n) (N : ℕ) (reverse : Bool) : ℕ :=
  if reverse then N - a.coordinate else a.coordinate

/-- The residue inputs and bounded margin of the anchor update. -/
structure JumpOffsetPre (N : ℕ) (virtual reverse : Bool) (a : JumpOffsetInput n) : Prop where
  count : a.entry.reg (rQ n) = a.count
  divisor : 0 < a.entry.reg (rDv n)
  magnitude : a.entry.reg (rDv n) ≤ a.count
  scale : 2 * (a.count + 1) ≤ a.Z
  coordinate : a.coordinate ≤ N
  virtual_input : virtual = true → a.entry.reg (rE n) = a.coordinate
  slot_input : virtual = false → a.entry.reg (rJumpSlotMod n) = a.coordinate % a.entry.reg (rDv n)
  end_input : a.entry.reg (rJumpEndMod n) = N % a.entry.reg (rDv n)
  far : a.count + 1 ≤ a.distance N reverse

/-- Only the remainder and new anchor-offset registers change. -/
def JumpOffsetWrites (i : ℕ) : Prop := i = 69 ∨ i = 70

private def jumpCoordinateExpr (n : ℕ) (virtual : Bool) : Ex (Rn n) :=
  if virtual then .mod (.reg (rE n)) (.reg (rDv n)) else .reg (rJumpSlotMod n)

private def jumpDistanceExpr (n : ℕ) (virtual reverse : Bool) : Ex (Rn n) :=
  if reverse then .mod
    (.sub (.add (.reg (rJumpEndMod n)) (.reg (rDv n))) (jumpCoordinateExpr n virtual))
    (.reg (rDv n))
  else jumpCoordinateExpr n virtual

private def jumpRemainderExpr (n : ℕ) (virtual reverse : Bool) : Ex (Rn n) :=
  .mod (.sub (.add (jumpDistanceExpr n virtual reverse) (.reg (rDv n)))
    (.mod (.add (.reg (rQ n)) (.const 1)) (.reg (rDv n)))) (.reg (rDv n))

private theorem jumpRemainderValue {N : ℕ} {a : JumpOffsetInput n} {virtual reverse : Bool}
    (ha : JumpOffsetPre N virtual reverse a) :
    (jumpRemainderExpr n virtual reverse).eval a.entry.reg =
      (a.distance N reverse - (a.count + 1)) % a.entry.reg (rDv n) := by
  let D := a.entry.reg (rDv n)
  have hcoord : (jumpCoordinateExpr n virtual).eval a.entry.reg = a.coordinate % D := by
    cases virtual
    · exact ha.slot_input rfl
    · simp only [jumpCoordinateExpr, ite_true, Ex.eval]
      rw [ha.virtual_input rfl]
  have hdist : (jumpDistanceExpr n virtual reverse).eval a.entry.reg = a.distance N reverse % D := by
    cases reverse
    · exact hcoord
    · simp only [jumpDistanceExpr, ite_true, Ex.eval]
      rw [hcoord, ha.end_input]
      exact jumpSubMod_eq ha.divisor ha.coordinate
  simp only [jumpRemainderExpr, Ex.eval, ha.count]
  rw [hdist]
  exact jumpSubMod_eq ha.divisor ha.far

private theorem jumpRemainderReads (virtual reverse : Bool) {r : Fin (Rn n)}
    (hr : r ∈ (jumpRemainderExpr n virtual reverse).regs) :
    r = rDv n ∨ r = rE n ∨ r = rQ n ∨ r = rJumpSlotMod n ∨ r = rJumpEndMod n := by
  cases virtual <;> cases reverse <;>
    simp [jumpRemainderExpr, jumpDistanceExpr, jumpCoordinateExpr, Ex.regs] at hr <;> tauto

private theorem jumpRemainderSyntax (virtual reverse : Bool) {Z : ℕ} (hZ : 1 ≤ Z)
    (ρ : Fin (Rn n) → ℕ) (hd : 0 < ρ (rDv n)) :
    let e := jumpRemainderExpr n virtual reverse
    e.dep ≤ 12 ∧ e.po ≤ 6 ∧ e.cle Z ∧ e.dpos ρ := by
  cases virtual <;> cases reverse <;>
    simp [jumpRemainderExpr, jumpDistanceExpr, jumpCoordinateExpr, Ex.dep, Ex.po, Ex.cle, Ex.dpos,
      Ex.eval, hZ, hd]

/-- Assemble the reduced marker distance and the new anchor offset from small registers. -/
theorem jumpOffset (B : ℕ) (virtual reverse : Bool) :
    RT (S := n) B
      (fun W M (a : JumpOffsetInput n) s =>
        s = a.entry ∧ Good n W a.Z s.reg ∧ JumpOffsetPre (B * M) virtual reverse a)
      (fun W M a s => FrameT n W a.Z JumpOffsetWrites (fun _ => False) a.entry s ∧
        s.reg (rJumpRem n) = (a.distance (B * M) reverse - (a.count + 1)) % a.entry.reg (rDv n) ∧
        s.reg (rJumpOffset n) = a.count + 1 +
          (a.distance (B * M) reverse - (a.count + 1)) % a.entry.reg (rDv n)) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  let e := jumpRemainderExpr n virtual reverse
  have hrem : RT (S := n) B
      (fun W M (a : JumpOffsetInput n) s =>
        s = a.entry ∧ Good n W a.Z s.reg ∧ JumpOffsetPre (B * M) virtual reverse a)
      (fun W M a s => Good n W a.Z a.entry.reg ∧ JumpOffsetPre (B * M) virtual reverse a ∧
        s = a.entry.setReg (rJumpRem n) ((a.distance (B * M) reverse - (a.count + 1)) % a.entry.reg (rDv n))) := by
    refine RT.asgG (fun (a : JumpOffsetInput n) => a.Z) (rJumpRem n) e ?_ ?_
      (plain_ge (by omega) (by omega)) ?_ ?_ ?_ ?_
    · intro r hr
      rcases jumpRemainderReads virtual reverse hr with rfl | rfl | rfl | rfl | rfl <;>
        exact envR_plain (by omega) (by omega)
    · cases virtual <;> cases reverse <;>
        simp [e, jumpRemainderExpr, jumpDistanceExpr, jumpCoordinateExpr, Ex.dep]
    · cases virtual <;> cases reverse <;>
        simp [e, jumpRemainderExpr, jumpDistanceExpr, jumpCoordinateExpr, Ex.po]
    · intro r hr
      rcases jumpRemainderReads virtual reverse hr with rfl | rfl | rfl | rfl | rfl <;>
        exact smallReg_rg (by omega) (by omega) (by omega) (by omega)
    · rintro W M a s hs ⟨rfl, hg, hp⟩
      have h1 : 1 ≤ a.Z := by have := hg.hZ; omega
      obtain ⟨_, _, hc, hd⟩ := jumpRemainderSyntax virtual reverse h1 a.entry.reg hp.divisor
      exact ⟨hg, hc, hd⟩
    · rintro W M a s hs ⟨rfl, hg, hp⟩
      refine ⟨hg, hp, ?_⟩
      rw [show e.eval a.entry.reg = _ from jumpRemainderValue hp]
  refine RT.seq hrem ?_
  let addOffset : Ex (Rn n) := .add (.add (.reg (rQ n)) (.const 1)) (.reg (rJumpRem n))
  refine RT.assign (registerEnv n) (rJumpOffset n) addOffset ?_ (by change 4 ≤ 12; decide)
    (plain_ge (n := n) (i := 70) (by omega) (by omega)).1 ?_ ?_
  · intro r hr
    simp [addOffset, Ex.regs] at hr
    rcases hr with rfl | rfl <;> exact envR_plain (by omega) (by omega)
  · intro W M a s hs ⟨hg, hp, hval⟩
    let rem := (a.distance (B * M) reverse - (a.count + 1)) % a.entry.reg (rDv n)
    have hr := (Nat.mod_lt (a.distance (B * M) reverse - (a.count + 1)) hp.divisor).le.trans hp.magnitude
    have hsR : s.reg (rJumpRem n) = rem := by rw [hval, reg_setReg_self]
    have hsQ : s.reg (rQ n) = a.count := by
      rw [hval, reg_setReg_ne (i := 69) (k := 5) (by omega) (by omega) (by decide)]
      exact hp.count
    have hT := (FrameT.refl (T := JumpOffsetWrites) (J := fun _ => False) hg).setReg
      (i := 69) (by omega) (by omega) (by omega) (Or.inl rfl) (hr.trans (by have := hp.scale; omega))
    have hclean : Ex.Clean (registerEnv n) 0 s.reg := by rw [hval]; exact hT.good.hc
    have hZ : a.count + 1 + rem ≤ a.Z := by have := hp.scale; omega
    have hfinal := hZ.trans hg.zle
    refine ⟨hclean, ⟨hs.1 _, (show 1 ≤ a.count + 1 + rem by omega).trans hfinal, ?_⟩,
      hs.1 _, ?_⟩
    · change s.reg (rQ n) + 1 ≤ W
      rw [hsQ]; omega
    · change s.reg (rQ n) + 1 + s.reg (rJumpRem n) ≤ W
      rw [hsQ, hsR]; exact hfinal
  · intro W M a s hs ⟨hg, hp, hval⟩
    let rem := (a.distance (B * M) reverse - (a.count + 1)) % a.entry.reg (rDv n)
    have hr := (Nat.mod_lt (a.distance (B * M) reverse - (a.count + 1)) hp.divisor).le.trans hp.magnitude
    have hsR : s.reg (rJumpRem n) = rem := by rw [hval, reg_setReg_self]
    have hsQ : s.reg (rQ n) = a.count := by
      rw [hval, reg_setReg_ne (i := 69) (k := 5) (by omega) (by omega) (by decide)]
      exact hp.count
    have hev : addOffset.eval s.reg = a.count + 1 + rem := by
      simp only [addOffset, Ex.eval, hsQ, hsR]
    have hT : FrameT n W a.Z JumpOffsetWrites (fun _ => False) a.entry s := by
      rw [hval]
      exact (FrameT.refl (T := JumpOffsetWrites) (J := fun _ => False) hg).setReg
        (i := 69) (by omega) (by omega) (by omega) (Or.inl rfl)
        (hr.trans (by have := hp.scale; omega))
    rw [hev]
    refine ⟨hT.setReg (i := 70) (by omega) (by omega) (by omega) (Or.inr rfl)
      (by have := hp.scale; omega), ?_, ?_⟩
    · rw [reg_setReg_ne (i := 70) (k := 69) (by omega) (by omega) (by decide), hsR]
    · rw [reg_setReg_self]


end Agafonov.Holzer.Alg
