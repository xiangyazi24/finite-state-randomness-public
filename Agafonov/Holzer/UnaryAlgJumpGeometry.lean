import Agafonov.Holzer.UnaryAlgJumpSlots

/-!
# Slot contracts from the geometry of a jump (Holzer, Theorem 17)

The winner's geometry supplies the exact numerator for each kind of slot update.
A current slot must still agree with its old position at the point where the
numerator reads it.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim

variable {n : ℕ}

/-- The simulated table, old state, and winning head. -/
structure JumpGeometry (n : ℕ) where
  tab : Tab (n + 1)
  old : St n
  head : Fin (n + 1)
  Z : ℕ

/-- The signed movement of a head through one orbit period. -/
noncomputable def JumpGeometry.drift (a : JumpGeometry n) (h : Fin (n + 1)) : ℤ :=
  hdr a.tab a.old.s h

/-- The approached side of the winner. -/
noncomputable def JumpGeometry.side (a : JumpGeometry n) : Bool := decide (0 < a.drift a.head)

/-- The magnitude of the winner drift. -/
noncomputable def JumpGeometry.magnitude (a : JumpGeometry n) : ℕ := (a.drift a.head).natAbs

/-- The residual offset of the winning head after the exact jump. -/
noncomputable def JumpGeometry.residue (N : ℕ) (a : JumpGeometry n) : ℕ :=
  hV N a.tab.q (a.drift a.head) (a.old.hp N a.head) % a.magnitude

/-- Facts shared by the affine updates, independent of which slots have already changed. -/
structure JumpGeometryPre (B W M : ℕ) (a : JumpGeometry n) (s : RMState (Rn n) n) : Prop where
  base_bound : B ≤ a.Z
  modulus : M = B ^ (W - 1)
  width : s.reg (rWd n) = W
  old_offset : s.reg (rE n) = a.old.e
  magnitude : s.reg (rJumpMag n) = a.magnitude
  new_offset : s.reg (rJumpOffset n) = a.tab.q + 1 + a.residue (B ^ W)
  drift : ∀ h, (s.reg (rDp n h.val) : ℤ) - s.reg (rDn n h.val) = a.drift h
  divisor : JumpDivisor B s
  winner : IsWin (B ^ W) a.tab a.old a.head
  far : ∀ j, 2 * a.tab.q + 2 < a.old.lp (B ^ W) j ∧ 2 * a.tab.q + 2 < B ^ W - a.old.lp (B ^ W) j
  drift_bound : ∀ h, |a.drift h| ≤ a.tab.q
  old_bound : a.old.e ≤ 3 * (a.tab.q + 1)
  tape_bound : a.old.e ≤ B ^ W
  scale_bound : 5 * (a.tab.q + 1) ^ 2 ≤ a.Z

/-- Ghost data for moving old head `h` to its position at the end of the jump. -/
noncomputable def JumpGeometry.slotInput (B W : ℕ) (a : JumpGeometry n) (h : Fin (n + 1))
    (s : RMState (Rn n) n) : JumpSlotInput n :=
  ⟨⟨s, a.Z, a.tab.q + 1⟩, jNew (B ^ W) a.tab a.old a.head h⟩

private theorem JumpGeometryPre.moveDiff {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) (h : Fin (n + 1)) :
    (jumpPositive s.reg h : ℤ) - jumpNegative s.reg h = a.drift h :=
  jump_normalized.trans (ha.drift h)

private theorem JumpGeometryPre.mag_pos {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) : 0 < a.magnitude :=
  Int.natAbs_pos.mpr ha.winner.1

private theorem JumpGeometryPre.cap {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) (h : Fin (n + 1)) :
    JumpCoeffCap h ⟨s, a.Z, a.tab.q + 1⟩ := by
  have hM : a.magnitude ≤ a.tab.q := by
    have hh := ha.drift_bound a.head
    rw [Int.abs_eq_natAbs] at hh
    exact_mod_cast hh
  have hres := Nat.mod_lt (hV (B ^ W) a.tab.q (a.drift a.head) (a.old.hp (B ^ W) a.head)) ha.mag_pos
  have hdrb := abs_le.mp (ha.drift_bound h)
  have hdiff := ha.drift h
  refine ⟨?_, ?_, ?_, ?_, ?_, ha.scale_bound⟩
  · change s.reg (rJumpMag n) ≤ a.tab.q + 1
    rw [ha.magnitude]
    omega
  · change s.reg (rE n) ≤ 3 * (a.tab.q + 1)
    rw [ha.old_offset]
    exact ha.old_bound
  · change s.reg (rJumpOffset n) ≤ 2 * (a.tab.q + 1)
    rw [ha.new_offset]
    change a.residue (B ^ W) < a.magnitude at hres
    omega
  · change jumpPositive s.reg h ≤ a.tab.q + 1
    unfold jumpPositive
    omega
  · change jumpNegative s.reg h ≤ a.tab.q + 1
    unfold jumpNegative
    omega

private theorem JumpGeometryPre.numerator {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) (h : Fin (n + 1)) :
    (((a.magnitude * jNew (B ^ W) a.tab a.old a.head h : ℕ) : ℤ)) =
      (a.magnitude : ℤ) * a.old.hp (B ^ W) h +
        a.drift h * (jumpApproached a.side (B ^ W) (a.old.hp (B ^ W) a.head) -
          (a.tab.q + 1 + a.residue (B ^ W) : ℕ)) := by
  have hh := ha.far (a.old.f h)
  have hw := ha.far (a.old.f a.head)
  change 2 * a.tab.q + 2 < a.old.hp (B ^ W) h ∧
    2 * a.tab.q + 2 < B ^ W - a.old.hp (B ^ W) h at hh
  change 2 * a.tab.q + 2 < a.old.hp (B ^ W) a.head ∧
    2 * a.tab.q + 2 < B ^ W - a.old.hp (B ^ W) a.head at hw
  have he := jumpApproach (N := B ^ W) (q := a.tab.q) (x := a.old.hp (B ^ W) a.head)
    (r := a.residue (B ^ W)) (d := a.drift a.head) (by omega) (by omega)
  unfold JumpGeometry.side
  rw [he]
  exact jump_target_num ha.winner hh.1 hh.2

private theorem JumpGeometryPre.build {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) (h : Fin (n + 1)) (l : JumpLayout) (j : Fin n)
    (source : Option (Fin n)) (hj : s.slot j = a.old.xs j)
    (hs : ∀ i ∈ source, s.slot i = a.old.xs i)
    (hn : ((a.slotInput B W h s).parts h l).eval (B ^ W) (s.slot j) (source.elim 0 s.slot) =
      (((a.magnitude * jNew (B ^ W) a.tab a.old a.head h : ℕ) : ℤ)))
    (hz : source = none → ((a.slotInput B W h s).parts h l).secondPlus = 0 ∧
      ((a.slotInput B W h s).parts h l).secondMinus = 0) :
    JumpSlotPre B W M h l j source (a.slotInput B W h s) := by
  refine ⟨ha.base_bound, ha.modulus, ha.width, ha.cap h, ha.divisor, ?_, ?_, ?_, ?_, hz⟩
  · have hh := (ha.far j.castSucc).2
    rw [lp_cast] at hh
    change s.slot j < B ^ W
    rw [hj]
    omega
  · intro i hi
    have hh := (ha.far i.castSucc).2
    rw [lp_cast] at hh
    change s.slot i < B ^ W
    rw [hs i hi]
    omega
  · exact jump_target_lt ha.winner (ha.far (a.old.f h)).1 (ha.far (a.old.f h)).2
  · change ((a.slotInput B W h s).parts h l).eval (B ^ W) (s.slot j) (source.elim 0 s.slot) =
      (((s.reg (rJumpMag n) * jNew (B ^ W) a.tab a.old a.head h : ℕ) : ℤ))
    rw [ha.magnitude]
    exact hn

/-- With a virtual winner, every physical slot can be updated from its own original value. -/
theorem jumpSlotPre_virtual {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) (hwin : a.old.f a.head = Fin.last n) (j : Fin n)
    (hj : s.slot j = a.old.xs j) :
    JumpSlotPre B W M (a.old.f.symm j.castSucc) (.anchorWinner a.side a.old.α) j none
      (a.slotInput B W (a.old.f.symm j.castSucc) s) := by
  let h := a.old.f.symm j.castSucc
  refine ha.build h (.anchorWinner a.side a.old.α) j none hj (by simp) ?_ ?_
  · change (jumpParts (.anchorWinner a.side a.old.α) (s.reg (rJumpMag n)) (s.reg (rE n))
      (s.reg (rJumpOffset n)) (jumpPositive s.reg h) (jumpNegative s.reg h)).eval (B ^ W) (s.slot j) 0 = _
    rw [ha.old_offset, ha.magnitude, ha.new_offset, jumpParts_anchorWinner ha.tape_bound, hj, ha.moveDiff h,
      ha.numerator h]
    have h1 : a.old.hp (B ^ W) h = a.old.xs j := by
      unfold St.hp h
      rw [Equiv.apply_symm_apply, lp_cast]
    have h2 : a.old.hp (B ^ W) a.head = apos (B ^ W) a.old.α a.old.e := by
      unfold St.hp
      rw [hwin, lp_last]
    rw [h1, h2]
  · intro _
    change (jumpParts (.anchorWinner a.side a.old.α) _ _ _ _ _).secondPlus = 0 ∧
      (jumpParts (.anchorWinner a.side a.old.α) _ _ _ _ _).secondMinus = 0
    by_cases he : a.side = a.old.α <;> simp [jumpParts, jumpPartsWith, he]

/-- If the winner is a different physical slot, both of the old physical positions are read. -/
theorem jumpSlotPre_other {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) {c : Fin n} (hwin : a.old.f a.head = c.castSucc) (j : Fin n)
    (hj : s.slot j = a.old.xs j) (hc : s.slot c = a.old.xs c) :
    JumpSlotPre B W M (a.old.f.symm j.castSucc) (.slotWinner a.side) j (some c)
      (a.slotInput B W (a.old.f.symm j.castSucc) s) := by
  let h := a.old.f.symm j.castSucc
  refine ha.build h (.slotWinner a.side) j (some c) hj ?_ ?_ (by simp)
  · intro i hi
    have he : c = i := by simpa using hi
    subst i
    exact hc
  · change (jumpParts (.slotWinner a.side) (s.reg (rJumpMag n)) (s.reg (rE n))
      (s.reg (rJumpOffset n)) (jumpPositive s.reg h) (jumpNegative s.reg h)).eval (B ^ W) (s.slot j) (s.slot c) = _
    rw [ha.magnitude, ha.new_offset, jumpParts_slotWinner, hj, hc, ha.moveDiff h, ha.numerator h]
    have h1 : a.old.hp (B ^ W) h = a.old.xs j := by
      unfold St.hp h
      rw [Equiv.apply_symm_apply, lp_cast]
    have h2 : a.old.hp (B ^ W) a.head = a.old.xs c := by
      unfold St.hp
      rw [hwin, lp_cast]
    rw [h1, h2]

/-- The physical winner's slot receives the target of the old virtual anchor. -/
theorem jumpSlotPre_winner {B W M : ℕ} {a : JumpGeometry n} {s : RMState (Rn n) n}
    (ha : JumpGeometryPre B W M a s) {c : Fin n} (hwin : a.old.f a.head = c.castSucc)
    (hc : s.slot c = a.old.xs c) :
    JumpSlotPre B W M (a.old.f.symm (Fin.last n)) (.oldAnchor a.side a.old.α) c none
      (a.slotInput B W (a.old.f.symm (Fin.last n)) s) := by
  let h := a.old.f.symm (Fin.last n)
  refine ha.build h (.oldAnchor a.side a.old.α) c none hc (by simp) ?_ ?_
  · change (jumpParts (.oldAnchor a.side a.old.α) (s.reg (rJumpMag n)) (s.reg (rE n))
      (s.reg (rJumpOffset n)) (jumpPositive s.reg h) (jumpNegative s.reg h)).eval (B ^ W) (s.slot c) 0 = _
    rw [ha.magnitude, ha.old_offset, ha.new_offset, jumpParts_oldAnchor ha.tape_bound, hc, ha.moveDiff h, ha.numerator h]
    have h1 : a.old.hp (B ^ W) h = apos (B ^ W) a.old.α a.old.e := by
      unfold St.hp h
      rw [Equiv.apply_symm_apply, lp_last]
    have h2 : a.old.hp (B ^ W) a.head = a.old.xs c := by
      unfold St.hp
      rw [hwin, lp_cast]
    rw [h1, h2]
  · intro _
    exact ⟨rfl, rfl⟩

#print axioms jumpSlotPre_virtual
#print axioms jumpSlotPre_other
#print axioms jumpSlotPre_winner

end Agafonov.Holzer.Alg
