module
public import Agafonov.Holzer.UnaryAlgJumpCoeffs
@[expose] public section

/-!
# The winner's magnitude (Holzer, Theorem 17)

The two accumulated movement counts determine the magnitude.
A duplicate copy of the magnitude starts the residue and factorization passes.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The initial file and the signed drift of the head selected by the caller. -/
structure JumpMagnitudeInput (n : ℕ) where
  entry : RMState (Rn n) n
  Z : ℕ
  drift : ℤ

/-- The stable magnitude, the working divisor, are written. -/
def JumpMagnitudeWrites (i : ℕ) : Prop := i = 39 ∨ i = 68

private def jumpMagExpr (h : Fin (n + 1)) : Ex (Rn n) :=
  .add (.sub (.reg (rDp n h.val)) (.reg (rDn n h.val)))
    (.sub (.reg (rDn n h.val)) (.reg (rDp n h.val)))

private def jumpMagnitudeList (h : Fin (n + 1)) : List (Fin (Rn n) × Ex (Rn n)) :=
  [(rJumpMag n, jumpMagExpr h), (rDv n, jumpMagExpr h)]

private theorem jumpMagnitudeMem {h : Fin (n + 1)} {p : Fin (Rn n) × Ex (Rn n)} :
    p ∈ jumpMagnitudeList h ↔ p = (rJumpMag n, jumpMagExpr h) ∨ p = (rDv n, jumpMagExpr h) := by
  simp only [jumpMagnitudeList, List.mem_cons, List.not_mem_nil, or_false]

private theorem jumpMagValue {ρ : Fin (Rn n) → ℕ} {d : ℤ} (h : Fin (n + 1))
    (hd : (ρ (rDp n h.val) : ℤ) - ρ (rDn n h.val) = d) :
    (jumpMagExpr h).eval ρ = d.natAbs := by
  let p := ρ (rDp n h.val)
  let m := ρ (rDn n h.val)
  change (p - m) + (m - p) = d.natAbs
  change (p : ℤ) - m = d at hd
  by_cases hle : m ≤ p
  · have hd' : d = ((p - m : ℕ) : ℤ) := by omega
    rw [hd', Int.natAbs_natCast, Nat.sub_eq_zero_of_le hle, Nat.add_zero]
  · have hp := Nat.le_of_not_ge hle
    have hd' : d = -((m - p : ℕ) : ℤ) := by omega
    rw [hd', Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_eq_zero_of_le hp, Nat.zero_add]

/-- Compute the winner's magnitude from the orbit accumulator registers. -/
theorem jumpWinnerMagnitude (B : ℕ) (h : Fin (n + 1)) :
    RT (S := n) B
      (fun W _ (a : JumpMagnitudeInput n) s => s = a.entry ∧ Good n W a.Z s.reg ∧
        (s.reg (rDp n h.val) : ℤ) - s.reg (rDn n h.val) = a.drift ∧ a.drift.natAbs ≤ a.Z)
      (fun W _ a s => FrameT n W a.Z JumpMagnitudeWrites (fun _ => False) a.entry s ∧
        s.reg (rJumpMag n) = a.drift.natAbs ∧ s.reg (rDv n) = a.drift.natAbs) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hh := h.isLt
  have hI : AsgInd (jumpMagnitudeList h) := by
    simp (disch := omega) [jumpMagnitudeList, AsgInd, jumpMagExpr, Ex.regs, rg_eq_iff]
    omega
  have reads {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ jumpMagnitudeList h)
      {r : Fin (Rn n)} (hr : r ∈ p.2.regs) : r = rDp n h.val ∨ r = rDn n h.val := by
    rcases jumpMagnitudeMem.mp hp with rfl | rfl <;>
      simp [jumpMagExpr, Ex.regs] at hr <;> tauto
  have indices {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ jumpMagnitudeList h) :
      ∃ i < Rn n, p.1 = rg n i ∧ JumpMagnitudeWrites i ∧ 24 ≤ i ∧ i ≠ 29 := by
    rcases jumpMagnitudeMem.mp hp with rfl | rfl
    · exact ⟨68, by omega, rfl, Or.inr rfl, by decide, by decide⟩
    · exact ⟨39, by omega, rfl, Or.inl rfl, by decide, by decide⟩
  have hG : AsgGood (registerEnv n) (jumpMagnitudeList h) := by
    intro p hp
    obtain ⟨i, hi, hei, _, h24, _⟩ := indices hp
    have hd : (registerEnv n).Plain p.1 := by rw [hei]; exact plain_ge hi h24
    refine ⟨?_, ?_, hd.1, hd.2.1, hd.2.2⟩
    · intro r hr
      rcases reads hp hr with rfl | rfl <;> exact plain_arr (by omega) (by omega)
    · rcases jumpMagnitudeMem.mp hp with rfl | rfl
      · change 5 ≤ 12; decide
      · change 5 ≤ 12; decide
  have bound {a : JumpMagnitudeInput n}
      (hd : (a.entry.reg (rDp n h.val) : ℤ) - a.entry.reg (rDn n h.val) = a.drift)
      (hb : a.drift.natAbs ≤ a.Z) {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ jumpMagnitudeList h) :
      p.2.eval a.entry.reg ≤ a.Z := by
    rcases jumpMagnitudeMem.mp hp with rfl | rfl
    · change (jumpMagExpr h).eval a.entry.reg ≤ a.Z
      rw [jumpMagValue h hd]; exact hb
    · change (jumpMagExpr h).eval a.entry.reg ≤ a.Z
      rw [jumpMagValue h hd]; exact hb
  refine RT.stage (fun a : JumpMagnitudeInput n => a.Z) (jumpMagnitudeList h) hG hI ?_ ?_
  · rintro W M a s hs ⟨rfl, hg, hd, hb⟩
    refine ⟨hg, fun p hp => ?_⟩
    have hZ : 2 ≤ a.Z := by have := hg.hZ; omega
    refine Ex.ok_of_po (e := p.2) hZ ?_ ?_ ?_ ?_
    · intro r hr
      rcases reads hp hr with rfl | rfl
      · exact hg.hb _ (smallReg_rg (i := 80 + 8 * h.val + 5) (by omega) (by omega) (by omega) (by omega))
      · exact hg.hb _ (smallReg_rg (i := 80 + 8 * h.val + 6) (by omega) (by omega) (by omega) (by omega))
    · rcases jumpMagnitudeMem.mp hp with rfl | rfl
      · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
      · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
    · rcases jumpMagnitudeMem.mp hp with rfl | rfl
      · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
      · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
    · refine (Nat.pow_le_pow_right (by have := hg.hZ; omega) ?_).trans hg.hW
      rcases jumpMagnitudeMem.mp hp with rfl | rfl
      · change 2 ≤ 6; decide
      · change 2 ≤ 6; decide
  · rintro W M a s hs ⟨rfl, hg, hd, hb⟩
    refine ⟨(FrameT.refl (T := JumpMagnitudeWrites) (J := fun _ => False) hg).asg hG hI ?_ ?_ ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, he, _, _, hne⟩ := indices hp
      rw [he]
      exact rg_ne hi (by omega) hne
    · exact fun _ hp _ => bound hd hb hp
    · intro p hp
      obtain ⟨i, hi, he, hw, _, _⟩ := indices hp
      exact ⟨i, hi, he, Or.inl hw⟩
    · exact (asgRun_mem _ _ hI _ (jumpMagnitudeMem.mpr (Or.inl rfl))).trans (jumpMagValue h hd)
    · exact (asgRun_mem _ _ hI _ (jumpMagnitudeMem.mpr (Or.inr rfl))).trans (jumpMagValue h hd)


end Agafonov.Holzer.Alg
