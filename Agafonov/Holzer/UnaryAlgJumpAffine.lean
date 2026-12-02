import Agafonov.Holzer.UnaryAlgUpdSlot
import Agafonov.Holzer.UnaryAlgJumpSt

/-!
# Affine numerators for a checkpoint jump (Holzer, Theorem 17)

The winning head's distance determines a shared exact divisor. The target of each other head
is the quotient of an affine form in at most two old slot positions. The modulus coefficient
records the terms involving the tape width.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim

variable {n : ℕ}

private theorem jump_count_safe {N : ℕ} {t : Tab (n + 1)} {st : St n} {hw : Fin (n + 1)}
    (hW : IsWin N t st hw) (h : Fin (n + 1)) :
    jT N t st hw * (hdr t st.s h).natAbs ≤ hV N t.q (hdr t st.s h) (st.hp N h) := by
  by_cases hd : hdr t st.s h = 0
  · simp [hd]
  · let D := (hdr t st.s hw).natAbs
    have hD : 0 < D := Int.natAbs_pos.mpr hW.1
    have ht : jT N t st hw * D ≤ hV N t.q (hdr t st.s hw) (st.hp N hw) := by
      unfold jT
      rw [Nat.mul_comm]
      exact Nat.mul_div_le _ _
    refine Nat.le_of_mul_le_mul_right ?_ hD
    calc
      jT N t st hw * (hdr t st.s h).natAbs * D =
          (jT N t st hw * D) * (hdr t st.s h).natAbs := by ring
      _ ≤ hV N t.q (hdr t st.s hw) (st.hp N hw) * (hdr t st.s h).natAbs :=
        Nat.mul_le_mul_right _ ht
      _ ≤ hV N t.q (hdr t st.s h) (st.hp N h) * D := hW.2 h hd

/-- Every position produced by the affine quotient fits strictly inside the tape. -/
theorem jump_target_lt {N : ℕ} {t : Tab (n + 1)} {st : St n} {hw h : Fin (n + 1)}
    (hW : IsWin N t st hw)
    (hl : 2 * t.q + 2 < st.hp N h) (hr : 2 * t.q + 2 < N - st.hp N h) :
    jNew N t st hw h < N := by
  have hs := safe_of_le hl hr (jump_count_safe hW h)
  unfold jNew
  omega

/-- Multiplying a jump target by the winner magnitude gives its exact signed numerator. -/
theorem jump_target_num {N : ℕ} {t : Tab (n + 1)} {st : St n} {hw h : Fin (n + 1)}
    (hW : IsWin N t st hw)
    (hl : 2 * t.q + 2 < st.hp N h) (hr : 2 * t.q + 2 < N - st.hp N h) :
    (((hdr t st.s hw).natAbs * jNew N t st hw h : ℕ) : ℤ) =
      ((hdr t st.s hw).natAbs : ℤ) * st.hp N h +
        hdr t st.s h * ((hV N t.q (hdr t st.s hw) (st.hp N hw) : ℤ) -
          ((hV N t.q (hdr t st.s hw) (st.hp N hw) % (hdr t st.s hw).natAbs : ℕ) : ℤ)) := by
  let D := (hdr t st.s hw).natAbs
  let V := hV N t.q (hdr t st.s hw) (st.hp N hw)
  have hs := safe_of_le hl hr (jump_count_safe hW h)
  have hcoord : (jNew N t st hw h : ℤ) =
      (st.hp N h : ℤ) + (jT N t st hw : ℤ) * hdr t st.s h := by
    unfold jNew
    exact Int.toNat_of_nonneg (by omega)
  have hdm : D * jT N t st hw + V % D = V := Nat.div_add_mod V D
  have hdmz : (D : ℤ) * jT N t st hw = (V : ℤ) - ((V % D : ℕ) : ℤ) := by
    have he : (D : ℤ) * jT N t st hw + ((V % D : ℕ) : ℤ) = V := by exact_mod_cast hdm
    omega
  change (((D * jNew N t st hw h : ℕ) : ℤ)) =
    (D : ℤ) * st.hp N h + hdr t st.s h * ((V : ℤ) - ((V % D : ℕ) : ℤ))
  rw [Nat.cast_mul, hcoord, ← hdmz]
  ring

/-- Interpret the approached-marker distance in integers before truncating subtraction. -/
theorem jump_distance_int {N q x : ℕ} {d : ℤ}
    (hl : q + 1 ≤ x) (hr : q + 1 ≤ N - x) :
    (hV N q d x : ℤ) =
      (if 0 < d then (N : ℤ) - x else (x : ℤ)) - ((q : ℤ) + 1) := by
  unfold hV
  split_ifs <;> omega

/-- The source of the two coordinates in a slot numerator. For `oldAnchor`, the only input slot
is the physical winner and receives the old virtual head's target. -/
inductive JumpLayout
  | anchorWinner (towardRight oldSide : Bool)
  | slotWinner (towardRight : Bool)
  | oldAnchor (towardRight oldSide : Bool)

/-- Signed affine coefficients use natural positive and negative parts. -/
structure JumpParts (α : Type) where
  firstPlus : α
  firstMinus : α
  secondPlus : α
  secondMinus : α
  constPlus : α
  constMinus : α
  shiftPlus : α
  shiftMinus : α

/-- The represented signed numerator. -/
def JumpParts.eval (c : JumpParts ℕ) (N x y : ℕ) : ℤ :=
  ((c.firstPlus : ℤ) - c.firstMinus) * x + ((c.secondPlus : ℤ) - c.secondMinus) * y +
    ((c.constPlus : ℤ) - c.constMinus) + ((c.shiftPlus : ℤ) - c.shiftMinus) * N

/-- Compute the signed coefficient parts using the supplied arithmetic operations. -/
def jumpPartsWith {α : Type} (zero : α) (add mul : α → α → α)
    (layout : JumpLayout) (D e u p m : α) : JumpParts α :=
  match layout with
  | .anchorWinner right side =>
    if right = side then
      ⟨D, zero, zero, zero, add (mul p e) (mul m u), add (mul m e) (mul p u), zero, zero⟩
    else
      ⟨D, zero, zero, zero, mul m (add e u), mul p (add e u), p, m⟩
  | .slotWinner right =>
    if right then ⟨D, zero, m, p, mul m u, mul p u, p, m⟩
    else ⟨D, zero, p, m, mul m u, mul p u, zero, zero⟩
  | .oldAnchor right side =>
    ⟨if right then m else p, if right then p else m, zero, zero,
      add (if side then zero else mul D e) (mul m u),
      add (if side then mul D e else zero) (mul p u),
      add (if side then D else zero) (if right then p else zero), if right then m else zero⟩

/-- The numerical coefficient parts of the slot numerator. -/
abbrev jumpParts : JumpLayout → ℕ → ℕ → ℕ → ℕ → ℕ → JumpParts ℕ :=
  jumpPartsWith 0 (· + ·) (· * ·)

/-- Distance to the left or right marker in integer coordinates. -/
def jumpApproached (right : Bool) (N : ℕ) (x : ℤ) : ℤ :=
  if right then (N : ℤ) - x else x

private theorem apos_int {N e : ℕ} (he : e ≤ N) (α : Bool) :
    (apos N α e : ℤ) = if α then (N : ℤ) - e else (e : ℤ) := by
  cases α
  · rfl
  · change ((N - e : ℕ) : ℤ) = (N : ℤ) - e
    exact Nat.cast_sub he

/-- Affine numerator when the winner is the virtual anchor. -/
theorem jumpParts_anchorWinner {N e : ℕ} (he : e ≤ N) (right α : Bool) (D u p m x y : ℕ) :
    (jumpParts (.anchorWinner right α) D e u p m).eval N x y =
      (D : ℤ) * x + ((p : ℤ) - m) * (jumpApproached right N (apos N α e) - u) := by
  rw [apos_int he]
  cases right <;> cases α <;> simp [jumpParts, jumpPartsWith, JumpParts.eval, jumpApproached, Nat.cast_add, Nat.cast_mul] <;> ring

/-- Affine numerator for two different physical slots. -/
theorem jumpParts_slotWinner (right : Bool) (N D e u p m x y : ℕ) :
    (jumpParts (.slotWinner right) D e u p m).eval N x y =
      (D : ℤ) * x + ((p : ℤ) - m) * (jumpApproached right N y - u) := by
  cases right <;> simp [jumpParts, jumpPartsWith, JumpParts.eval, jumpApproached, Nat.cast_mul] <;> ring

/-- Affine numerator for the old virtual head, written into the winner's slot last. -/
theorem jumpParts_oldAnchor {N e : ℕ} (he : e ≤ N) (right α : Bool) (D u p m x y : ℕ) :
    (jumpParts (.oldAnchor right α) D e u p m).eval N x y =
      (D : ℤ) * apos N α e + ((p : ℤ) - m) * (jumpApproached right N x - u) := by
  rw [apos_int he]
  cases right <;> cases α <;> simp [jumpParts, jumpPartsWith, JumpParts.eval, jumpApproached, Nat.cast_add, Nat.cast_mul] <;> ring

/-- The integer distance following subtraction of the new anchor offset. -/
theorem jumpApproach {N q x r : ℕ} {d : ℤ} (hl : q + 1 ≤ x) (hr : q + 1 ≤ N - x) :
    jumpApproached (decide (0 < d)) N x - (q + 1 + r : ℕ) = (hV N q d x : ℤ) - r := by
  rw [jump_distance_int hl hr]
  by_cases hd : 0 < d
  · simp [jumpApproached, hd, Nat.cast_add]
    ring
  · simp [jumpApproached, hd, Nat.cast_add]
    ring

#print axioms jump_target_lt
#print axioms jump_target_num
#print axioms jump_distance_int
#print axioms jumpParts_anchorWinner
#print axioms jumpParts_slotWinner
#print axioms jumpParts_oldAnchor
#print axioms jumpApproach

end Agafonov.Holzer.Alg
