module
public import Agafonov.Holzer.HeadTapeEncoding
@[expose] public section

/-!
# Work-tape stack identities for one action

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Theorem 6, reverse half.

An action writes at the source work-head position before moving.
Thus a genuine right move pushes the written digit onto the left
stack and pops the right stack; a genuine left move does the
opposite. A stationary or clipped left move changes neither stack.
The scanned symbol itself is outside both stacks.

The pure identities below have only the necessary numerical
hypotheses. The reachable versions derive those hypotheses from
the space bound and the legality of the action.
-/

namespace Agafonov.Holzer

/-- Theorem 6: an action writes at the source work-head position. -/
theorem headTapeWriteAt {M : Logspace.Machine}
    (w : List Bool) (z : M.Config) (a : Logspace.Action M.Γ M.Q) :
    (M.execute w z a).tape z.workHead = a.write := by
  change Function.update z.tape z.workHead a.write z.workHead = a.write
  exact Function.update_self _ _ _

/-- All work cells other than the source scanned cell are unchanged. -/
theorem headTapeWriteAway {M : Logspace.Machine}
    (w : List Bool) (z : M.Config) (a : Logspace.Action M.Γ M.Q)
    (i : ℕ) (hi : i ≠ z.workHead) :
    (M.execute w z a).tape i = z.tape i := by
  change Function.update z.tape z.workHead a.write i = z.tape i
  exact Function.update_of_ne hi _ _

/-- Theorem 6: a low digit and a reindexed tail determine the
entire radix sum. No assertion about out-of-range digits is needed. -/
private theorem headTapeShift (g m a : ℕ) (f u : ℕ → ℕ)
    (hlow : f 0 = a) (htail : ∀ j < m, f (j+1) = u j) :
    headTapeRadixSum g (m+1) f = a + g*headTapeRadixSum g m u := by
  rw [headTapeRadixSum_succ, hlow,
    headTapeRadixSum_congr g m (fun j => f (j+1)) u htail]

/-- The exact quotient and remainder of an alphabet-radix digit
follow from Euclidean division uniqueness. -/
private theorem headTapeQuotRem (g a v u : ℕ)
    (hg : 0 < g) (ha : a < g) (he : u = a+g*v) :
    u/g = v ∧ u%g = a :=
  (Nat.div_mod_unique hg).mpr ⟨he.symm,ha⟩

/-- A legal action from a reachable configuration preserves the
whole support invariant because its executed configuration is
also reachable (Theorem 6). -/
theorem headTapeActionSupport (M : Logspace.Machine) (w : List Bool)
    (s : ℕ) (hs : M.UsesSpace w s) (t : ℕ) (z : M.Config)
    (hr : M.Run w t z) (a : Logspace.Action M.Γ M.Q)
    (ha : a ∈ M.transition z.state (Logspace.readInput w z.inputHead)
      (z.tape z.workHead)) :
    (M.execute w z a).inputHead < w.length+2 ∧
      (M.execute w z a).workHead < s ∧
      ∀ i : ℕ, s ≤ i → (M.execute w z a).tape i = M.blank := by
  have hstep : M.Step w z (M.execute w z a) := ⟨a,ha,rfl⟩
  have hrun : M.Run w (t+1) (M.execute w z a) := .succ hr hstep
  exact ⟨headTapeInputBound M w _ _ hrun,hs _ _ hrun,
    headTapeBlankSupport M w s hs _ _ hrun⟩

/-- In particular, a reachable enabled right move cannot cross
the charged work-space boundary (Theorem 6). -/
theorem headTapeRightRoom (M : Logspace.Machine) (w : List Bool)
    (s : ℕ) (hs : M.UsesSpace w s) (t : ℕ) (z : M.Config)
    (hr : M.Run w t z) (a : Logspace.Action M.Γ M.Q)
    (ha : a ∈ M.transition z.state (Logspace.readInput w z.inputHead)
      (z.tape z.workHead)) (hm : a.workMove = .right) :
    z.workHead+1 < s := by
  have h := (headTapeActionSupport M w s hs t z hr a ha).2.1
  change a.workMove.apply z.workHead < s at h
  rw [hm] at h
  exact h

private theorem headTapeRightPush {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .right) :
    headLeftValue C (M.execute w z a) =
      (C.encode a.write).val + g*headLeftValue C z := by
  let u := M.execute w z a
  have hh : u.workHead = z.workHead+1 := by
    change a.workMove.apply z.workHead = z.workHead+1
    simp [hm, Logspace.Move.apply]
  change headTapeRadixSum g u.workHead
      (fun j => (C.encode (u.tape (u.workHead-1-j))).val) =
    (C.encode a.write).val + g*headTapeRadixSum g z.workHead
      (fun j => (C.encode (z.tape (z.workHead-1-j))).val)
  rw [hh]
  apply headTapeShift
  · have he : z.workHead+1-1-0 = z.workHead := by omega
    rw [he]
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAt w z a)
  · intro j hj
    have he : z.workHead+1-1-(j+1) = z.workHead-1-j := by omega
    have hn : z.workHead-1-j ≠ z.workHead := by omega
    rw [he]
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAway w z a _ hn)

private theorem headTapeRightPop {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .right)
    (hb : z.workHead+1 < s) :
    headRightValue C s z =
      (C.encode (z.tape (z.workHead+1))).val +
        g*headRightValue C s (M.execute w z a) := by
  let u := M.execute w z a
  have hh : u.workHead = z.workHead+1 := by
    change a.workMove.apply z.workHead = z.workHead+1
    simp [hm, Logspace.Move.apply]
  change headTapeRadixSum g (s-(z.workHead+1))
      (fun j => (C.encode (z.tape (z.workHead+1+j))).val) =
    (C.encode (z.tape (z.workHead+1))).val +
      g*headTapeRadixSum g (s-(u.workHead+1))
        (fun j => (C.encode (u.tape (u.workHead+1+j))).val)
  rw [hh]
  have hlen : s-(z.workHead+1) = (s-(z.workHead+1+1))+1 := by omega
  rw [hlen]
  apply headTapeShift
  · rfl
  · intro j _
    have he : z.workHead+1+(j+1) = z.workHead+1+1+j := by omega
    have hn : z.workHead+1+1+j ≠ z.workHead := by omega
    rw [he]
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAway w z a _ hn).symm

/-- Theorem 6: a right move with room in the charged tape prefix
pushes the written symbol left and pops the right stack. The remainder
is the code of the symbol scanned after the move, which is unchanged
by the write at the source head. -/
theorem headTapeMoveRight {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .right)
    (hb : z.workHead+1 < s) :
    headLeftValue C (M.execute w z a) = g*headLeftValue C z+(C.encode a.write).val ∧
    headRightValue C s (M.execute w z a) = headRightValue C s z/g ∧
    (C.encode (z.tape (z.workHead+1))).val = headRightValue C s z%g := by
  have hpush := headTapeRightPush C w z a hm
  have hpop := headTapeRightPop C w s z a hm hb
  have hg : 0 < g := lt_of_lt_of_le (by decide : 0 < 2) C.two_le
  have hqr := headTapeQuotRem g (C.encode (z.tape (z.workHead+1))).val
    (headRightValue C s (M.execute w z a)) (headRightValue C s z) hg
    (C.encode (z.tape (z.workHead+1))).isLt hpop
  exact ⟨hpush.trans (Nat.add_comm _ _),hqr.1.symm,hqr.2.symm⟩

private theorem headTapeLeftPush {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .left)
    (hp : 0 < z.workHead) (hb : z.workHead < s) :
    headRightValue C s (M.execute w z a) =
      (C.encode a.write).val + g*headRightValue C s z := by
  let u := M.execute w z a
  have hh : u.workHead = z.workHead-1 := by
    change a.workMove.apply z.workHead = z.workHead-1
    simp [hm, Logspace.Move.apply]
  change headTapeRadixSum g (s-(u.workHead+1))
      (fun j => (C.encode (u.tape (u.workHead+1+j))).val) =
    (C.encode a.write).val +
      g*headTapeRadixSum g (s-(z.workHead+1))
        (fun j => (C.encode (z.tape (z.workHead+1+j))).val)
  rw [hh]
  have hlen : s-(z.workHead-1+1) = (s-(z.workHead+1))+1 := by omega
  rw [hlen]
  apply headTapeShift
  · have he : z.workHead-1+1+0 = z.workHead := by omega
    rw [he]
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAt w z a)
  · intro j _
    have he : z.workHead-1+1+(j+1) = z.workHead+1+j := by omega
    have hn : z.workHead+1+j ≠ z.workHead := by omega
    rw [he]
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAway w z a _ hn)

private theorem headTapeLeftPop {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .left)
    (hp : 0 < z.workHead) :
    headLeftValue C z =
      (C.encode (z.tape (z.workHead-1))).val + g*headLeftValue C (M.execute w z a) := by
  let u := M.execute w z a
  have hh : u.workHead = z.workHead-1 := by
    change a.workMove.apply z.workHead = z.workHead-1
    simp [hm, Logspace.Move.apply]
  change headTapeRadixSum g z.workHead
      (fun j => (C.encode (z.tape (z.workHead-1-j))).val) =
    (C.encode (z.tape (z.workHead-1))).val + g*headTapeRadixSum g u.workHead
      (fun j => (C.encode (u.tape (u.workHead-1-j))).val)
  rw [hh]
  have hlen : z.workHead = (z.workHead-1)+1 := by omega
  calc
    headTapeRadixSum g z.workHead
        (fun j => (C.encode (z.tape (z.workHead-1-j))).val) =
      headTapeRadixSum g ((z.workHead-1)+1)
        (fun j => (C.encode (z.tape (z.workHead-1-j))).val) :=
      congrArg (fun m => headTapeRadixSum g m
        (fun j => (C.encode (z.tape (z.workHead-1-j))).val)) hlen
    _ = _ := by
      apply headTapeShift
      · rfl
      · intro j _
        have he : z.workHead-1-(j+1) = z.workHead-1-1-j := by omega
        have hn : z.workHead-1-1-j ≠ z.workHead := by omega
        rw [he]
        exact congrArg (fun b => (C.encode b).val) (headTapeWriteAway w z a _ hn).symm

/-- Theorem 6: a genuine left move pushes the written symbol right
and pops the left stack. The work-space bound is needed for the
length identity of the right stack. -/
theorem headTapeMoveLeft {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .left)
    (hp : 0 < z.workHead) (hb : z.workHead < s) :
    headRightValue C s (M.execute w z a) = g*headRightValue C s z+(C.encode a.write).val ∧
    headLeftValue C (M.execute w z a) = headLeftValue C z/g ∧
    (C.encode (z.tape (z.workHead-1))).val = headLeftValue C z%g := by
  have hpush := headTapeLeftPush C w s z a hm hp hb
  have hpop := headTapeLeftPop C w z a hm hp
  have hg : 0 < g := lt_of_lt_of_le (by decide : 0 < 2) C.two_le
  have hqr := headTapeQuotRem g (C.encode (z.tape (z.workHead-1))).val
    (headLeftValue C (M.execute w z a)) (headLeftValue C z) hg
    (C.encode (z.tape (z.workHead-1))).isLt hpop
  exact ⟨hpush.trans (Nat.add_comm _ _),hqr.1.symm,hqr.2.symm⟩

/-- Theorem 6: when the work head does not change position, a write
at that head affects neither of the two stacks. This includes a
leftward move clipped at cell zero. -/
theorem headTapeMoveStay {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q)
    (hm : a.workMove = .stay ∨ (a.workMove = .left ∧ z.workHead = 0)) :
    headLeftValue C (M.execute w z a) = headLeftValue C z ∧
      headRightValue C s (M.execute w z a) = headRightValue C s z := by
  let u := M.execute w z a
  have hh : u.workHead = z.workHead := by
    change a.workMove.apply z.workHead = z.workHead
    rcases hm with h | ⟨h,hz⟩
    · simp [h, Logspace.Move.apply]
    · simp [h, hz, Logspace.Move.apply]
  constructor
  · change headTapeRadixSum g u.workHead
        (fun j => (C.encode (u.tape (u.workHead-1-j))).val) =
      headTapeRadixSum g z.workHead
        (fun j => (C.encode (z.tape (z.workHead-1-j))).val)
    rw [hh]
    apply headTapeRadixSum_congr
    intro j hj
    have hn : z.workHead-1-j ≠ z.workHead := by omega
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAway w z a _ hn)
  · change headTapeRadixSum g (s-(u.workHead+1))
        (fun j => (C.encode (u.tape (u.workHead+1+j))).val) =
      headTapeRadixSum g (s-(z.workHead+1))
        (fun j => (C.encode (z.tape (z.workHead+1+j))).val)
    rw [hh]
    apply headTapeRadixSum_congr
    intro j _
    have hn : z.workHead+1+j ≠ z.workHead := by omega
    exact congrArg (fun b => (C.encode b).val) (headTapeWriteAway w z a _ hn)

/-- Theorem 6: a right-move identity at a reachable source.
Its numerical guard is a consequence of the actual Run and space
bound, rather than an additional assumption on the transition table. -/
theorem headTapeReachableRight {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (hs : M.UsesSpace w s)
    (t : ℕ) (z : M.Config) (hr : M.Run w t z)
    (a : Logspace.Action M.Γ M.Q)
    (ha : a ∈ M.transition z.state (Logspace.readInput w z.inputHead)
      (z.tape z.workHead)) (hm : a.workMove = .right) :
    headLeftValue C (M.execute w z a) = g*headLeftValue C z+(C.encode a.write).val ∧
    headRightValue C s (M.execute w z a) = headRightValue C s z/g ∧
    (C.encode (z.tape (z.workHead+1))).val = headRightValue C s z%g :=
  headTapeMoveRight C w s z a hm (headTapeRightRoom M w s hs t z hr a ha hm)

/-- Theorem 6: a genuine left-move identity at a reachable source,
whose work-head index is below the charged space bound. -/
theorem headTapeReachableLeft {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (hs : M.UsesSpace w s)
    (t : ℕ) (z : M.Config) (hr : M.Run w t z)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .left)
    (hp : 0 < z.workHead) :
    headRightValue C s (M.execute w z a) = g*headRightValue C s z+(C.encode a.write).val ∧
    headLeftValue C (M.execute w z a) = headLeftValue C z/g ∧
    (C.encode (z.tape (z.workHead-1))).val = headLeftValue C z%g :=
  headTapeMoveLeft C w s z a hm hp (hs t z hr)

/-- At the destination of a genuine right move the popped digit
decodes to the actual scanned work symbol. -/
theorem headTapeRightSymbol {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .right)
    (hb : z.workHead+1 < s) (r : Fin g)
    (hr : r.val = headRightValue C s z%g) :
    C.decode r = (M.execute w z a).tape (M.execute w z a).workHead := by
  have he : r = C.encode (z.tape (z.workHead+1)) := by
    apply Fin.ext
    exact hr.trans (headTapeMoveRight C w s z a hm hb).2.2.symm
  have hh : (M.execute w z a).workHead = z.workHead+1 := by
    change a.workMove.apply z.workHead = z.workHead+1
    simp [hm, Logspace.Move.apply]
  rw [he,C.decode_encode,hh]
  exact (headTapeWriteAway w z a _ (by omega)).symm

/-- At the destination of a genuine left move the popped digit
decodes to the actual scanned work symbol. -/
theorem headTapeLeftSymbol {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (w : List Bool) (s : ℕ) (z : M.Config)
    (a : Logspace.Action M.Γ M.Q) (hm : a.workMove = .left)
    (hp : 0 < z.workHead) (hb : z.workHead < s) (r : Fin g)
    (hr : r.val = headLeftValue C z%g) :
    C.decode r = (M.execute w z a).tape (M.execute w z a).workHead := by
  have he : r = C.encode (z.tape (z.workHead-1)) := by
    apply Fin.ext
    exact hr.trans (headTapeMoveLeft C w s z a hm hp hb).2.2.symm
  have hh : (M.execute w z a).workHead = z.workHead-1 := by
    change a.workMove.apply z.workHead = z.workHead-1
    simp [hm, Logspace.Move.apply]
  rw [he,C.decode_encode,hh]
  exact (headTapeWriteAway w z a _ (by omega)).symm

/-- For a stationary or clipped left move the scanned work symbol
is precisely the written symbol. -/
theorem headTapeStaySymbol {M : Logspace.Machine}
    (w : List Bool) (z : M.Config) (a : Logspace.Action M.Γ M.Q)
    (hm : a.workMove = .stay ∨ (a.workMove = .left ∧ z.workHead = 0)) :
    (M.execute w z a).tape (M.execute w z a).workHead = a.write := by
  have hh : (M.execute w z a).workHead = z.workHead := by
    change a.workMove.apply z.workHead = z.workHead
    rcases hm with h | ⟨h,hz⟩
    · simp [h, Logspace.Move.apply]
    · simp [h, hz, Logspace.Move.apply]
  rw [hh]
  exact headTapeWriteAt w z a

end Agafonov.Holzer
