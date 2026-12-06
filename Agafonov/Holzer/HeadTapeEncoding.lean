module
public import Agafonov.Holzer.HeadSpaceProgram
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Encoding a bounded work tape in head registers

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Theorem 6, reverse half.

The blank symbol has digit zero. Each register uses base n+2, while
the two work-tape stacks use the work-alphabet radix. The finite
control stores the symbol currently under the work head.
-/

namespace Agafonov.Holzer

open scoped BigOperators

/-- Theorem 6: choose an injective alphabet code taking blank to zero,
then decode on the image and use blank outside the image. -/
theorem headAlphabet_holds : HeadAlphabetStatement := by
  intro M
  classical
  let g := max 2 (Fintype.card M.Γ)
  have hg : 2 ≤ g := le_max_left _ _
  have hc : Fintype.card M.Γ ≤ g := le_max_right _ _
  let e : M.Γ ≃ Fin (Fintype.card M.Γ) := Fintype.equivFin _
  let f : M.Γ → Fin g := fun a => ⟨(e a).val, (e a).isLt.trans_le hc⟩
  have hf : Function.Injective f := by
    intro a b h
    apply e.injective
    apply Fin.ext
    exact congrArg (fun i : Fin g => i.val) h
  let o : Fin g := ⟨0, by omega⟩
  let E : M.Γ ↪ Fin g :=
    ⟨fun a => Equiv.swap (f M.blank) o (f a),
      fun _ _ h => hf ((Equiv.swap (f M.blank) o).injective h)⟩
  let D : Fin g → M.Γ := fun i =>
    if h : ∃ a, E a = i then Classical.choose h else M.blank
  have hD (a : M.Γ) : D (E a) = a := by
    have h : ∃ b, E b = E a := ⟨a,rfl⟩
    change (if h : ∃ b, E b = E a then Classical.choose h else M.blank) = a
    rw [dite_eq_left h]
    exact E.injective (Classical.choose_spec h)
  have hblank : E M.blank = o := Equiv.swap_apply_left _ _
  exact ⟨⟨hg,E,D,hD,congrArg (fun i : Fin g => i.val) hblank⟩⟩

private def headTapeRegIndex : HeadStackRegister → ℕ
  | .work => 0
  | .leftStack => 1
  | .rightStack => 2
  | .temp => 3

private theorem headTapeRegIndex_lt (r : HeadStackRegister) :
    headTapeRegIndex r < 4 := by
  cases r <;> decide

private theorem headTapeRegIndex_injective : Function.Injective headTapeRegIndex := by
  intro r s h
  cases r <;> cases s <;> first
    | rfl
    | simp [headTapeRegIndex] at h

private def headTapeReg (d : ℕ) (r : HeadStackRegister) : HeadReg (1+4*d) d where
  toFun j := ⟨1+headTapeRegIndex r*d+j.val, by
    have hj := j.isLt
    have hb := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (headTapeRegIndex_lt r))
    rw [Nat.succ_mul] at hb
    omega⟩
  inj' i j h := by
    have he := congrArg (fun a : Fin (1+4*d) => a.val) h
    change 1+headTapeRegIndex r*d+i.val = 1+headTapeRegIndex r*d+j.val at he
    apply Fin.ext
    omega

private theorem headTapeReg_apart (d : ℕ) (r s : HeadStackRegister)
    (hrs : r ≠ s) : HeadRegApart (headTapeReg d r) (headTapeReg d s) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have he := congrArg (fun a : Fin (1+4*d) => a.val) h
  change 1+headTapeRegIndex r*d+i.val = 1+headTapeRegIndex s*d+j.val at he
  have hn : headTapeRegIndex r ≠ headTapeRegIndex s :=
    fun h' => hrs (headTapeRegIndex_injective h')
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have hb := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hb
    omega
  · have hb := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hb
    omega

/-- Theorem 6: the input head followed by four contiguous blocks
of d heads is a disjoint, exhaustive layout, even when d is zero. -/
theorem headLayout_holds : HeadLayoutStatement := by
  intro d
  refine ⟨{
    input := ⟨0, by omega⟩
    reg := headTapeReg d
    apart := headTapeReg_apart d
    input_apart := ?_
    covers := ?_ }⟩
  · intro r j h
    have he := congrArg (fun a : Fin (1+4*d) => a.val) h
    change 0 = 1+headTapeRegIndex r*d+j.val at he
    omega
  · intro i
    have hi := i.isLt
    by_cases hz : i.val = 0
    · left
      exact Fin.ext hz
    · right
      by_cases hw : i.val < 1+d
      · refine ⟨.work,⟨i.val-1,by omega⟩,?_⟩
        apply Fin.ext
        change 1+0*d+(i.val-1) = i.val
        omega
      · by_cases hl : i.val < 1+2*d
        · refine ⟨.leftStack,⟨i.val-(1+d),by omega⟩,?_⟩
          apply Fin.ext
          change 1+1*d+(i.val-(1+d)) = i.val
          omega
        · by_cases hr : i.val < 1+3*d
          · refine ⟨.rightStack,⟨i.val-(1+2*d),by omega⟩,?_⟩
            apply Fin.ext
            change 1+2*d+(i.val-(1+2*d)) = i.val
            omega
          · refine ⟨.temp,⟨i.val-(1+3*d),by omega⟩,?_⟩
            apply Fin.ext
            change 1+3*d+(i.val-(1+3*d)) = i.val
            omega

/-- The input head is clipped after every action (Theorem 6). -/
theorem headTapeInputBound (M : Logspace.Machine) (w : List Bool)
    (t : ℕ) (z : M.Config) (hr : M.Run w t z) :
    z.inputHead < w.length+2 := by
  cases hr with
  | zero =>
      change 0 < w.length+2
      omega
  | succ _ hs =>
      obtain ⟨a,_,rfl⟩ := hs
      change min _ (w.length+1) < w.length+2
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.lt_succ_self _)

/-- Every reachable work-tape cell outside the charged prefix is blank.
The proof uses the position before the write, not the moved head
(Theorem 6). -/
theorem headTapeBlankSupport (M : Logspace.Machine) (w : List Bool)
    (s : ℕ) (hs : M.UsesSpace w s) (t : ℕ) (z : M.Config)
    (hr : M.Run w t z) : ∀ i : ℕ, s ≤ i → z.tape i = M.blank := by
  induction hr with
  | zero =>
      intro i _
      rfl
  | @succ t u v hu hv ih =>
      obtain ⟨a,_,rfl⟩ := hv
      intro i hi
      have hw := hs t u hu
      have hn : i ≠ u.workHead := by omega
      change Function.update u.tape u.workHead a.write i = M.blank
      rw [Function.update_of_ne hn]
      exact ih i hi

/-- Theorem 6: the space hypothesis yields the exact support
conditions in the boundary representation. -/
theorem headReachableSupport_holds : HeadReachableSupportStatement := by
  intro M c hs w t z hr
  exact ⟨headTapeInputBound M w t z hr,hs w t z hr,
    headTapeBlankSupport M w _ (hs w) t z hr⟩

/-- Blank support means that every digit outside the charged prefix
is zero, since the alphabet code sends blank to zero (Theorem 6). -/
theorem headTapeSupportDigitZero {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (z : M.Config) (s i : ℕ)
    (hs : ∀ j : ℕ, s ≤ j → z.tape j = M.blank) (hi : s ≤ i) :
    (C.encode (z.tape i)).val = 0 := by
  rw [hs i hi]
  exact C.blank_zero

/-- A finite little-endian radix sum. This is used for both the
tape stacks and the digits distributed over physical heads. -/
def headTapeRadixSum (b m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (f j*b^j)

/-- Isolate the least significant digit and shift the remaining
digits by one place (Theorem 6). -/
theorem headTapeRadixSum_succ (b m : ℕ) (f : ℕ → ℕ) :
    headTapeRadixSum b (m+1) f =
      f 0 + b*headTapeRadixSum b m (fun j => f (j+1)) := by
  have hs :
      (∑ j ∈ Finset.range m, (f (j+1)*b^(j+1))) =
        b*(∑ j ∈ Finset.range m, (f (j+1)*b^j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  unfold headTapeRadixSum
  rw [Finset.sum_range_succ',hs,pow_zero,Nat.mul_one]
  exact Nat.add_comm _ _

/-- A finite radix sum only depends on its in-range digits. -/
theorem headTapeRadixSum_congr (b m : ℕ) (f u : ℕ → ℕ)
    (h : ∀ j < m, f j = u j) :
    headTapeRadixSum b m f = headTapeRadixSum b m u := by
  unfold headTapeRadixSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

/-- A vector of m digits strictly below b represents a number
strictly below b^m (Theorem 6). -/
theorem headTapeRadixSum_lt (b m : ℕ) (_hb : 0 < b) (f : ℕ → ℕ)
    (h : ∀ j < m, f j < b) : headTapeRadixSum b m f < b^m := by
  induction m generalizing f with
  | zero => simp [headTapeRadixSum]
  | succ m ih =>
      have hlow := h 0 (Nat.succ_pos m)
      have htail := ih (fun j => f (j+1)) (fun j hj => h (j+1) (Nat.succ_lt_succ hj))
      have hm := Nat.mul_le_mul_left b (Nat.succ_le_of_lt htail)
      rw [Nat.mul_succ] at hm
      rw [headTapeRadixSum_succ,pow_succ,Nat.mul_comm (b^m) b]
      omega

/-- Successive Euclidean divisions extract the base-b digits,
starting at the least significant digit. -/
def headTapeDigit (b : ℕ) : ℕ → ℕ → ℕ
  | v, 0 => v % b
  | v, j+1 => headTapeDigit b (v/b) j

/-- Each radix digit fits in a single physical head. -/
theorem headTapeDigit_lt (b v j : ℕ) (hb : 0 < b) :
    headTapeDigit b v j < b := by
  induction j generalizing v with
  | zero => exact Nat.mod_lt _ hb
  | succ j ih => exact ih (v/b)

/-- Radix expansion of a bounded value by exactly d digits
(Theorem 6). -/
theorem headTapeDigit_sum (b d v : ℕ) (hb : 0 < b) (hv : v < b^d) :
    headTapeRadixSum b d (headTapeDigit b v) = v := by
  induction d generalizing v with
  | zero =>
      have hv' : v < 1 := by simpa only [pow_zero] using hv
      have hz : v = 0 := by omega
      simp [headTapeRadixSum,hz]
  | succ d ih =>
      have hq : v/b < b^d :=
        (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hv)
      rw [headTapeRadixSum_succ]
      change v%b+b*headTapeRadixSum b d (headTapeDigit b (v/b)) = v
      rw [ih (v/b) hq]
      exact Nat.mod_add_div v b

/-- Theorem 6: the alphabet-radix stack bound is dominated by a
polynomial in the input length. The bound holds also on epsilon. -/
theorem headTapePowerBound (n c g : ℕ) :
    g^(c*Logspace.logBound n) ≤ (n+2)^(c*g) := by
  have hg : g ≤ (2 : ℕ)^g := Nat.le_of_lt Nat.lt_two_pow_self
  have hl : (2 : ℕ)^Logspace.logBound n ≤ n+2 :=
    Nat.pow_log_le_self 2 (by omega)
  calc
    g^(c*Logspace.logBound n) ≤ (2^g)^(c*Logspace.logBound n) :=
      Nat.pow_le_pow_left hg _
    _ = (2^Logspace.logBound n)^(c*g) := by
      have he : g*(c*Logspace.logBound n) = Logspace.logBound n*(c*g) := by ring
      calc
        (2^g)^(c*Logspace.logBound n) = (2 : ℕ)^(g*(c*Logspace.logBound n)) :=
          (Nat.pow_mul _ _ _).symm
        _ = (2 : ℕ)^(Logspace.logBound n*(c*g)) :=
          congrArg (fun j : ℕ => (2 : ℕ)^j) he
        _ = (2^Logspace.logBound n)^(c*g) := Nat.pow_mul _ _ _
    _ ≤ (n+2)^(c*g) := Nat.pow_le_pow_left hl _

/-- The extra digit makes the capacity strictly larger than the
entire stack-value bound (Theorem 6). -/
theorem headTapeCapacityBound (n c g : ℕ) :
    g^(c*Logspace.logBound n) < headCap n (c*g+1) := by
  have hp : 0 < (n+2)^(c*g) := Nat.pow_pos (by omega)
  refine lt_of_le_of_lt (headTapePowerBound n c g) ?_
  unfold headCap
  rw [pow_succ]
  calc
    (n+2)^(c*g) < (n+2)^(c*g)*2 := by omega
    _ ≤ (n+2)^(c*g)*(n+2) := Nat.mul_le_mul_left _ (by omega)

/-- The left stack fits below the alphabet-radix space bound. -/
theorem headTapeLeftBound {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (z : M.Config) (s : ℕ) (hh : z.workHead < s) :
    headLeftValue C z < g^s := by
  have hg : 1 < g := C.two_le
  have hb := headTapeRadixSum_lt g z.workHead (Nat.zero_lt_of_lt hg)
    (fun j => (C.encode (z.tape (z.workHead-1-j))).val)
    (fun j _ => (C.encode (z.tape (z.workHead-1-j))).isLt)
  exact hb.trans_le (Nat.pow_le_pow_of_le hg hh.le)

/-- The right stack has at most s digits, irrespective of trailing
zeros in the blank support. -/
theorem headTapeRightBound {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (z : M.Config) (s : ℕ) :
    headRightValue C s z < g^s := by
  have hg : 1 < g := C.two_le
  have hb := headTapeRadixSum_lt g (s-(z.workHead+1)) (Nat.zero_lt_of_lt hg)
    (fun j => (C.encode (z.tape (z.workHead+1+j))).val)
    (fun j _ => (C.encode (z.tape (z.workHead+1+j))).isLt)
  exact hb.trans_le (Nat.pow_le_pow_of_le hg (Nat.sub_le _ _))

/-- Even the numeric work-head index fits below the same bound.
The inequality s < 2^s avoids a separate estimate on logBound. -/
theorem headTapeWorkBound {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (z : M.Config) (s : ℕ) (hh : z.workHead < s) :
    z.workHead < g^s := by
  have hp : s < (2 : ℕ)^s := Nat.lt_two_pow_self
  exact (hh.trans hp).trans_le (Nat.pow_le_pow_left C.two_le s)

/-- Assign digits to all physical heads. Disjointness makes the
requirements consistent; coverage supplies an assignment at each
index (Theorem 6). -/
theorem headTapePositions {k d n : ℕ} (L : HeadStackLayout k d)
    (b : Fin (n+2)) (digits : HeadStackRegister → Fin d → Fin (n+2)) :
    ∃ p : HeadPos k n, p L.input = b ∧
      ∀ r j, p (L.reg r j) = digits r j := by
  classical
  have hex (i : Fin k) : ∃ a : Fin (n+2),
      (i = L.input → a = b) ∧
        ∀ r j, L.reg r j = i → a = digits r j := by
    rcases L.covers i with hi | ⟨r,j,hj⟩
    · refine ⟨b,fun _ => rfl,?_⟩
      intro r j hr
      exact (L.input_apart r j (hi.symm.trans hr.symm)).elim
    · refine ⟨digits r j,?_,?_⟩
      · intro hi
        exact (L.input_apart r j (hi.symm.trans hj.symm)).elim
      · intro s l hs
        have he : L.reg r j = L.reg s l := hj.trans hs.symm
        by_cases h : r = s
        · subst s
          have hjl := (L.reg r).injective he
          subst l
          rfl
        · exact (L.apart r s h j l he).elim
  let p : HeadPos k n := fun i => Classical.choose (hex i)
  exact ⟨p,(Classical.choose_spec (hex L.input)).1 rfl,
    fun r j => (Classical.choose_spec (hex (L.reg r j))).2 r j rfl⟩

/-- Represent simultaneously one bounded value per register and a
specified input-head position (Theorem 6). -/
theorem headTapeRegisterValues {k d n : ℕ} (L : HeadStackLayout k d)
    (b : Fin (n+2)) (V : HeadStackRegister → ℕ)
    (hv : ∀ r, V r < headCap n d) :
    ∃ p : HeadPos k n, p L.input = b ∧
      ∀ r, headRegValue (L.reg r) p = V r := by
  let digits (r : HeadStackRegister) (j : Fin d) : Fin (n+2) :=
    ⟨headTapeDigit (n+2) (V r) j.val,headTapeDigit_lt _ _ _ (by omega)⟩
  obtain ⟨p,hi,hd⟩ := headTapePositions L b digits
  refine ⟨p,hi,?_⟩
  intro r
  unfold headRegValue
  calc
    (∑ j : Fin d, ((p (L.reg r j)).val*(n+2)^j.val)) =
        ∑ j : Fin d, (headTapeDigit (n+2) (V r) j.val*(n+2)^j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hd r j]
    _ = headTapeRadixSum (n+2) d (headTapeDigit (n+2) (V r)) := by
      unfold headTapeRadixSum
      exact Fin.sum_univ_eq_sum_range (fun j => headTapeDigit (n+2) (V r) j*(n+2)^j) d
    _ = V r := headTapeDigit_sum _ _ _ (by omega) (hv r)

/-- Theorem 6: every reachable bounded-space configuration has
the prescribed boundary representation, with a zero temporary
register and the currently scanned symbol in finite control. -/
theorem headRepresentable_holds : HeadRepresentableStatement := by
  intro M c g k _hc C L hs w t z hr
  let s := c*Logspace.logBound w.length
  obtain ⟨hi,hh,hblank⟩ := headReachableSupport_holds M c hs w t z hr
  let V : HeadStackRegister → ℕ := fun
    | .work => z.workHead
    | .leftStack => headLeftValue C z
    | .rightStack => headRightValue C s z
    | .temp => 0
  have hc : g^s < headCap w.length (c*g+1) :=
    headTapeCapacityBound w.length c g
  have hV : ∀ r, V r < headCap w.length (c*g+1) := by
    intro r
    cases r with
    | work => exact (headTapeWorkBound C z s hh).trans hc
    | leftStack => exact (headTapeLeftBound C z s hh).trans hc
    | rightStack => exact (headTapeRightBound C z s).trans hc
    | temp => exact (Nat.zero_le (g^s)).trans_lt hc
  obtain ⟨p,hp,hreg⟩ := headTapeRegisterValues L ⟨z.inputHead,hi⟩ V hV
  refine ⟨p,hi,hh,hblank,rfl,?_,hreg .work,hreg .leftStack,hreg .rightStack,hreg .temp⟩
  exact congrArg (fun i : Fin (w.length+2) => i.val) hp

end Agafonov.Holzer
