import Agafonov.Kamae1973.ReturnGapWords
import Mathlib.Order.LiminfLimsup

/-!
# Zero strings and return-gap tails

Finite left and right cylinder marginalization gives the non-escape
estimates for binary return words. The arguments are the finite-block
form of Kamae (1973), Lemma 4.2, equation (4.14).
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- Append zeros to a completed binary return word. -/
noncomputable def returnGapRightTailWord {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    Fin (returnGapWordLength d + R) → Bool := by
  classical
  exact fun i =>
    decide (∃ t : Fin (m + 1),
      i.val = returnGapPrefix d t)

/-- Prepend zeros to a completed binary return word. -/
noncomputable def returnGapLeftTailWord {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    Fin (R + returnGapWordLength d) → Bool := by
  classical
  exact fun i =>
    decide (∃ t : Fin (m + 1),
      i.val = R + returnGapPrefix d t)

/-- The mass of a completed return word followed by R zeros. -/
noncomputable def returnGapRightTailMass
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) : ℝ :=
  μ.law (returnGapWordLength d + R)
    (returnGapRightTailWord d R)

/-- The mass of R zeros followed by a completed return word. -/
noncomputable def returnGapLeftTailMass
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) : ℝ :=
  μ.law (R + returnGapWordLength d)
    (returnGapLeftTailWord d R)

/-- Mass of the all-zero cylinder of length R. -/
def returnAllZeroMass (μ : BlockFamily Bool) (R : ℕ) : ℝ :=
  μ.law R (fun _ => false)

/-- Mass of one followed by R zeros. -/
def returnOneThenZerosMass (μ : BlockFamily Bool) (R : ℕ) : ℝ :=
  μ.law (R + 1) (fun i => decide (i.val = 0))

/-- Mass of R zeros followed by one. -/
def returnZerosThenOneMass (μ : BlockFamily Bool) (R : ℕ) : ℝ :=
  μ.law (R + 1) (fun i => decide (i.val = R))

private theorem returnTailPrefix_lt {m : ℕ}
    (d : ReturnGapTuple m) (t : Fin (m + 1)) :
    returnGapPrefix d t < returnGapWordLength d := by
  unfold returnGapPrefix returnGapWordLength
  have hsum :
      (∑ i : Fin m, if i.val < t.val then d i + 1 else 0) ≤
        ∑ i : Fin m, (d i + 1) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  omega

private theorem returnRightTail_early {m : ℕ}
    (d : ReturnGapTuple m) (R i : ℕ)
    (hi : i < returnGapWordLength d) :
    returnGapRightTailWord d R
        ⟨i, by have := returnGapWordLength_pos d; omega⟩ =
      returnGapWord d ⟨i, hi⟩ := by
  rfl

private theorem returnRightTail_late {m : ℕ}
    (d : ReturnGapTuple m) (R i : ℕ)
    (hlo : returnGapWordLength d ≤ i)
    (hi : i < returnGapWordLength d + R) :
    returnGapRightTailWord d R ⟨i, hi⟩ = false := by
  classical
  have hno : ¬ ∃ t : Fin (m + 1), i = returnGapPrefix d t := by
    rintro ⟨t, ht⟩
    have hb := returnTailPrefix_lt d t
    omega
  simp [returnGapRightTailWord, hno]

private theorem returnLeftTail_early {m : ℕ}
    (d : ReturnGapTuple m) (R i : ℕ)
    (hi : i < R) :
    returnGapLeftTailWord d R
        ⟨i, by have := returnGapWordLength_pos d; omega⟩ =
      false := by
  classical
  have hno : ¬ ∃ t : Fin (m + 1),
      i = R + returnGapPrefix d t := by
    rintro ⟨t, ht⟩
    omega
  simp [returnGapLeftTailWord, hno]

private theorem returnLeftTail_late {m : ℕ}
    (d : ReturnGapTuple m) (R i : ℕ)
    (hlo : R ≤ i) (hi : i < R + returnGapWordLength d) :
    returnGapLeftTailWord d R ⟨i, hi⟩ =
      returnGapWord d ⟨i - R, by omega⟩ := by
  classical
  have hiff :
      (∃ t : Fin (m + 1), i = R + returnGapPrefix d t) ↔
        (∃ t : Fin (m + 1), i - R = returnGapPrefix d t) := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by omega⟩
  by_cases h : ∃ t : Fin (m + 1), i = R + returnGapPrefix d t
  · have h' := hiff.mp h
    simp [returnGapLeftTailWord, returnGapWord, h, h']
  · have h' : ¬ ∃ t : Fin (m + 1),
        i - R = returnGapPrefix d t :=
      fun ht => h (hiff.mpr ht)
    simp [returnGapLeftTailWord, returnGapWord, h, h']

/-- The right tail is exactly the completed return word with R appended zeros.
Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnGapRightTailWord_list {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    List.ofFn (returnGapRightTailWord d R) =
      List.ofFn (returnGapWord d) ++ List.replicate R false := by
  classical
  apply List.ext_getElem
  · simp [List.length_append]
  · intro i hi hj
    have hnew : i < returnGapWordLength d + R := by
      simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn]
    by_cases hearly : i < returnGapWordLength d
    · have hw := returnRightTail_early d R i hearly
      have hrhs :
          (List.ofFn (returnGapWord d) ++ List.replicate R false)[i] =
            returnGapWord d ⟨i, hearly⟩ := by
        simp [hearly, List.length_ofFn]
      exact hw.trans hrhs.symm
    · have hlo : returnGapWordLength d ≤ i := by omega
      have hw := returnRightTail_late d R i hlo hnew
      have hrhs :
          (List.ofFn (returnGapWord d) ++ List.replicate R false)[i] =
            false := by
        simp [List.getElem_append, hearly, List.length_ofFn]
      exact hw.trans hrhs.symm

/-- The left tail is exactly R zeros followed by the completed return word.
Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnGapLeftTailWord_list {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    List.ofFn (returnGapLeftTailWord d R) =
      List.replicate R false ++ List.ofFn (returnGapWord d) := by
  classical
  apply List.ext_getElem
  · simp [List.length_append]
  · intro i hi hj
    have hnew : i < R + returnGapWordLength d := by
      simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn]
    by_cases hearly : i < R
    · have hw := returnLeftTail_early d R i hearly
      have hrhs :
          (List.replicate R false ++ List.ofFn (returnGapWord d))[i] =
            false := by
        simp [hearly]
      exact hw.trans hrhs.symm
    · have hlo : R ≤ i := by omega
      have hi' : i - R < returnGapWordLength d := by omega
      have hw := returnLeftTail_late d R i hlo hnew
      have hrhs :
          (List.replicate R false ++ List.ofFn (returnGapWord d))[i] =
            returnGapWord d ⟨i - R, hi'⟩ := by
        simp [List.getElem_append, hearly]
      exact hw.trans hrhs.symm

private theorem returnConstFalse_cons (R : ℕ) :
    Fin.cons false (fun _ : Fin R => false) =
      (fun _ : Fin (R + 1) => false) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem returnInitialOne_cons (R : ℕ) :
    Fin.cons true (fun _ : Fin R => false) =
      (fun i : Fin (R + 1) => decide (i.val = 0)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem returnConstFalse_snoc (R : ℕ) :
    Fin.snoc (fun _ : Fin R => false) false =
      (fun _ : Fin (R + 1) => false) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem returnFinalOne_snoc (R : ℕ) :
    Fin.snoc (fun _ : Fin R => false) true =
      (fun i : Fin (R + 1) => decide (i.val = R)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Nat.ne_of_lt j.isLt]

/-- The probabilities of all-zero cylinders decrease with length.
Kamae (1973), equation (4.14). -/
theorem returnAllZeroMass_antitone (μ : BlockFamily Bool) :
    Antitone (returnAllZeroMass μ) := by
  apply antitone_nat_of_succ_le
  intro R
  have hsplit := μ.prefix_consistent R (fun _ : Fin R => false)
  have hsum :
      μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) false) +
        μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) true) =
          μ.law R (fun _ : Fin R => false) := by
    simpa [Fintype.sum_bool, add_comm] using hsplit
  have hnonneg :
      0 ≤ μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) true) :=
    μ.nonneg _ _
  have hle :
      μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) false) ≤
        μ.law R (fun _ : Fin R => false) := by
    calc
      μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) false) ≤
          μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) false) +
            μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) true) :=
        le_add_of_nonneg_right hnonneg
      _ = μ.law R (fun _ : Fin R => false) := hsum
  simpa [returnAllZeroMass, returnConstFalse_snoc] using hle

/-- The mass of 1 followed by R zeros is a successive zero-cylinder
difference. Kamae (1973), equation (4.14). -/
theorem returnOneThenZeros_eq_sub (μ : BlockFamily Bool)
    (R : ℕ) :
    returnOneThenZerosMass μ R =
      returnAllZeroMass μ R - returnAllZeroMass μ (R + 1) := by
  have hsplit := μ.shift_invariant R (fun _ : Fin R => false)
  have hsum :
      μ.law (R + 1) (Fin.cons false (fun _ : Fin R => false)) +
        μ.law (R + 1) (Fin.cons true (fun _ : Fin R => false)) =
          μ.law R (fun _ : Fin R => false) := by
    simpa [Fintype.sum_bool, add_comm] using hsplit
  have hresult :
      returnAllZeroMass μ (R + 1) + returnOneThenZerosMass μ R =
        returnAllZeroMass μ R := by
    simpa [returnAllZeroMass, returnOneThenZerosMass,
      returnConstFalse_cons, returnInitialOne_cons] using hsum
  exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hresult)

/-- The mass of R zeros followed by 1 is the same successive
zero-cylinder difference. Kamae (1973), equation (4.14). -/
theorem returnZerosThenOne_eq_sub (μ : BlockFamily Bool)
    (R : ℕ) :
    returnZerosThenOneMass μ R =
      returnAllZeroMass μ R - returnAllZeroMass μ (R + 1) := by
  have hsplit := μ.prefix_consistent R (fun _ : Fin R => false)
  have hsum :
      μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) false) +
        μ.law (R + 1) (Fin.snoc (fun _ : Fin R => false) true) =
          μ.law R (fun _ : Fin R => false) := by
    simpa [Fintype.sum_bool, add_comm] using hsplit
  have hresult :
      returnAllZeroMass μ (R + 1) + returnZerosThenOneMass μ R =
        returnAllZeroMass μ R := by
    simpa [returnAllZeroMass, returnZerosThenOneMass,
      returnConstFalse_snoc, returnFinalOne_snoc] using hsum
  exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hresult)

private theorem returnZeroMass_tendsto_difference (μ : BlockFamily Bool) :
    Tendsto
      (fun R => returnAllZeroMass μ R - returnAllZeroMass μ (R + 1))
      atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range (returnAllZeroMass μ)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨R, rfl⟩
    exact μ.nonneg R (fun _ => false)
  have ht :
      Tendsto (returnAllZeroMass μ) atTop
        (𝓝 (⨅ R : ℕ, returnAllZeroMass μ R)) :=
    tendsto_atTop_ciInf (returnAllZeroMass_antitone μ) hbdd
  have ht' :
      Tendsto (fun R : ℕ => returnAllZeroMass μ (R + 1)) atTop
        (𝓝 (⨅ R : ℕ, returnAllZeroMass μ R)) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hdiff := ht.sub ht'
  simpa only [sub_self] using hdiff

/-- The finite cylinder 1 0^R has mass tending to zero.
Kamae (1973), equation (4.14). -/
theorem returnOneThenZeros_tendsto_zero (μ : BlockFamily Bool) :
    Tendsto (returnOneThenZerosMass μ) atTop (𝓝 0) := by
  have hfun : returnOneThenZerosMass μ =
      fun R => returnAllZeroMass μ R - returnAllZeroMass μ (R + 1) :=
    funext (returnOneThenZeros_eq_sub μ)
  rw [hfun]
  exact returnZeroMass_tendsto_difference μ

/-- The finite cylinder 0^R 1 has mass tending to zero.
Kamae (1973), equation (4.14). -/
theorem returnZerosThenOne_tendsto_zero (μ : BlockFamily Bool) :
    Tendsto (returnZerosThenOneMass μ) atTop (𝓝 0) := by
  have hfun : returnZerosThenOneMass μ =
      fun R => returnAllZeroMass μ R - returnAllZeroMass μ (R + 1) :=
    funext (returnZerosThenOne_eq_sub μ)
  rw [hfun]
  exact returnZeroMass_tendsto_difference μ

private theorem returnLaw_drop_first
    (μ : BlockFamily Bool) {n : ℕ} (u : Fin (n + 1) → Bool) :
    μ.law (n + 1) u ≤ μ.law n (fun i => u i.succ) := by
  classical
  let v : Fin n → Bool := fun i => u i.succ
  have hu : u = Fin.cons (u 0) v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [v]
    · simp [v]
  calc
    μ.law (n + 1) u =
        μ.law (n + 1) (Fin.cons (u 0) v) :=
      congrArg (μ.law (n + 1)) hu
    _ ≤ ∑ b : Bool, μ.law (n + 1) (Fin.cons b v) :=
      Finset.single_le_sum (f := fun b => μ.law (n + 1) (Fin.cons b v))
        (fun b _ => μ.nonneg _ _) (Finset.mem_univ _)
    _ = μ.law n v := μ.shift_invariant n v

private theorem returnLaw_drop_last
    (μ : BlockFamily Bool) {n : ℕ} (u : Fin (n + 1) → Bool) :
    μ.law (n + 1) u ≤ μ.law n (fun i => u i.castSucc) := by
  classical
  let v : Fin n → Bool := fun i => u i.castSucc
  have hu : u = Fin.snoc v (u (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [v]
    · simp [v]
  calc
    μ.law (n + 1) u =
        μ.law (n + 1) (Fin.snoc v (u (Fin.last n))) :=
      congrArg (μ.law (n + 1)) hu
    _ ≤ ∑ b : Bool, μ.law (n + 1) (Fin.snoc v b) :=
      Finset.single_le_sum (f := fun b => μ.law (n + 1) (Fin.snoc v b))
        (fun b _ => μ.nonneg _ _) (Finset.mem_univ _)
    _ = μ.law n v := μ.prefix_consistent n v

private theorem returnLaw_le_suffix
    (μ : BlockFamily Bool) (n extra : ℕ)
    (u : Fin (n + extra) → Bool) :
    μ.law (n + extra) u ≤
      μ.law n (fun i => u ⟨extra + i.val, by omega⟩) := by
  induction extra with
  | zero =>
      change μ.law n u ≤ μ.law n (fun i => u ⟨0 + i.val, by omega⟩)
      have heq : (fun i : Fin n => u ⟨0 + i.val, by omega⟩) = u := by
        funext i
        apply congrArg u
        apply Fin.ext
        simp
      rw [heq]
  | succ extra ih =>
      let v : Fin (n + extra) → Bool := fun i => u i.succ
      have hstep :
          μ.law (n + (extra + 1)) u ≤ μ.law (n + extra) v := by
        change μ.law ((n + extra) + 1) u ≤ μ.law (n + extra) v
        exact returnLaw_drop_first μ u
      have hrec := ih v
      have hfun :
          (fun i : Fin n => v ⟨extra + i.val, by omega⟩) =
            (fun i : Fin n => u ⟨extra + 1 + i.val, by omega⟩) := by
        funext i
        apply congrArg u
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [hfun] at hrec
      exact hstep.trans hrec

private theorem returnLaw_le_prefix
    (μ : BlockFamily Bool) (n extra : ℕ)
    (u : Fin (n + extra) → Bool) :
    μ.law (n + extra) u ≤
      μ.law n (fun i => u ⟨i.val, by omega⟩) := by
  induction extra with
  | zero =>
      change μ.law n u ≤ μ.law n (fun i => u ⟨i.val, by omega⟩)
      have heq : (fun i : Fin n => u ⟨i.val, by omega⟩) = u := by
        funext i
        apply congrArg u
        apply Fin.ext
        rfl
      rw [heq]
  | succ extra ih =>
      let v : Fin (n + extra) → Bool := fun i => u i.castSucc
      have hstep :
          μ.law (n + (extra + 1)) u ≤ μ.law (n + extra) v := by
        change μ.law ((n + extra) + 1) u ≤ μ.law (n + extra) v
        exact returnLaw_drop_last μ u
      have hrec := ih v
      have hfun :
          (fun i : Fin n => v ⟨i.val, by omega⟩) =
            (fun i : Fin n => u ⟨i.val, by omega⟩) := by
        funext i
        rfl
      rw [hfun] at hrec
      exact hstep.trans hrec

private theorem returnLaw_cast
    (μ : BlockFamily Bool) {a b : ℕ}
    (hab : a = b) (u : Fin a → Bool) :
    μ.law a u =
      μ.law b (fun i => u (Fin.cast hab.symm i)) := by
  cases hab
  rfl

private theorem returnRightTail_suffix_one {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) (i : Fin (R + 1)) :
    returnGapRightTailWord d R
        ⟨returnGapWordLength d - 1 + i.val, by
          have := returnGapWordLength_pos d
          omega⟩ =
      decide (i.val = 0) := by
  classical
  by_cases hi : i.val = 0
  · have hpos := returnGapWordLength_pos d
    have hlast := returnGapPrefix_last d
    have hex : ∃ t : Fin (m + 1),
        returnGapWordLength d - 1 = returnGapPrefix d t :=
      ⟨Fin.last m, by omega⟩
    simp [returnGapRightTailWord, hi, hex]
  · have hno : ¬ ∃ t : Fin (m + 1),
        returnGapWordLength d - 1 + i.val = returnGapPrefix d t := by
      rintro ⟨t, ht⟩
      have hpos := returnGapWordLength_pos d
      have hb := returnTailPrefix_lt d t
      have hipos : 0 < i.val := by omega
      omega
    simp [returnGapRightTailWord, hi, hno]

private theorem returnLeftTail_prefix_one {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) (i : Fin (R + 1)) :
    returnGapLeftTailWord d R
        ⟨i.val, by have := returnGapWordLength_pos d; omega⟩ =
      decide (i.val = R) := by
  classical
  by_cases hi : i.val = R
  · have hex : ∃ t : Fin (m + 1), returnGapPrefix d t = 0 :=
      ⟨0, by simp [returnGapPrefix]⟩
    simp [returnGapLeftTailWord, hi, hex]
  · have hno : ¬ ∃ t : Fin (m + 1),
        i.val = R + returnGapPrefix d t := by
      rintro ⟨t, ht⟩
      omega
    simp [returnGapLeftTailWord, hi, hno]

/-- A right tail is dominated by the cylinder beginning at its final
one and followed by R zeros. Kamae (1973), Lemma 4.2, (4.14). -/
theorem returnGapRightTail_le (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    0 ≤ returnGapRightTailMass μ d R ∧
      returnGapRightTailMass μ d R ≤
        returnOneThenZerosMass μ R := by
  let ℓ := returnGapWordLength d
  have hpos : 0 < ℓ := returnGapWordLength_pos d
  have hlen : ℓ + R = (R + 1) + (ℓ - 1) := by omega
  let u : Fin ((R + 1) + (ℓ - 1)) → Bool :=
    fun i => returnGapRightTailWord d R (Fin.cast hlen.symm i)
  have hcast :
      μ.law (ℓ + R) (returnGapRightTailWord d R) =
        μ.law ((R + 1) + (ℓ - 1)) u := by
    exact returnLaw_cast μ hlen (returnGapRightTailWord d R)
  have hbound := returnLaw_le_suffix μ (R + 1) (ℓ - 1) u
  have hsuffix :
      (fun i : Fin (R + 1) =>
        u ⟨ℓ - 1 + i.val, by omega⟩) =
          (fun i : Fin (R + 1) => decide (i.val = 0)) := by
    funext i
    change returnGapRightTailWord d R
      ⟨returnGapWordLength d - 1 + i.val, by omega⟩ =
        decide (i.val = 0)
    exact returnRightTail_suffix_one d R i
  refine ⟨μ.nonneg _ _, ?_⟩
  calc
    returnGapRightTailMass μ d R =
        μ.law ((R + 1) + (ℓ - 1)) u := hcast
    _ ≤ μ.law (R + 1)
        (fun i => u ⟨ℓ - 1 + i.val, by omega⟩) := hbound
    _ = returnOneThenZerosMass μ R := by
      rw [hsuffix]
      rfl

/-- A left tail is dominated by R zeros followed by its initial one.
Kamae (1973), Lemma 4.2, (4.14). -/
theorem returnGapLeftTail_le (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    0 ≤ returnGapLeftTailMass μ d R ∧
      returnGapLeftTailMass μ d R ≤
        returnZerosThenOneMass μ R := by
  let ℓ := returnGapWordLength d
  have hpos : 0 < ℓ := returnGapWordLength_pos d
  have hlen : R + ℓ = (R + 1) + (ℓ - 1) := by omega
  let u : Fin ((R + 1) + (ℓ - 1)) → Bool :=
    fun i => returnGapLeftTailWord d R (Fin.cast hlen.symm i)
  have hcast :
      μ.law (R + ℓ) (returnGapLeftTailWord d R) =
        μ.law ((R + 1) + (ℓ - 1)) u := by
    exact returnLaw_cast μ hlen (returnGapLeftTailWord d R)
  have hbound := returnLaw_le_prefix μ (R + 1) (ℓ - 1) u
  have hprefix :
      (fun i : Fin (R + 1) =>
        u ⟨i.val, by omega⟩) =
          (fun i : Fin (R + 1) => decide (i.val = R)) := by
    funext i
    change returnGapLeftTailWord d R
      ⟨i.val, by omega⟩ = decide (i.val = R)
    exact returnLeftTail_prefix_one d R i
  refine ⟨μ.nonneg _ _, ?_⟩
  calc
    returnGapLeftTailMass μ d R =
        μ.law ((R + 1) + (ℓ - 1)) u := hcast
    _ ≤ μ.law (R + 1)
        (fun i => u ⟨i.val, by omega⟩) := hbound
    _ = returnZerosThenOneMass μ R := by
      rw [hprefix]
      rfl

/-- The probability of an infinite forward gap after a prescribed
completed return word is zero. Kamae (1973), Lemma 4.2, (4.14). -/
theorem returnGapRightTail_tendsto_zero (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    Tendsto (fun R => returnGapRightTailMass μ d R)
      atTop (𝓝 0) := by
  have hlo :
      ∀ R, 0 ≤ returnGapRightTailMass μ d R :=
    fun R => (returnGapRightTail_le μ d R).1
  have hhi :
      ∀ R, returnGapRightTailMass μ d R ≤
        returnOneThenZerosMass μ R :=
    fun R => (returnGapRightTail_le μ d R).2
  exact squeeze_zero hlo hhi (returnOneThenZeros_tendsto_zero μ)

/-- The probability of an infinite backward gap before a prescribed
completed return word is zero. Kamae (1973), Lemma 4.2, (4.14). -/
theorem returnGapLeftTail_tendsto_zero (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    Tendsto (fun R => returnGapLeftTailMass μ d R)
      atTop (𝓝 0) := by
  have hlo :
      ∀ R, 0 ≤ returnGapLeftTailMass μ d R :=
    fun R => (returnGapLeftTail_le μ d R).1
  have hhi :
      ∀ R, returnGapLeftTailMass μ d R ≤
        returnZerosThenOneMass μ R :=
    fun R => (returnGapLeftTail_le μ d R).2
  exact squeeze_zero hlo hhi (returnZerosThenOne_tendsto_zero μ)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnGapRightTailWord_list
#print axioms Agafonov.Kamae1973.returnGapLeftTailWord_list
#print axioms Agafonov.Kamae1973.returnAllZeroMass_antitone
#print axioms Agafonov.Kamae1973.returnOneThenZeros_eq_sub
#print axioms Agafonov.Kamae1973.returnZerosThenOne_eq_sub
#print axioms Agafonov.Kamae1973.returnOneThenZeros_tendsto_zero
#print axioms Agafonov.Kamae1973.returnZerosThenOne_tendsto_zero
#print axioms Agafonov.Kamae1973.returnGapRightTail_le
#print axioms Agafonov.Kamae1973.returnGapLeftTail_le
#print axioms Agafonov.Kamae1973.returnGapRightTail_tendsto_zero
#print axioms Agafonov.Kamae1973.returnGapLeftTail_tendsto_zero
