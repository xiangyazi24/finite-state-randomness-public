import Agafonov.Wall1949.WallGreedyCycle
import Agafonov.Wall1949.WallDigitExtraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# The periodic greedy orbit

Wall, *Normal numbers* (1949), Section 4 after Theorem 9 and
Section 5. The finite greedy states are periodically extended
before taking their leading bits. Binary quotient and remainder
identities show that a cyclic length-n word encodes its starting
state, without assuming de Bruijn coverage.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

/-- Identify the positive-order greedy modulus with the corresponding
power of two. Wall (1949), Theorem 9. -/
private theorem wallOrbit_modulus (n : ℕ) (hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ]
      ring

/-- The actual periodic extension of the finite greedy cycle. It does
not continue the history-dependent greedy choice after the first return.
Wall (1949), Section 4, following Theorem 9. -/
def wallOrbitState (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : Fin (2 ^ n) :=
  Fin.cast (wallOrbit_modulus n hn)
    (wallGreedy n (j % (2 ^ n)))

private theorem wallOrbitState_val (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (wallOrbitState n hn j).val =
      (wallGreedy n (j % (2 ^ n))).val := rfl

private theorem wallOrbitState_zero (n : ℕ) (hn : 1 ≤ n) :
    (wallOrbitState n hn 0).val = 0 := by
  rw [wallOrbitState_val]
  simp only [Nat.zero_mod]
  rfl

/-- The periodic state is unchanged after one full cycle.
Wall (1949), Section 4, periodic continuation. -/
theorem wallOrbitState_periodic (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    wallOrbitState n hn (j + 2 ^ n) = wallOrbitState n hn j := by
  apply Fin.ext
  rw [wallOrbitState_val, wallOrbitState_val, Nat.add_mod_right]

/-- Every cyclic step shifts left and appends one bit, including the
closing edge from the half-modulus state to zero.
Wall (1949), Theorem 9 and its closing corollary. -/
theorem wallOrbitState_step (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ∃ b : Fin 2,
      (wallOrbitState n hn (j + 1)).val =
        (2 * (wallOrbitState n hn j).val + b.val) % (2 ^ n) := by
  let M : ℕ := 2 ^ n
  let t : ℕ := j % M
  have hmod : 2 * 2 ^ (n - 1) = M := wallOrbit_modulus n hn
  have hH : 0 < 2 ^ (n - 1) :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  have hMpos : 0 < M := by omega
  have hMone : 1 < M := by omega
  have ht : t < M := Nat.mod_lt j hMpos
  by_cases hbefore : t + 1 < M
  · have hindex : (j + 1) % M = t + 1 := by
      calc
        (j + 1) % M = (j % M + 1 % M) % M := Nat.add_mod j 1 M
        _ = t + 1 := by
          rw [Nat.mod_eq_of_lt hMone, Nat.mod_eq_of_lt hbefore]
    by_cases hc :
        wallOdd (2 ^ (n - 1)) (wallGreedy n t) ∈
          wallGreedyVisited n t
    · refine ⟨⟨0, by decide⟩, ?_⟩
      have hstep := wallGreedy_step_mod n t
      rw [if_pos hc] at hstep
      change (wallGreedy n ((j + 1) % M)).val =
        (2 * (wallGreedy n t).val + 0) % M
      rw [hindex]
      simpa only [Nat.add_zero, ← hmod] using hstep
    · refine ⟨⟨1, by decide⟩, ?_⟩
      have hstep := wallGreedy_step_mod n t
      rw [if_neg hc] at hstep
      change (wallGreedy n ((j + 1) % M)).val =
        (2 * (wallGreedy n t).val + 1) % M
      rw [hindex]
      simpa only [← hmod] using hstep
  · have hlast : t = M - 1 := by omega
    have hindex : (j + 1) % M = 0 := by
      calc
        (j + 1) % M = (j % M + 1 % M) % M := Nat.add_mod j 1 M
        _ = (t + 1) % M := by rw [Nat.mod_eq_of_lt hMone]
        _ = 0 := by
          rw [hlast, show M - 1 + 1 = M by omega, Nat.mod_self]
    refine ⟨⟨0, by decide⟩, ?_⟩
    change (wallGreedy n ((j + 1) % M)).val =
      (2 * (wallGreedy n t).val + 0) % M
    have hlastval : (wallGreedy n (M - 1)).val = 2 ^ (n - 1) := by
      simpa only [M] using wallGreedy_last n hn
    rw [hindex, hlast, hlastval]
    have hzero : (wallGreedy n 0).val = 0 := rfl
    rw [hzero, Nat.add_zero, ← hmod]
    simp

/-- The next state, divided by two, retains precisely the lower
n-1 bits of the preceding state. Wall (1949), Section 4. -/
private theorem wallOrbitState_low_step (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    (wallOrbitState n hn (j + 1)).val / 2 =
      (wallOrbitState n hn j).val % (2 ^ (n - 1)) := by
  obtain ⟨b, hb⟩ := wallOrbitState_step n hn j
  have hdiv :
      (2 * (wallOrbitState n hn j).val + b.val) / 2 =
        (wallOrbitState n hn j).val := by
    have hbnd := b.isLt
    omega
  calc
    (wallOrbitState n hn (j + 1)).val / 2 =
        ((2 * (wallOrbitState n hn j).val + b.val) % (2 ^ n)) / 2 := by
          rw [hb]
    _ =
        ((2 * (wallOrbitState n hn j).val + b.val) %
          (2 * 2 ^ (n - 1))) / 2 := by
          rw [wallOrbit_modulus n hn]
    _ =
        ((2 * (wallOrbitState n hn j).val + b.val) / 2) %
          (2 ^ (n - 1)) :=
      Nat.mod_mul_right_div_self _ 2 _
    _ = (wallOrbitState n hn j).val % (2 ^ (n - 1)) := by rw [hdiv]

/-- The k shifts retain the lowest n-k bits of the initial state,
after removing the k newly appended bits by division.
Wall (1949), Section 4, cyclic shift-register identity. -/
private theorem wallOrbitState_oldbits (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    ∀ k : ℕ, k ≤ n →
      (wallOrbitState n hn (j + k)).val / 2 ^ k =
        (wallOrbitState n hn j).val % 2 ^ (n - k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.add_zero, pow_zero, Nat.div_one, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt (wallOrbitState n hn j).isLt).symm
  | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hsplit : n - 1 = k + (n - 1 - k) := by omega
      have hp : 2 ^ (n - 1) = 2 ^ k * 2 ^ (n - 1 - k) := by
        calc
          2 ^ (n - 1) = 2 ^ (k + (n - 1 - k)) :=
            congrArg (fun e : ℕ => 2 ^ e) hsplit
          _ = 2 ^ k * 2 ^ (n - 1 - k) := by rw [pow_add]
      have hnext : n - k = (n - 1 - k) + 1 := by omega
      have hpow : 2 ^ (n - k) = 2 ^ (n - 1 - k) * 2 := by
        rw [hnext, pow_succ]
      have hrest : n - (k + 1) = n - 1 - k := by omega
      calc
        (wallOrbitState n hn (j + (k + 1))).val / 2 ^ (k + 1) =
            (wallOrbitState n hn ((j + k) + 1)).val / 2 / 2 ^ k := by
              rw [Nat.add_assoc, pow_succ, Nat.div_div_eq_div_mul]
              ac_rfl
        _ = ((wallOrbitState n hn (j + k)).val % (2 ^ (n - 1))) /
              2 ^ k := by
              rw [wallOrbitState_low_step n hn (j + k)]
        _ = ((wallOrbitState n hn (j + k)).val / 2 ^ k) %
              2 ^ (n - 1 - k) := by
              rw [hp, Nat.mod_mul_right_div_self]
        _ = ((wallOrbitState n hn j).val % 2 ^ (n - k)) %
              2 ^ (n - 1 - k) := by rw [ih (Nat.le_of_lt hk')]
        _ = (wallOrbitState n hn j).val % 2 ^ (n - (k + 1)) := by
              rw [hrest, hpow, Nat.mod_mul_right_mod]

/-- The leading binary digit after k shifts is the corresponding
bit of the original state, for k<n. Wall (1949), Section 4. -/
private theorem wallOrbitState_bit_of_shift (n : ℕ) (hn : 1 ≤ n)
    (j k : ℕ) (hk : k < n) :
    (wallOrbitState n hn (j + k)).val / 2 ^ (n - 1) =
      ((wallOrbitState n hn j).val / 2 ^ (n - 1 - k)) % 2 := by
  have hsplit : n - 1 = k + (n - 1 - k) := by omega
  have hp : 2 ^ (n - 1) = 2 ^ k * 2 ^ (n - 1 - k) := by
    calc
      2 ^ (n - 1) = 2 ^ (k + (n - 1 - k)) :=
        congrArg (fun e : ℕ => 2 ^ e) hsplit
      _ = 2 ^ k * 2 ^ (n - 1 - k) := by rw [pow_add]
  have hnext : n - k = (n - 1 - k) + 1 := by omega
  have hpow : 2 ^ (n - k) = 2 ^ (n - 1 - k) * 2 := by
    rw [hnext, pow_succ]
  calc
    (wallOrbitState n hn (j + k)).val / 2 ^ (n - 1) =
        ((wallOrbitState n hn (j + k)).val / 2 ^ k) /
          2 ^ (n - 1 - k) := by rw [hp, Nat.div_div_eq_div_mul]
    _ = ((wallOrbitState n hn j).val % 2 ^ (n - k)) /
          2 ^ (n - 1 - k) := by
            rw [wallOrbitState_oldbits n hn j k (Nat.le_of_lt hk)]
    _ = ((wallOrbitState n hn j).val / 2 ^ (n - 1 - k)) % 2 := by
          rw [hpow, Nat.mod_mul_right_div_self]

/-- The most-significant bit of a periodic greedy state.
Wall (1949), Section 4, periodic digit construction. -/
def wallCycleBit (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : Fin 2 :=
  ⟨(wallOrbitState n hn j).val / 2 ^ (n - 1), by
    have hp : 0 < 2 ^ (n - 1) :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    apply (Nat.div_lt_iff_lt_mul hp).2
    calc
      (wallOrbitState n hn j).val < 2 ^ n :=
        (wallOrbitState n hn j).isLt
      _ = 2 * 2 ^ (n - 1) := (wallOrbit_modulus n hn).symm⟩

/-- The periodic word's digits repeat after exactly the prescribed
period (not by continuing the old greedy record).
Wall (1949), Section 4. -/
theorem wallCycleBit_periodic (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    wallCycleBit n hn (j + 2 ^ n) = wallCycleBit n hn j := by
  apply Fin.ext
  change (wallOrbitState n hn (j + 2 ^ n)).val / 2 ^ (n - 1) =
    (wallOrbitState n hn j).val / 2 ^ (n - 1)
  rw [wallOrbitState_periodic]

/-- A natural number is the sum of its first n binary digits,
read from low to high, modulo 2^n.
Wall (1949), Section 4, binary window decoding. -/
private theorem wallBinary_sum_mod (a : ℕ) :
    ∀ n : ℕ,
      (∑ t ∈ Finset.range n, ((a / 2 ^ t) % 2) * 2 ^ t) =
        a % 2 ^ n := by
  intro n
  induction n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.mod_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      calc
        a % 2 ^ n + ((a / 2 ^ n) % 2) * 2 ^ n =
            a % (2 ^ n * 2) := by
              rw [Nat.mod_mul]
              ac_rfl
        _ = a % 2 ^ (n + 1) := by rw [pow_succ]

/-- The n consecutive leading bits at time j, including cyclic wrap,
encode exactly the periodic state at that time.
Wall (1949), Section 4 after Theorem 9; Section 5, de Bruijn cycles. -/
theorem wallCycle_window_index (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    wallWordIndex 2 n
      (fun t : Fin n => wallCycleBit n hn (j + t.val)) =
        (wallOrbitState n hn j).val := by
  have hconverted :
      wallWordIndex 2 n
        (fun t : Fin n => wallCycleBit n hn (j + t.val)) =
        (∑ t ∈ Finset.range n,
          (((wallOrbitState n hn j).val / 2 ^ t) % 2) * 2 ^ t) := by
    unfold wallWordIndex
    rw [Finset.sum_fin_eq_sum_range]
    conv_rhs =>
      rw [← Finset.sum_range_reflect
        (fun t => (((wallOrbitState n hn j).val / 2 ^ t) % 2) * 2 ^ t) n]
    apply Finset.sum_congr rfl
    intro t ht
    have htn : t < n := Finset.mem_range.mp ht
    have hbit := wallOrbitState_bit_of_shift n hn j t htn
    have hexp : n - (t + 1) = n - 1 - t := by omega
    simp only [dif_pos htn, hexp]
    change (wallOrbitState n hn (j + t)).val / 2 ^ (n - 1) *
        2 ^ (n - 1 - t) =
      (((wallOrbitState n hn j).val / 2 ^ (n - 1 - t)) % 2) *
        2 ^ (n - 1 - t)
    exact congrArg (fun a : ℕ => a * 2 ^ (n - 1 - t)) hbit
  rw [hconverted, wallBinary_sum_mod]
  exact Nat.mod_eq_of_lt (wallOrbitState n hn j).isLt

/-- A zero recurs in every period of the rooted cycle, so the
periodic digit series has no eventually-all-ones ambiguity.
Wall (1949), Section 4 and Section 5. -/
private theorem wallCycle_late_zero (n : ℕ) (hn : 1 ≤ n) :
    ∀ N : ℕ, ∃ j : ℕ,
      N ≤ j ∧ (wallCycleBit n hn j).val < 2 - 1 := by
  intro N
  let M : ℕ := 2 ^ n
  have hMpos : 0 < M := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hMone : 1 ≤ M := Nat.one_le_of_lt hMpos
  refine ⟨N * M, ?_, ?_⟩
  · calc
      N = N * 1 := by omega
      _ ≤ N * M := Nat.mul_le_mul_left N hMone
  · change (wallOrbitState n hn (N * M)).val / 2 ^ (n - 1) < 1
    rw [wallOrbitState_val]
    have hmod : (N * M) % (2 ^ n) = 0 := by
      change (N * M) % M = 0
      exact Nat.mul_mod_left N M
    rw [hmod]
    have hzero : (wallGreedy n 0).val = 0 := rfl
    rw [hzero]
    simp

/-- The real associated with Wall's rooted period is the
positional binary series with those cyclic digits.
Wall (1949), Section 4 after Theorem 9. -/
noncomputable def wallCycleReal (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  wallDigitsReal 2 (by decide) (wallCycleBit n hn)

/-- The canonical binary digits of the rooted periodic real
are exactly the periodic leading bits.
Wall (1949), Section 4, rational orbit construction. -/
theorem wallCycle_wallDigit (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    wallDigit 2 (by decide) (wallCycleReal n hn) j =
      wallCycleBit n hn j :=
  wallDigitsReal_digit 2 (by decide) (wallCycleBit n hn)
    (wallCycle_late_zero n hn) j

/-- The finite cyclic word is the initial dyadic cylinder of the
corresponding radix-two orbit point. This is the half-open
form of Wall's Section 4 interval statement. -/
theorem wallCycle_cylinder (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    WallCylinder 2 n
      (fun t : Fin n => wallCycleBit n hn (j + t.val))
      (wallCycleReal n hn * (2 : ℝ) ^ j) := by
  apply (wallWord_iff_cylinder 2 (by decide) (wallCycleReal n hn)
    j n (fun t : Fin n => wallCycleBit n hn (j + t.val))).mp
  intro t
  exact wallCycle_wallDigit n hn (j + t.val)

/-- The fraction of 2^j times the periodic real lies in the
half-open interval indexed by the greedy state.
Wall (1949), Section 4, orbit boxes. -/
theorem wallCycle_box (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ((wallOrbitState n hn j).val : ℝ) / (2 : ℝ) ^ n ≤
        Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) ∧
      Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) <
        (((wallOrbitState n hn j).val : ℝ) + 1) / (2 : ℝ) ^ n := by
  have h := wallCycle_cylinder n hn j
  change
    ((wallWordIndex 2 n (fun t : Fin n =>
        wallCycleBit n hn (j + t.val)) : ℝ) / (2 : ℝ) ^ n ≤
      Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j)) ∧
    (Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) <
      ((wallWordIndex 2 n (fun t : Fin n =>
        wallCycleBit n hn (j + t.val)) : ℝ) + 1) /
        (2 : ℝ) ^ n) at h
  rw [wallCycle_window_index n hn j] at h
  exact h

/-- The periodic real cannot be a dyadic rational. A dyadic
orbit is eventually integral, whereas every sufficiently late
period contains a state with strictly positive dyadic lower bound.
Wall (1949), Section 5, nonterminating rational orbit. -/
theorem wallCycle_not_dyadic (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℤ) (t : ℕ),
      wallCycleReal n hn ≠ (k : ℝ) / (2 : ℝ) ^ t := by
  intro k t heq
  let M : ℕ := 2 ^ n
  let j : ℕ := t * M + (M - 1)
  have hMpos : 0 < M := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hMone : 1 ≤ M := Nat.one_le_of_lt hMpos
  have hlastlt : M - 1 < M := by omega
  have hjge : t ≤ j := by
    have ht : t ≤ t * M := by
      calc
        t = t * 1 := by omega
        _ ≤ t * M := Nat.mul_le_mul_left t hMone
    dsimp [j]
    omega
  have hjmod : j % M = M - 1 := by
    dsimp [j]
    rw [Nat.add_mod, Nat.mul_mod_left,
      Nat.mod_eq_of_lt hlastlt]
    simp [Nat.mod_eq_of_lt hlastlt]
  have hstate :
      (wallOrbitState n hn j).val = 2 ^ (n - 1) := by
    rw [wallOrbitState_val]
    change (wallGreedy n (j % M)).val = 2 ^ (n - 1)
    rw [hjmod]
    simpa only [M] using wallGreedy_last n hn
  have hpow :
      (2 : ℝ) ^ j = (2 : ℝ) ^ t * (2 : ℝ) ^ (j - t) := by
    calc
      (2 : ℝ) ^ j = (2 : ℝ) ^ (t + (j - t)) :=
        congrArg (fun e : ℕ => (2 : ℝ) ^ e) (by omega)
      _ = (2 : ℝ) ^ t * (2 : ℝ) ^ (j - t) := by rw [pow_add]
  have hval :
      wallCycleReal n hn * (2 : ℝ) ^ j =
        ((k * (2 : ℤ) ^ (j - t) : ℤ) : ℝ) := by
    calc
      wallCycleReal n hn * (2 : ℝ) ^ j =
          ((k : ℝ) / (2 : ℝ) ^ t) *
            ((2 : ℝ) ^ t * (2 : ℝ) ^ (j - t)) := by
              rw [heq, hpow]
      _ = (k : ℝ) * (2 : ℝ) ^ (j - t) := by
            field_simp [pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0)]
      _ = ((k * (2 : ℤ) ^ (j - t) : ℤ) : ℝ) := by
            push_cast
            ring
  have hfract :
      Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) = 0 := by
    rw [hval]
    exact Int.fract_intCast _
  have hbox := (wallCycle_box n hn j).1
  rw [hstate, hfract] at hbox
  have hpos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (n - 1))
  have hden : (0 : ℝ) < (2 : ℝ) ^ n :=
    pow_pos (by norm_num) _
  have hlt : (0 : ℝ) <
      ((2 ^ (n - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    div_pos hpos hden
  linarith

/-- The dyadic box inequalities are strict at both endpoints.
The lower endpoint would make the periodic real dyadic, which
the preceding theorem excludes.
Wall (1949), Sections 4 and 5, strict orbit boxes. -/
theorem wallCycle_strict_box (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ((wallOrbitState n hn j).val : ℝ) / (2 : ℝ) ^ n <
      Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) ∧
    Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) <
      (((wallOrbitState n hn j).val : ℝ) + 1) / (2 : ℝ) ^ n := by
  have hb := wallCycle_box n hn j
  refine ⟨?_, hb.2⟩
  have hnot :
      Int.fract (wallCycleReal n hn * (2 : ℝ) ^ j) ≠
        ((wallOrbitState n hn j).val : ℝ) / (2 : ℝ) ^ n := by
    intro heq
    let y : ℝ := wallCycleReal n hn * (2 : ℝ) ^ j
    let b : ℕ := (wallOrbitState n hn j).val
    let z : ℤ := Int.floor y * ((2 ^ n : ℕ) : ℤ) + (b : ℤ)
    have hsum :
        (Int.floor y : ℝ) +
          (b : ℝ) / (2 : ℝ) ^ n = y := by
      have hh := Int.floor_add_fract y
      have heq' : Int.fract y = (b : ℝ) / (2 : ℝ) ^ n := heq
      rw [heq'] at hh
      exact hh
    have hscaled :
        (2 : ℝ) ^ n * y = (z : ℝ) := by
      calc
        (2 : ℝ) ^ n * y =
            (2 : ℝ) ^ n *
              ((Int.floor y : ℝ) + (b : ℝ) / (2 : ℝ) ^ n) := by
                rw [hsum]
        _ = (z : ℝ) := by
              dsimp [z]
              push_cast
              field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
    have hpow :
        wallCycleReal n hn =
          (z : ℝ) / (2 : ℝ) ^ (n + j) := by
      apply (eq_div_iff
        (pow_ne_zero (n + j) (by norm_num : (2 : ℝ) ≠ 0))).2
      calc
        wallCycleReal n hn * (2 : ℝ) ^ (n + j) =
            (2 : ℝ) ^ n * y := by
              dsimp [y]
              rw [pow_add]
              ring
        _ = (z : ℝ) := hscaled
    exact wallCycle_not_dyadic n hn z (n + j) hpow
  exact lt_of_le_of_ne hb.1 (Ne.symm hnot)

/-- The greedy-state value is the difference between two integer
floors of consecutive scaled orbit points. Half-open dyadic
cylinders already determine both floors without a strict
left-endpoint assumption.
Wall (1949), Section 5, floor formula after Theorem 9. -/
theorem wallCycle_floor_residue (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ((wallOrbitState n hn j).val : ℤ) =
      Int.floor ((2 : ℝ) ^ (n + j) * wallCycleReal n hn) -
        ((2 ^ n : ℕ) : ℤ) *
          Int.floor ((2 : ℝ) ^ j * wallCycleReal n hn) := by
  let α : ℝ := wallCycleReal n hn
  let y : ℝ := α * (2 : ℝ) ^ j
  let b : ℕ := (wallOrbitState n hn j).val
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hboxLow : (b : ℝ) / (2 : ℝ) ^ n ≤ Int.fract y :=
    (wallCycle_box n hn j).1
  have hboxHigh :
      Int.fract y < ((b : ℝ) + 1) / (2 : ℝ) ^ n :=
    (wallCycle_box n hn j).2
  have hlo : (b : ℝ) ≤ (2 : ℝ) ^ n * Int.fract y := by
    have hh := (div_le_iff₀ hp).mp hboxLow
    nlinarith
  have hhi : (2 : ℝ) ^ n * Int.fract y < (b : ℝ) + 1 := by
    have hh := (lt_div_iff₀ hp).mp hboxHigh
    nlinarith
  have hfloor :
      Int.floor ((2 : ℝ) ^ n * Int.fract y) = (b : ℤ) := by
    apply (Int.floor_eq_iff).2
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let z : ℤ := ((2 ^ n : ℕ) : ℤ) * Int.floor y
  have hreal :
      (2 : ℝ) ^ n * Int.fract y =
        (2 : ℝ) ^ n * y - (z : ℝ) := by
    have hfract : Int.fract y = y - (Int.floor y : ℝ) := by
      have h := Int.floor_add_fract y
      linarith
    calc
      (2 : ℝ) ^ n * Int.fract y =
          (2 : ℝ) ^ n * (y - (Int.floor y : ℝ)) := by rw [hfract]
      _ = (2 : ℝ) ^ n * y - (z : ℝ) := by
            rw [show ((z : ℤ) : ℝ) = (2 : ℝ) ^ n * (Int.floor y : ℝ) by
              simp [z]]
            ring
  have hpow : (2 : ℝ) ^ n * y = (2 : ℝ) ^ (n + j) * α := by
    dsimp [y]
    rw [pow_add]
    ring
  change (b : ℤ) =
    Int.floor ((2 : ℝ) ^ (n + j) * α) -
      ((2 ^ n : ℕ) : ℤ) * Int.floor ((2 : ℝ) ^ j * α)
  have hy : (2 : ℝ) ^ j * α = y := by
    dsimp [y]
    ring
  rw [hy]
  calc
    (b : ℤ) = Int.floor ((2 : ℝ) ^ n * Int.fract y) :=
      hfloor.symm
    _ = Int.floor ((2 : ℝ) ^ n * y - (z : ℝ)) := by rw [hreal]
    _ = Int.floor ((2 : ℝ) ^ n * y) - z :=
      Int.floor_sub_intCast _ _
    _ = Int.floor ((2 : ℝ) ^ (n + j) * α) -
          ((2 ^ n : ℕ) : ℤ) * Int.floor y := by
      simp only [hpow, z]

/-- Wall's de Bruijn property: every binary n-word occurs at exactly
one cyclic starting position among the 2^n positions.
Wall (1949), Section 5, cycles following Theorem 9. -/
theorem wallCycle_deBruijn (n : ℕ) (hn : 1 ≤ n) :
    ∀ w : Fin n → Fin 2,
      ∃! j : Fin (2 ^ n),
        (fun t : Fin n => wallCycleBit n hn (j.val + t.val)) = w := by
  let g : Fin (2 ^ n) → (Fin n → Fin 2) :=
    fun j t => wallCycleBit n hn (j.val + t.val)
  have hinj : Function.Injective g := by
    intro j k hjk
    have hindex :
        (wallOrbitState n hn j.val).val =
          (wallOrbitState n hn k.val).val := by
      calc
        (wallOrbitState n hn j.val).val =
            wallWordIndex 2 n (g j) :=
          (wallCycle_window_index n hn j.val).symm
        _ = wallWordIndex 2 n (g k) :=
          congrArg (wallWordIndex 2 n) hjk
        _ = (wallOrbitState n hn k.val).val :=
          wallCycle_window_index n hn k.val
    apply (wallGreedy_theoremNine n hn).1
    apply Fin.ext
    change (wallGreedy n j.val).val = (wallGreedy n k.val).val
    simpa only [wallOrbitState_val, Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt k.isLt] using hindex
  have hcard :
      Fintype.card (Fin (2 ^ n)) =
        Fintype.card (Fin n → Fin 2) := by
    simp
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard⟩
  intro w
  obtain ⟨j, hj⟩ := hbij.2 w
  refine ⟨j, hj, ?_⟩
  intro k hk
  exact hinj (hk.trans hj.symm)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallOrbitState_periodic
#print axioms Agafonov.Wall1949.wallOrbitState_step
#print axioms Agafonov.Wall1949.wallCycleBit_periodic
#print axioms Agafonov.Wall1949.wallCycle_window_index
#print axioms Agafonov.Wall1949.wallCycle_wallDigit
#print axioms Agafonov.Wall1949.wallCycle_cylinder
#print axioms Agafonov.Wall1949.wallCycle_box
#print axioms Agafonov.Wall1949.wallCycle_not_dyadic
#print axioms Agafonov.Wall1949.wallCycle_strict_box
#print axioms Agafonov.Wall1949.wallCycle_floor_residue
#print axioms Agafonov.Wall1949.wallCycle_deBruijn
