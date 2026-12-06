module
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega
@[expose] public section

/-!
# Periodic padding indices

The retained rank counts source letters in a padded prefix.  The
padding phase advances on every read, and retained rank advances only
at the phases that supply letters to the source machine.

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

/-- Number of retained letters in a prefix of length n. -/
def retainedRank (p q n : Nat) : Nat :=
  p * (n / q) + min p (n % q)

/-- Insert a fixed filler after each block of p consecutive letters. -/
def periodicPad {A : Type} (p q : Nat) (filler : A) (x : Nat → A) (n : Nat) : A :=
  if n % q < p then x (retainedRank p q n) else filler

theorem retainedRank_block (p q j : Nat) (hq : 0 < q) :
    retainedRank p q (q * j) = p * j := by
  unfold retainedRank
  rw [Nat.mul_div_cancel_left _ hq, Nat.mul_mod_right]
  simp

theorem retainedRank_bounds (p q n : Nat) :
    p * (n / q) ≤ retainedRank p q n ∧
      retainedRank p q n ≤ p * (n / q) + p := by
  unfold retainedRank
  omega

theorem retainedRank_of_kept {p q n : Nat} (h : n % q < p) :
    retainedRank p q n = p * (n / q) + n % q := by
  simp [retainedRank, Nat.min_eq_right (Nat.le_of_lt h)]

theorem periodicPad_kept {A : Type} {p q : Nat} (filler : A) (x : Nat → A)
    {n : Nat} (h : n % q < p) :
    periodicPad p q filler x n = x (p * (n / q) + n % q) := by
  simp [periodicPad, h, retainedRank_of_kept h]

theorem periodicPad_filler {A : Type} {p q : Nat} (filler : A) (x : Nat → A)
    {n : Nat} (h : p ≤ n % q) :
    periodicPad p q filler x n = filler := by
  simp [periodicPad, Nat.not_lt.mpr h]

theorem retainedRank_succ {p q : Nat} (hpq : p ≤ q) (hq : 0 < q) (n : Nat) :
    retainedRank p q (n + 1) = retainedRank p q n + if n % q < p then 1 else 0 := by
  have hres := Nat.mod_lt n hq
  have hd := Nat.div_add_mod n q
  by_cases hwrap : n % q + 1 = q
  · have hN : n + 1 = q * (n / q + 1) := by rw [Nat.mul_succ]; omega
    rw [hN, retainedRank_block p q _ hq]
    unfold retainedRank
    rw [Nat.mul_succ]
    by_cases h : n % q < p
    · rw [ite_eq_left h, Nat.min_eq_right (Nat.le_of_lt h)]
      omega
    · rw [ite_eq_right h, Nat.min_eq_left (Nat.le_of_not_gt h)]
      omega
  · have hr : n % q + 1 < q := by omega
    have hN : n + 1 = q * (n / q) + (n % q + 1) := by omega
    have hz : (n + 1) / q = n / q := by
      calc
        (n+1)/q = (q*(n/q)+(n%q+1))/q := congrArg (fun a => a/q) hN
        _ = n/q := by
          rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hm : (n + 1) % q = n % q + 1 := by
      calc
        (n+1)%q = (q*(n/q)+(n%q+1))%q := congrArg (fun a => a%q) hN
        _ = n%q+1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    unfold retainedRank
    rw [hz, hm]
    by_cases h : n % q < p
    · rw [ite_eq_left h, Nat.min_eq_right (Nat.le_of_lt h), Nat.min_eq_right (by omega)]
      omega
    · rw [ite_eq_right h, Nat.min_eq_left (Nat.le_of_not_gt h), Nat.min_eq_left (by omega)]
      omega

/-- Every prefix lies at a bounded distance from its preceding block end. -/
theorem precedingPaddingCut {q : Nat} (hq : 0 < q) (n : Nat) :
    q * (n / q) ≤ n ∧ n < q * (n / q) + q := by
  have hd := Nat.div_add_mod n q
  have hr := Nat.mod_lt n hq
  omega

/-- The synthetic padding clock recovers the exact source address on kept phases. -/
theorem periodicPad_at_block {A : Type} {p q j i : Nat} (hq : 0 < q) (hi : i < q)
    (filler : A) (x : Nat → A) :
    periodicPad p q filler x (q*j+i) =
      if i < p then x (p*j+i) else filler := by
  unfold periodicPad
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  by_cases h : i < p
  · rw [ite_eq_left h, ite_eq_left h]
    unfold retainedRank
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hi, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [ite_eq_right h, ite_eq_right h]

end Agafonov.Algthermo.Pushdown
