module
public import Agafonov.Holzer.UnaryRM
public import Agafonov.Algthermo.StorageAlternatives
@[expose] public section

/-!
# Prime-product register instructions

The two-register simulation used in Proposition 7.4 of the
half-barrier paper. A multiplication sweep decrements one counter
and accumulates in the other. A division sweep carries its remainder
in finite control.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- Move one unit from the first counter to d units in the second. -/
def multiplySweep (d : ℕ) : ℕ × ℕ → ℕ × ℕ := fun (a,s) =>
  if a = 0 then (a,s) else (a-1,s+d)

/-- An entire multiplication sweep finishes with the first counter empty. -/
theorem multiplySweep_iterate (d a s : ℕ) :
    (multiplySweep d)^[a] (a,s) = (0,s+d*a) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply, multiplySweep, ite_eq_right (Nat.succ_ne_zero _),
        Nat.succ_sub_one, ih, Nat.mul_succ]
      ac_rfl

/-- A division sweep decrements the first counter, and increments the
second counter whenever the finite remainder wraps around. -/
def divideSweep (d : ℕ) (hd : 0 < d) : (ℕ × ℕ) × Fin d → (ℕ × ℕ) × Fin d :=
  fun ((a,s),r) =>
    if a = 0 then ((a,s),r)
    else if h : r.val + 1 < d then ((a-1,s),⟨r.val+1,h⟩)
    else ((a-1,s+1),⟨0,hd⟩)

/-- The division sweep preserves the total represented by the unprocessed
first counter, processed quotient, and finite remainder. -/
theorem divideSweep_invariant (d : ℕ) (hd : 0 < d) (z : (ℕ × ℕ) × Fin d) :
    let z' := divideSweep d hd z
    z'.1.1 + d*z'.1.2 + z'.2.val = z.1.1 + d*z.1.2 + z.2.val := by
  rcases z with ⟨⟨a,s⟩,r⟩
  simp only [divideSweep]
  split
  · rfl
  · rename_i ha
    split
    · simp only
      omega
    · rename_i hr
      simp only [Nat.mul_succ]
      have := r.isLt
      omega

/-- Division consumes one unit of the first counter per iteration. -/
theorem divideSweep_iterate_fst (d : ℕ) (hd : 0 < d) (k : ℕ) (z : (ℕ × ℕ) × Fin d) :
    ((divideSweep d hd)^[k] z).1.1 = z.1.1 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      generalize hz : (divideSweep d hd)^[k] z = q at ih ⊢
      rcases q with ⟨⟨a,s⟩,r⟩
      simp only [divideSweep]
      split
      · simp only at *
        omega
      · split <;> simp only at * <;> omega

/-- After exactly a unit decrements, the second counter and the finite
state contain the quotient and remainder of a by d. -/
theorem divideSweep_iterate (d : ℕ) (hd : 0 < d) (a : ℕ) :
    (divideSweep d hd)^[a] ((a,0),⟨0,hd⟩) =
      ((0,a/d),⟨a%d,Nat.mod_lt a hd⟩) := by
  let z : (ℕ × ℕ) × Fin d := ((a,0),⟨0,hd⟩)
  have hf (k : ℕ) :
      let z' := (divideSweep d hd)^[k] z
      z'.1.1 + d*z'.1.2 + z'.2.val = a := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (divideSweep_invariant d hd _).trans ih
  have h0 := divideSweep_iterate_fst d hd a z
  change (divideSweep d hd)^[a] z = _
  generalize hz : (divideSweep d hd)^[a] z = q at h0 ⊢
  have hv := hf a
  dsimp only at hv
  rw [hz] at hv
  rcases q with ⟨⟨m,s⟩,r⟩
  simp only [z, Nat.sub_self] at h0
  subst m
  simp only [zero_add] at hv
  have hr : r.val = a % d := by
    conv_rhs => rw [← hv]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  have hs : s = a/d := by
    have he := Nat.div_add_mod a d
    rw [← hr] at he
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  rw [hs, show r = ⟨a%d,Nat.mod_lt a hd⟩ from Fin.ext hr]

/-- The existing prime register layout specializes to one packed
counter and one scratch counter. -/
abbrev twoCounterLayout (r : ℕ) : Holzer.RegLayout 2 r := Holzer.primeLayout 0 r

/-- On a positive virtual register, Euclidean division leaves exactly
the encoded decrement. -/
theorem packedCounter_div_of_pos {r : ℕ} (x : Fin r → ℕ) (i : Fin r) (h : 0 < x i) :
    (twoCounterLayout r).enc x / (twoCounterLayout r).p i =
      (twoCounterLayout r).enc (Function.update x i (x i-1)) := by
  rw [(twoCounterLayout r).enc_dec i x h, Nat.mul_div_cancel_left _
    ((twoCounterLayout r).hp i).pos]

/-- When the decoded register is zero, quotient and finite remainder
restore the original packed counter. -/
theorem packedCounter_restore {r : ℕ} (x : Fin r → ℕ) (i : Fin r) :
    let n := (twoCounterLayout r).enc x
    let p := (twoCounterLayout r).p i
    p*(n/p) + n%p = n := Nat.div_add_mod _ _

end

end Agafonov.Algthermo.StorageGibbs
