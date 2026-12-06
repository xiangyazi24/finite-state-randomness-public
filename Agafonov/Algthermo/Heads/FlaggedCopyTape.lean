module
public import Agafonov.Algthermo.Heads.FlagDensity
@[expose] public section

/-!
# The flag-and-copy tape at its two clocks

Theorem E of *Selection-based multi-head Kamae–Weiss* (§3.7) uses an
absolute flag clock and a selected output clock. The copy stream can be
prescribed on the latter clock. The following identities hold for any
flag stream and any prescribed data.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology
open scoped Classical

/-- Interleave flags with data. An odd cell with flag one uses the next
rank of `y`; an odd cell with flag zero uses its own filler. -/
noncomputable def flaggedCopyTape (flags y filler : ℕ → Fin 2) (t : ℕ) : Fin 2 :=
  if t % 2 = 0 then flags (t/2)
  else if flags (t/2) = 1 then y (retained (fun j => flags j = 1) (t/2)) else filler (t/2)

/-- Each even physical cell is exactly its corresponding flag. -/
theorem flaggedCopyTape_even (flags y filler : ℕ → Fin 2) (n : ℕ) :
    flaggedCopyTape flags y filler (2*n) = flags n := by
  have he : (2*n)%2 = 0 := by omega
  have hd : (2*n)/2 = n := by omega
  rw [flaggedCopyTape, ite_eq_left he, hd]

/-- In a pair whose flag is one, the odd cell equals the prescribed
letter at the rank counted before that pair. -/
theorem flaggedCopyTape_odd_of_one (flags y filler : ℕ → Fin 2) (n : ℕ) (h : flags n = 1) :
    flaggedCopyTape flags y filler (2*n+1) = y (retained (fun j => flags j = 1) n) := by
  have he : (2*n+1)%2 ≠ 0 := by omega
  have hd : (2*n+1)/2 = n := by omega
  rw [flaggedCopyTape, ite_eq_right he, hd, ite_eq_left h]

private theorem flaggedCopy_keep_pair (flags y filler : ℕ → Fin 2) (n : ℕ) :
    flaggedData (flaggedCopyTape flags y filler) (2*n+1) ↔ flags n = 1 := by
  unfold flaggedData
  rw [show (2*n+1)%2 = 1 by omega, show (2*n+1)-1 = 2*n by omega, flaggedCopyTape_even]
  simp

/-- The number of retained letters before each physical pair equals the
number of flags set before that pair. -/
theorem flaggedCopyTape_count (flags y filler : ℕ → Fin 2) (n : ℕ) :
    retained (flaggedData (flaggedCopyTape flags y filler)) (2*n) =
      retained (fun j => flags j = 1) n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    have hno : ¬ flaggedData (flaggedCopyTape flags y filler) (2*n) := by
      unfold flaggedData
      omega
    rw [show 2*(n+1) = (2*n+1)+1 by omega, retained_succ, retained_succ, ih, ite_eq_right hno,
      Nat.add_zero, if_congr (flaggedCopy_keep_pair flags y filler n) rfl rfl,
      retained_succ]
    by_cases h : flags n = 1 <;> simp only [h, ↓reduceIte]

/-- On a normal flag-and-copy tape, the selected output equals the entire
prescribed rank stream. -/
theorem flaggedCopyTape_output (flags y filler : ℕ → Fin 2)
    (hnormal : IsNormal (flaggedCopyTape flags y filler)) :
    output (flaggedCopyTape flags y filler) (flaggedData (flaggedCopyTape flags y filler)) = y := by
  let x := flaggedCopyTape flags y filler
  let P := flaggedData x
  have hp : PositiveDensity P := by
    refine ⟨1/8, by norm_num, ?_⟩
    exact ((tendsto_order.1 (flaggedData_density x hnormal)).1 _
      (by norm_num)).mono (fun _ h => h.le)
  funext j
  obtain ⟨t, ht, hj⟩ := positiveDensity_rank_exists P hp j
  have hmod : t % 2 = 1 := ht.1
  let n := t/2
  have hte : t = 2*n+1 := by dsimp [n]; omega
  rw [hte] at ht hj
  rw [← hj, output_at_selected x P _ ht]
  have hflag := (flaggedCopy_keep_pair flags y filler n).1 ht
  change flaggedCopyTape flags y filler (2*n+1) = _
  rw [flaggedCopyTape_odd_of_one flags y filler n hflag]
  have hno : ¬ P (2*n) := by dsimp [P, flaggedData]; omega
  rw [retained_succ, ite_eq_right hno, Nat.add_zero]
  exact congrArg y (flaggedCopyTape_count flags y filler n).symm

end Agafonov.Algthermo.Heads
