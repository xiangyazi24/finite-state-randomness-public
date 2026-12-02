import Agafonov.MultiheadHierarchyBadFamily
import Agafonov.MultiheadHierarchyUpper

/-!
# The strict multi-head hierarchy

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 5.1: for every `h ≥ 1`
there is a binary sequence whose `(h+1)`-head finite-state dimension and strong dimension are
strictly smaller than its `h`-head ones.

This is the existence version, proved by a fair-coin measure argument: the source is a single
sequence avoiding countably many summable families of finite bad prefix sets, not a
Martin-Löf random sequence. The lower bound comes from `exists_hierarchyStream_lower_of_badFamily`
with the bad families of `badFamily_exists`; the upper bound is the repaired prime machine
(`hierarchyStream_upper_lt_one`).
-/

namespace Agafonov

/-- Theorem 5.1, existence version: for every `h ≥ 1` some binary sequence has
`dimH (h+1) < dimH h` and `DimH (h+1) < DimH h`. -/
theorem multihead_hierarchy_theorem (h : ℕ) (hh : 1 ≤ h) :
    ∃ Y : ℕ → Fin 2,
      Multihead.dimH (h + 1) ({Y} : Set (ℕ → Fin 2)) <
          Multihead.dimH h ({Y} : Set (ℕ → Fin 2)) ∧
        Multihead.DimH (h + 1) ({Y} : Set (ℕ → Fin 2)) <
          Multihead.DimH h ({Y} : Set (ℕ → Fin 2)) := by
  obtain ⟨R, -, hd, hD⟩ := exists_hierarchyStream_lower_of_badFamily h hh
    (fun c => Classical.choice (badFamily_exists hh c))
  have hup := hierarchyStream_upper_lt_one h R
  have hle := Multihead.dimH_le_DimH (b := 2) (by norm_num) (Nat.succ_pos h)
    ({hierarchyStream h R} : Set (ℕ → Fin 2))
  exact ⟨hierarchyStream h R, (lt_of_le_of_lt hle hup).trans_le hd, hup.trans_le hD⟩

end Agafonov

#print axioms Agafonov.multihead_hierarchy_theorem
