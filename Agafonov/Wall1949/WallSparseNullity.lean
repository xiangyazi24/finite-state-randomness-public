import Agafonov.Wall1949.WallSparseLiouville
import Agafonov.Wall1949.WallSparseNonnormal
import Mathlib.NumberTheory.Transcendental.Liouville.Measure

/-!
# The sparse exceptional family: Liouville, nonnormal, uncountable and null

Wall's remark after Theorem 3 in *Normal Numbers* (1949), Part One, in the
corrected form with Boolean coefficients `a` satisfying `a 0 = a 1 = false`
and `a (2 m) = true` for `m ≥ 1`. Every member of the family
`x_a = ∑ a_j r^(-j!)` is a Liouville number that is not simply normal in
radix `r`; the family is uncountable and Lebesgue-null. Nullity follows
from Mathlib's theorem that the Liouville numbers form a null set.
-/

namespace Agafonov.Wall1949

open MeasureTheory

/-- Every member of the admissible sparse family is a Liouville number and
fails Wall's Class II in radix `r`. Wall (1949), remark after Theorem 3. -/
theorem wallSparse_family_liouville_nonnormal (r : ℕ) (hr : 2 ≤ r) :
    {x : ℝ | ∃ a : ℕ → Bool, WallSparseAdmissible a ∧ x = wallSparseValue r a} ⊆
      {x : ℝ | Liouville x ∧ ¬ WallClassII r hr x} := by
  rintro x ⟨a, ⟨h0, h1, heven⟩, rfl⟩
  refine ⟨wallSparse_liouville r hr a ?_, wallSparse_not_classII r hr a h0 h1⟩
  intro n
  exact ⟨2 * (n + 1), by omega, heven (n + 1) (by omega)⟩

/-- The admissible sparse family has Lebesgue measure zero.
Wall (1949), remark after Theorem 3. -/
theorem wallSparse_family_null (r : ℕ) (hr : 2 ≤ r) :
    volume {x : ℝ | ∃ a : ℕ → Bool, WallSparseAdmissible a ∧ x = wallSparseValue r a} = 0 :=
  measure_mono_null (fun _ hx => (wallSparse_family_liouville_nonnormal r hr hx).1)
    volume_setOf_liouville

/-- Wall's remark after Theorem 3: in every radix `r ≥ 2` there is an
uncountable Lebesgue-null set of Liouville numbers none of which is in
Class II for radix `r`. -/
theorem wallSparse_exceptional_family (r : ℕ) (hr : 2 ≤ r) :
    ∃ S : Set ℝ, ¬ S.Countable ∧ volume S = 0 ∧
      ∀ x ∈ S, Liouville x ∧ ¬ WallClassII r hr x :=
  ⟨_, wallSparse_family_uncountable r hr, wallSparse_family_null r hr,
    fun _ hx => wallSparse_family_liouville_nonnormal r hr hx⟩

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallSparse_family_liouville_nonnormal
#print axioms Agafonov.Wall1949.wallSparse_family_null
#print axioms Agafonov.Wall1949.wallSparse_exceptional_family
