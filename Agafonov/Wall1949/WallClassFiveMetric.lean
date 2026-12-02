import Agafonov.Wall1949.WallMetricPowers

/-!
# Theorem 3: almost every real is in Class V

Wall's *Normal Numbers* (1949), Section 2, Theorem 3: for every countable
family of real bases greater than one that contains the integer bases, almost
every real number is in Class V for that family. As consequences, almost every
real number is in Class IV (uniformly distributed along `x r ^ j` for every
integer radix `r ≥ 2`), hence in Class II and Class III for every radix.
The proof is the metric theorem for powers applied to a countable set of bases.
-/

namespace Agafonov.Wall1949

open MeasureTheory

/-- Theorem 3: for every admissible countable family of bases, almost every
real number is in Class V for that family. Wall (1949), Section 2. -/
theorem wallClassV_ae (R : WallRealBaseFamily) :
    ∀ᵐ x ∂volume, WallClassV R x :=
  wallMetric_countable_ae_UD R.carrier R.countable R.gt_one

/-- Almost every real number is in Class IV: uniformly distributed along
`x r ^ j` for every integer radix `r ≥ 2`. Wall (1949), Section 2. -/
theorem wallClassIV_ae : ∀ᵐ x ∂volume, WallClassIV x := by
  have hR : ((fun r : ℕ => (r : ℝ)) '' {r | 2 ≤ r}).Countable :=
    (Set.to_countable _).image _
  have hgt : ∀ ρ ∈ (fun r : ℕ => (r : ℝ)) '' {r | 2 ≤ r}, 1 < ρ := by
    rintro _ ⟨r, hr, rfl⟩
    show (1 : ℝ) < (r : ℝ)
    exact Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le one_lt_two hr)
  filter_upwards [wallMetric_countable_ae_UD _ hR hgt] with x hx r hr
  exact hx (r : ℝ) ⟨r, hr, rfl⟩

/-- Almost every real number is in Class II for every radix.
Wall (1949), Section 2. -/
theorem wallClassII_ae :
    ∀ᵐ x ∂volume, ∀ (r : ℕ) (hr : 2 ≤ r), WallClassII r hr x :=
  wallClassIV_ae.mono fun _ hx r hr => hx r hr

/-- Almost every real number is in Class III (Borel normal) for every radix.
Wall (1949), Section 2. -/
theorem wallClassIII_ae :
    ∀ᵐ x ∂volume, ∀ (r : ℕ) (hr : 2 ≤ r), WallClassIII r hr x := by
  filter_upwards [wallClassIV_ae] with x hx r hr a ha
  have h2 : 2 ≤ r ^ a := le_trans hr (Nat.le_self_pow (by omega) r)
  have h := hx (r ^ a) h2
  simpa only [Nat.cast_pow, ← pow_mul] using h

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallClassV_ae
#print axioms Agafonov.Wall1949.wallClassIV_ae
#print axioms Agafonov.Wall1949.wallClassII_ae
#print axioms Agafonov.Wall1949.wallClassIII_ae
