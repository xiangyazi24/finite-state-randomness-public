import Agafonov.Kamae1973.BlockFamilyDefs

/-!
# Finite-cylinder ergodicity

This module defines cylinder intersections and the cylinder-correlation Cesàro
criterion for ergodicity using only finite block laws. The two coordinate
constraints are imposed on one word of length max r (k + s), so the
definition includes overlapping cylinders.

The convention is the one in Kamae (1973), §1.1: the event for u starts
at coordinate zero and the event for v starts at coordinate k.
-/

namespace Agafonov
namespace Kamae1973

open Filter Topology
open scoped BigOperators

/-- A word of length max r (k + s) carries u on its first r letters and v on
the s letters starting at k. Kamae (1973), §1.1. -/
def cylinderPairCompatible
    {C : Type*} [Fintype C]
    (r s k : ℕ) (u : Fin r → C) (v : Fin s → C)
    (w : Fin (max r (k + s)) → C) : Prop :=
  (∀ i : Fin r,
      w (Fin.castLE (Nat.le_max_left r (k + s)) i) = u i) ∧
  (∀ j : Fin s,
      w ⟨k + j.val, by omega⟩ = v j)

/-- Probability of the intersection of the cylinder for u at zero and
the cylinder for v at shift k, computed from one finite block law.
This is the overlap-safe cylinder mass in Kamae (1973), §1.1. -/
noncomputable def cylinderPairMass
    {C : Type*} [Fintype C]
    (μ : BlockFamily C) {r s : ℕ}
    (u : Fin r → C) (v : Fin s → C) (k : ℕ) : ℝ := by
  classical
  exact
    ∑ w : Fin (max r (k + s)) → C,
      if cylinderPairCompatible r s k u v w then
        μ.law (max r (k + s)) w
      else 0

/-- Cesàro cylinder-correlation characterization of ergodicity for a
finite-alphabet block family. The cylinder intersection is computed by
cylinderPairMass, including at shifts where the two cylinders overlap.
This is Kamae (1973), §1.1. -/
def IsErgodicBlockFamily {C : Type*} [Fintype C]
    (μ : BlockFamily C) : Prop :=
  ∀ (r s : ℕ) (u : Fin r → C) (v : Fin s → C),
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, cylinderPairMass μ u v k) / (N : ℝ))
      Filter.atTop (𝓝 (μ.law r u * μ.law s v))

end Kamae1973
end Agafonov

#print axioms Agafonov.Kamae1973.cylinderPairMass
#print axioms Agafonov.Kamae1973.IsErgodicBlockFamily
