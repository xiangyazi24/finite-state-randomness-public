import Agafonov.Algthermo.AffineNormality
import Agafonov.Algthermo.AffineTestGambling

/-!
# All-head gambling and joint affine normality

The all-head form of the multi-head Schnorr–Stimm theorem follows
from its fixed-head equivalence and the infimum over positive head
counts. This is the passage from Theorem 3.1 to Corollary 3.2 in
the joint affine normality argument.
-/

namespace Agafonov.Algthermo

open Multihead

/-- The infimum of the positive-head dimensions is one exactly when
each positive-head dimension is one. -/
theorem dimMH_eq_one_iff_all_dimH_eq_one
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) :
    dimMH {x} = 1 ↔
      ∀ h : ℕ, 0 < h → dimH h {x} = 1 := by
  constructor
  · intro hdim h hh
    apply le_antisymm (dimH_le_one hb hh {x})
    calc
      (1 : ℝ) = dimMH {x} := hdim.symm
      _ ≤ dimH h {x} := dimMH_le_dimH {x} hh
  · intro hdim
    apply le_antisymm (dimMH_le_one hb {x})
    apply le_csInf (dimHeadRange_nonempty {x})
    rintro d ⟨h, hh, rfl⟩
    exact (hdim h hh).ge

/-- Fixed-head affine normality and bounded-capital equivalences imply
their all-head counterparts, preserving zero trailing heads. -/
theorem allHeadGambling_of_affineGambling
    (hAffine : AffineGamblingStatement) :
    AllHeadGamblingStatement := by
  intro b hb x
  constructor
  · constructor
    · intro hdim h hh
      have hOne :
          dimH h {x} = 1 :=
        (dimMH_eq_one_iff_all_dimH_eq_one hb x).mp hdim h hh
      exact ((hAffine hb hh x).1).mpr hOne
    · intro hall
      apply (dimMH_eq_one_iff_all_dimH_eq_one hb x).mpr
      intro h hh
      exact ((hAffine hb hh x).1).mp (hall h hh)
  · constructor
    · intro hall k t q G
      have hh : 0 < k + 1 := by omega
      have hbound :
          ∀ t q (G : MultiheadGambler
            (Fin b) (Fin t) (Fin q) ((k + 1) - 1)),
            BddAbove (Set.range (G.normalizedCapital x)) :=
        ((hAffine hb hh x).2.1).mp (hall (k + 1) hh)
      have hk : (k + 1) - 1 = k := by omega
      have hbound' :
          ∀ t q (G : MultiheadGambler
            (Fin b) (Fin t) (Fin q) k),
            BddAbove (Set.range (G.normalizedCapital x)) := by
        simpa using hbound
      exact hbound' t q G
    · intro hbound h hh
      apply ((hAffine hb hh x).2.1).mpr
      intro t q G
      exact hbound (h - 1) t q G

/-- All-head dimension, joint affine normality at every finite order,
and bounded capital for every oblivious multi-head gambler are equivalent. -/
theorem allHeadGambling : AllHeadGamblingStatement :=
  allHeadGambling_of_affineGambling affineGambling

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.dimMH_eq_one_iff_all_dimH_eq_one
#print axioms Agafonov.Algthermo.allHeadGambling_of_affineGambling
#print axioms Agafonov.Algthermo.allHeadGambling
