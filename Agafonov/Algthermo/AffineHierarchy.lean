import Agafonov.Algthermo.AffineNormality
import Agafonov.Algthermo.AffineTestGambling
import Agafonov.MultiheadHierarchyBadFamily
import Agafonov.MultiheadHierarchyUpper

/-!
# Dimension-level separation for affine normality

Theorem 5.1 of Huang--Li--Lutz--Lutz supplies, for every positive
head count, one binary hierarchy stream of full dimension at that
head count and dimension strictly below one at the next count.
Corollary 3.4 in *Multi-Head Finite-State Dimension* transfers this
separation to joint affine normality by the Schnorr--Stimm
characterization.

The existence statement is derived directly from the full
lower-bound construction rather than from the weaker strict-gap
theorem. The normality transfer is stated separately so that its
Schnorr--Stimm hypothesis remains explicit.
-/

namespace Agafonov.Algthermo

/-- The hierarchy construction has full lower-level dimension, not
merely a strict gap between successive dimensions. -/
theorem hierarchyStream_fullDimension_separation
    (h : ℕ) (hh : 0 < h) :
    ∃ R : ℕ → Bool,
      Multihead.dimH h
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) = 1 ∧
      Multihead.dimH (h + 1)
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) < 1 := by
  classical
  have hh' : 1 ≤ h := hh
  obtain ⟨R, _, hdim, _⟩ :=
    exists_hierarchyStream_lower_of_badFamily h hh'
      (fun c => Classical.choice (badFamily_exists hh' c))
  have hle :
      Multihead.dimH h
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) ≤ 1 :=
    Multihead.dimH_le_one (b := 2) (by decide) hh
      ({hierarchyStream h R} : Set (ℕ → Fin 2))
  have hupper :
      Multihead.dimH (h + 1)
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) < 1 :=
    lt_of_le_of_lt
      (Multihead.dimH_le_DimH (b := 2) (by decide)
        (by omega : 0 < h + 1)
        ({hierarchyStream h R} : Set (ℕ → Fin 2)))
      (hierarchyStream_upper_lt_one h R)
  exact ⟨R, le_antisymm hle hdim, hupper⟩

/-- The affine Schnorr--Stimm equivalence transports the same
full-dimension witness into the strict hierarchy of joint-normality
classes. The equivalence is the precise analytic dependency of
Corollary 3.4. -/
theorem affineHierarchy_of_affineGambling
    (hgamble : AffineGamblingStatement) :
    AffineHierarchyStatement := by
  intro h hh
  obtain ⟨R, hdim, hupper⟩ :=
    hierarchyStream_fullDimension_separation h hh
  let Y : ℕ → Fin 2 := hierarchyStream h R
  change Multihead.dimH h
    ({Y} : Set (ℕ → Fin 2)) = 1 at hdim
  change Multihead.dimH (h + 1)
    ({Y} : Set (ℕ → Fin 2)) < 1 at hupper
  have hnormal : JointNormal h Y :=
    ((hgamble (b := 2) (h := h)
      (by decide) hh Y).1).2 hdim
  have hnot : ¬ JointNormal (h + 1) Y := by
    intro hnormal'
    have hdim' :
        Multihead.dimH (h + 1)
          ({Y} : Set (ℕ → Fin 2)) = 1 :=
      ((hgamble (b := 2) (h := h + 1)
        (by decide) (by omega : 0 < h + 1) Y).1).1 hnormal'
    exact (ne_of_lt hupper) hdim'
  exact ⟨Y, hnormal, hnot⟩

/-- At every positive head count, a binary tape is jointly normal
at that count but not at the next count. -/
theorem affineHierarchy : AffineHierarchyStatement :=
  affineHierarchy_of_affineGambling affineGambling

end Agafonov.Algthermo

#check (Agafonov.Algthermo.affineHierarchy : Agafonov.Algthermo.AffineHierarchyStatement)
#print axioms Agafonov.Algthermo.hierarchyStream_fullDimension_separation
#print axioms Agafonov.Algthermo.affineHierarchy_of_affineGambling
#print axioms Agafonov.Algthermo.affineHierarchy
