import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.StableCapitalGeometry
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuity of the normalized word action

Bienvenu, Cifuentes and Gimbert, *Characterizing normality via automata
and random matrix products* (arXiv 2604.12457v1), Lemma 24, part (ii)
(p. 18, lines 25–33): for a surviving support stratum, the normalized
action `u ↦ u · w` of a word on positive unit rows is continuous. Part (i),
continuity of the risk, is `riskCont_risk_lipschitz` and
`riskCont_risk_continuity` in `RiskContinuity`.

The statement here is stronger than the printed one: the normalized action
of a word is continuous at every row whose image under the word has
nonzero mass, with no support stratum and no survival hypothesis for other
rows or other words. On a stratum where every row survives every word, the
printed continuity on `U_m^+(E)` is the restriction of this map.
-/

namespace Agafonov

open Topology

/-- The normalized action of a word on a row: the image row divided by
its mass. Bienvenu–Cifuentes–Gimbert, Lemma 24, the map `u ↦ u · w`. -/
noncomputable def normalizedWordAction {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (w : List (Fin q))
    (u : Fin m → ℝ) : Fin m → ℝ :=
  (RowMass (Matrix.vecMul u (wordMatrixList M w)))⁻¹ •
    Matrix.vecMul u (wordMatrixList M w)

private theorem vecMul_continuous {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun u : Fin m → ℝ => Matrix.vecMul u A) := by
  apply continuous_pi
  intro j
  simp only [Matrix.vecMul, dotProduct]
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).mul continuous_const)

private theorem rowMass_continuous {m : ℕ} :
    Continuous (fun v : Fin m → ℝ => RowMass v) := by
  unfold RowMass
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

/-- The normalized action of a word is continuous on the set of rows whose
image has nonzero mass. Bienvenu–Cifuentes–Gimbert, Lemma 24 (ii), in a
form without a support stratum or survival hypothesis. -/
theorem normalizedWordAction_continuousOn {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (w : List (Fin q)) :
    ContinuousOn (normalizedWordAction M w)
      {u | RowMass (Matrix.vecMul u (wordMatrixList M w)) ≠ 0} := by
  have hlin := vecMul_continuous (wordMatrixList M w)
  have hmass : Continuous
      (fun u : Fin m → ℝ => RowMass (Matrix.vecMul u (wordMatrixList M w))) :=
    rowMass_continuous.comp hlin
  exact (hmass.continuousOn.inv₀ (fun u hu => hu)).smul hlin.continuousOn

/-- Pointwise form: the normalized action is continuous at every row whose
image under the word has nonzero mass. -/
theorem normalizedWordAction_continuousAt {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (w : List (Fin q))
    (u : Fin m → ℝ)
    (hu : RowMass (Matrix.vecMul u (wordMatrixList M w)) ≠ 0) :
    ContinuousAt (normalizedWordAction M w) u := by
  have hopen : IsOpen
      {u : Fin m → ℝ | RowMass (Matrix.vecMul u (wordMatrixList M w)) ≠ 0} :=
    isOpen_ne_fun (rowMass_continuous.comp (vecMul_continuous _))
      continuous_const
  exact (normalizedWordAction_continuousOn M w).continuousAt
    (hopen.mem_nhds hu)

/-- The normalized action has mass one wherever it is defined. -/
theorem normalizedWordAction_rowMass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (w : List (Fin q))
    (u : Fin m → ℝ)
    (hu : RowMass (Matrix.vecMul u (wordMatrixList M w)) ≠ 0) :
    RowMass (normalizedWordAction M w u) = 1 := by
  unfold normalizedWordAction RowMass
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hu

#print axioms Agafonov.normalizedWordAction_continuousOn
#print axioms Agafonov.normalizedWordAction_continuousAt
#print axioms Agafonov.normalizedWordAction_rowMass

end Agafonov
