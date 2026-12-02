import Agafonov.MatrixNormality.ProjectiveMixing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Geometric convergence of pseudo-mixing matrix products

This is the nonempty-support, positive-iterate form of Proposition 27 of
Bienvenu–Cifuentes–Gimbert, *Characterizing normality via automata and
random matrix products* (arXiv:2604.12457v1).  The proof constructs the
limiting positive direction through the normalized matrix iteration.
-/

namespace Agafonov

open scoped BigOperators

private theorem pmNonneg {m : ℕ} {E : Finset (Fin m)}
    {u : Fin m → ℝ} (hu : HasPosSupport E u) (i : Fin m) :
    0 ≤ u i := by
  by_cases hi : i ∈ E
  · exact (hu.1 i hi).le
  · rw [hu.2 i hi]

private theorem pmSumPos {m : ℕ} (E : Finset (Fin m))
    (hE : E.Nonempty) (u : Fin m → ℝ)
    (hu : HasPosSupport E u) :
    0 < ∑ i, u i := by
  classical
  rw [Finset.sum_pos_iff_of_nonneg]
  · obtain ⟨i, hi⟩ := hE
    exact ⟨i, Finset.mem_univ _, hu.1 i hi⟩
  · intro i _
    exact pmNonneg hu i

/-- Normalization by total positive mass. -/
private noncomputable def pmNormalize {m : ℕ}
    (u : Fin m → ℝ) : Fin m → ℝ :=
  (∑ i, u i)⁻¹ • u

private theorem pmNormalizeSupport {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    HasPosSupport E (pmNormalize u) := by
  have hs := pmSumPos E hE u hu
  constructor
  · intro i hi
    change 0 < (∑ j, u j)⁻¹ * u i
    exact mul_pos (inv_pos.mpr hs) (hu.1 i hi)
  · intro i hi
    change (∑ j, u j)⁻¹ * u i = 0
    rw [hu.2 i hi, mul_zero]

private theorem pmNormalizeUnit {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    (∑ i, pmNormalize u i) = 1 := by
  have hs := pmSumPos E hE u hu
  change (∑ i, (∑ j, u j)⁻¹ * u i) = 1
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ hs.ne'

/-- One normalized pseudo-mixing step. -/
private noncomputable def pmStep {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    Fin m → ℝ :=
  pmNormalize (Matrix.vecMul u W)

private theorem pmStepSupport {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (E : Finset (Fin m))
    (hE : E.Nonempty) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    HasPosSupport E (pmStep W u) := by
  exact pmNormalizeSupport E hE _ (pseudoMixes_vecMul_support W hW E hmix u hu)

private theorem pmStepUnit {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (E : Finset (Fin m))
    (hE : E.Nonempty) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    (∑ i, pmStep W u i) = 1 := by
  exact pmNormalizeUnit E hE _ (pseudoMixes_vecMul_support W hW E hmix u hu)

private theorem pmStepDist {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (E : Finset (Fin m))
    (hE : E.Nonempty) (hmix : PseudoMixes W E)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v) :
    HilbertDist E (pmStep W u) (pmStep W v) =
      HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) := by
  have huW := pseudoMixes_vecMul_support W hW E hmix u hu
  have hvW := pseudoMixes_vecMul_support W hW E hmix v hv
  have hsU := pmSumPos E hE (Matrix.vecMul u W) huW
  have hsV := pmSumPos E hE (Matrix.vecMul v W) hvW
  simpa only [pmStep, pmNormalize, Pi.smul_def, smul_eq_mul] using
    (hilbert_scale E (Matrix.vecMul u W) (Matrix.vecMul v W)
      huW hvW
      (∑ i, Matrix.vecMul u W i)⁻¹
      (∑ i, Matrix.vecMul v W i)⁻¹
      (inv_pos.mpr hsU) (inv_pos.mpr hsV))

/-- Live rows are precisely those rows in the source support that
reach every output coordinate of the same support. -/
private noncomputable def pmLive {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact E.filter (fun i => ∀ j, 0 < W i j ↔ j ∈ E)

private theorem pmLiveMem {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (i : Fin m) :
    i ∈ pmLive W E ↔
      i ∈ E ∧ (∀ j, 0 < W i j ↔ j ∈ E) := by
  classical
  simp [pmLive]

private theorem pmLiveSubset {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) :
    pmLive W E ⊆ E := by
  intro i hi
  exact ((pmLiveMem W E i).1 hi).1

private theorem pmLiveNonempty {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    (pmLive W E).Nonempty := by
  obtain ⟨j, hj⟩ := hE
  obtain ⟨i, hi, hij⟩ := (hmix.1 j).2 hj
  rcases hmix.2 i hi with hrow | hzero
  · exact ⟨i, (pmLiveMem W E i).2 ⟨hi, hrow⟩⟩
  · rw [hzero j] at hij
    exact False.elim (lt_irrefl (0 : ℝ) hij)

private theorem pmDeadZero {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (i : Fin m) (hi : i ∈ E)
    (hdead : i ∉ pmLive W E) (j : Fin m) :
    W i j = 0 := by
  rcases hmix.2 i hi with hrow | hzero
  · exact False.elim (hdead ((pmLiveMem W E i).2 ⟨hi, hrow⟩))
  · exact hzero j

private theorem pmLiveSum {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) (j : Fin m) :
    Matrix.vecMul u W j =
      ∑ i ∈ pmLive W E, (u i * W i j) := by
  classical
  change (∑ i : Fin m, u i * W i j) = _
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hiNot
  by_cases hi : i ∈ E
  · rw [pmDeadZero W E hmix i hi hiNot j]
    simp
  · rw [hu.2 i hi]
    simp

/-- The rectangular live-row block has uniform positive lower and
upper entry bounds. These give corresponding bounds for each image
coordinate in terms of the total mass on the live rows. -/
private theorem pmBandExists {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ u : Fin m → ℝ, HasPosSupport E u →
        ∃ t : ℝ, 0 < t ∧
          ∀ j ∈ E, a * t ≤ Matrix.vecMul u W j ∧
            Matrix.vecMul u W j ≤ b * t := by
  classical
  let R := pmLive W E
  have hR : R.Nonempty := pmLiveNonempty W E hE hmix
  let values : Finset ℝ :=
    (R.product E).image (fun p => W p.1 p.2)
  have hv : values.Nonempty := by
    obtain ⟨i, hi⟩ := hR
    obtain ⟨j, hj⟩ := hE
    refine ⟨W i j, ?_⟩
    exact Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
  let a := values.min' hv
  let b := values.max' hv
  have ha : 0 < a := by
    obtain ⟨⟨i, j⟩, hp, heq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem values hv)
    have hi : i ∈ R := (Finset.mem_product.mp hp).1
    have hj : j ∈ E := (Finset.mem_product.mp hp).2
    show 0 < values.min' hv; rw [← heq]; exact (((pmLiveMem W E i).1 hi).2 j).2 hj
  have hab : a ≤ b := Finset.min'_le_max' values hv
  have hWbounds : ∀ i ∈ R, ∀ j ∈ E,
      a ≤ W i j ∧ W i j ≤ b := by
    intro i hi j hj
    have hmem : W i j ∈ values :=
      Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
    exact ⟨Finset.min'_le values _ hmem, Finset.le_max' values _ hmem⟩
  refine ⟨a, b, ha, hab, ?_⟩
  intro u hu
  let t : ℝ := ∑ i ∈ R, u i
  have ht : 0 < t := by
    change 0 < ∑ i ∈ R, u i
    rw [Finset.sum_pos_iff_of_nonneg]
    · obtain ⟨i, hi⟩ := hR
      exact ⟨i, hi, hu.1 i (pmLiveSubset W E hi)⟩
    · intro i hi
      exact (hu.1 i (pmLiveSubset W E hi)).le
  refine ⟨t, ht, ?_⟩
  intro j hj
  have heq := pmLiveSum W E hmix u hu j
  constructor
  · calc
      a * t = ∑ i ∈ R, (a * u i) := by
        dsimp [t]
        rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ R, (u i * W i j) := by
        apply Finset.sum_le_sum
        intro i hi
        have hui := (hu.1 i (pmLiveSubset W E hi)).le
        calc
          a * u i ≤ W i j * u i :=
            mul_le_mul_of_nonneg_right (hWbounds i hi j hj).1 hui
          _ = u i * W i j := mul_comm _ _
      _ = Matrix.vecMul u W j := heq.symm
  · calc
      Matrix.vecMul u W j = ∑ i ∈ R, (u i * W i j) := heq
      _ ≤ ∑ i ∈ R, (b * u i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hui := (hu.1 i (pmLiveSubset W E hi)).le
        calc
          u i * W i j = W i j * u i := mul_comm _ _
          _ ≤ b * u i :=
            mul_le_mul_of_nonneg_right (hWbounds i hi j hj).2 hui
      _ = b * t := by
        dsimp [t]
        rw [Finset.mul_sum]

private theorem pmOutputRatioBound {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hband : ∀ u : Fin m → ℝ, HasPosSupport E u →
      ∃ t : ℝ, 0 < t ∧
        ∀ j ∈ E, a * t ≤ Matrix.vecMul u W j ∧
          Matrix.vecMul u W j ≤ b * t)
    (u : Fin m → ℝ) (hu : HasPosSupport E u)
    (j k : Fin m) (hj : j ∈ E) (hk : k ∈ E) :
    Matrix.vecMul u W j / Matrix.vecMul u W k ≤ b / a := by
  obtain ⟨t, _, ht⟩ := hband u hu
  have hku := (pseudoMixes_vecMul_support W hW E hmix u hu).1 k hk
  have hb : 0 < b := ha.trans_le hab
  have hleft :=
    mul_le_mul_of_nonneg_left (ht j hj).2 ha.le
  have hright :=
    mul_le_mul_of_nonneg_left (ht k hk).1 hb.le
  apply (div_le_div_iff₀ hku ha).2
  nlinarith [hleft, hright]

/-- A pairwise oscillation bound is an upper bound for Hilbert distance.
This unfolds Definition 10, including its private finite-oscillation
implementation, rather than assuming a new distance axiom. -/
private theorem pmHilbertLeOfPairwise {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ) (D : ℝ)
    (h : ∀ i ∈ E, ∀ j ∈ E,
      Real.log (u i / v i) - Real.log (u j / v j) ≤ D) :
    HilbertDist E u v ≤ D := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (u i / v i)
  have hbelow (i : Fin m) (hi : i ∈ E) :
      f i - D ≤ E.inf' hE f := by
    apply Finset.le_inf' hE f
    intro j hj
    have := h i hi j hj; dsimp only [f]; linarith
  have habove : E.sup' hE f ≤ E.inf' hE f + D := by
    apply Finset.sup'_le hE f
    intro i hi
    linarith [hbelow i hi]
  change (if h : E.Nonempty then
    E.sup' h (fun i => Real.log (u i / v i)) -
      E.inf' h (fun i => Real.log (u i / v i)) else 0) ≤ D
  simp only [dif_pos hE]
  change E.sup' hE f - E.inf' hE f ≤ D
  linarith

private theorem pmHilbertPairLe {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ) (D : ℝ)
    (hD : HilbertDist E u v ≤ D)
    (i j : Fin m) (hi : i ∈ E) (hj : j ∈ E) :
    Real.log (u i / v i) - Real.log (u j / v j) ≤ D := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (u i / v i)
  have hisup : f i ≤ E.sup' hE f := Finset.le_sup' f hi
  have hjinf : E.inf' hE f ≤ f j := Finset.inf'_le f hj
  change (if h : E.Nonempty then
    E.sup' h (fun k => Real.log (u k / v k)) -
      E.inf' h (fun k => Real.log (u k / v k)) else 0) ≤ D at hD
  simp only [dif_pos hE] at hD
  change E.sup' hE f - E.inf' hE f ≤ D at hD
  linarith

private theorem pmLogCross (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    Real.log (a / b) - Real.log (c / d) =
      Real.log (a / c) + Real.log (d / b) := by
  rw [Real.log_div ha.ne' hb.ne',
    Real.log_div hc.ne' hd.ne',
    Real.log_div ha.ne' hc.ne',
    Real.log_div hd.ne' hb.ne']
  ring

private theorem pmImageBound {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hband : ∀ u : Fin m → ℝ, HasPosSupport E u →
      ∃ t : ℝ, 0 < t ∧
        ∀ j ∈ E, a * t ≤ Matrix.vecMul u W j ∧
          Matrix.vecMul u W j ≤ b * t)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v) :
    HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
      2 * Real.log (b / a) := by
  have huW := pseudoMixes_vecMul_support W hW E hmix u hu
  have hvW := pseudoMixes_vecMul_support W hW E hmix v hv
  apply pmHilbertLeOfPairwise E hE _ _ _
  intro j hj k hk
  have hratioU :=
    pmOutputRatioBound W hW E hmix a b ha hab hband u hu j k hj hk
  have hratioV :=
    pmOutputRatioBound W hW E hmix a b ha hab hband v hv k j hk hj
  have hlogU := Real.log_le_log
    (div_pos (huW.1 j hj) (huW.1 k hk)) hratioU
  have hlogV := Real.log_le_log
    (div_pos (hvW.1 k hk) (hvW.1 j hj)) hratioV
  calc
    Real.log (Matrix.vecMul u W j / Matrix.vecMul v W j) -
        Real.log (Matrix.vecMul u W k / Matrix.vecMul v W k) =
        Real.log (Matrix.vecMul u W j / Matrix.vecMul u W k) +
        Real.log (Matrix.vecMul v W k / Matrix.vecMul v W j) :=
          pmLogCross _ _ _ _
            (huW.1 j hj) (hvW.1 j hj)
            (huW.1 k hk) (hvW.1 k hk)
    _ ≤ Real.log (b / a) + Real.log (b / a) :=
      add_le_add hlogU hlogV
    _ = 2 * Real.log (b / a) := by ring

/-- Finite diameter of the first image, Proposition 27, p. 21.
Strictly positive entries on the live rectangle bound cross-column
ratios independently of the starting positive row. -/
private theorem pmImageDiameter {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ u v : Fin m → ℝ, HasPosSupport E u →
        HasPosSupport E v →
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤ D := by
  obtain ⟨a, b, ha, hab, hband⟩ := pmBandExists W E hE hmix
  refine ⟨2 * Real.log (b / a), ?_, ?_⟩
  · have hratio : 1 ≤ b / a := (one_le_div ha).mpr hab
    exact mul_nonneg (by norm_num) (Real.log_nonneg hratio)
  · intro u v hu hv
    exact pmImageBound W hW E hE hmix a b ha hab hband u v hu hv

private theorem pmExistsSupportedGe {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (huOne : ∑ i, u i = 1) (hvOne : ∑ i, v i = 1) :
    ∃ i ∈ E, v i ≤ u i := by
  classical
  by_contra hh
  have hlt : ∀ i ∈ E, u i < v i := by
    intro i hi
    have hn : ¬ v i ≤ u i := by
      intro hle
      exact hh ⟨i, hi, hle⟩
    exact lt_of_not_ge hn
  have hsum : (∑ i, u i) < ∑ i, v i := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ E
      · exact (hlt i hi).le
      · rw [hu.2 i hi, hv.2 i hi]
    · obtain ⟨i, hi⟩ := hE
      exact ⟨i, Finset.mem_univ _, hlt i hi⟩
  rw [huOne, hvOne] at hsum
  exact (lt_irrefl (1 : ℝ)) hsum

/-- Uniform positive lower bound for each coordinate of a normalized
row in a bounded projective ball about a fixed positive unit row. -/
private theorem pmLowerFromDist {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (huOne : ∑ i, u i = 1) (hvOne : ∑ i, v i = 1)
    (D : ℝ) (hD : HilbertDist E u v ≤ D)
    (j : Fin m) (hj : j ∈ E) :
    Real.exp (-D) * v j ≤ u j := by
  obtain ⟨i, hi, hge⟩ :=
    pmExistsSupportedGe E hE u v hu hv huOne hvOne
  have hlogNonneg : 0 ≤ Real.log (u i / v i) := by
    apply Real.log_nonneg
    exact (one_le_div (hv.1 i hi)).mpr hge
  have hpair := pmHilbertPairLe E hE u v D hD i j hi hj
  have hlogLower : -D ≤ Real.log (u j / v j) := by
    linarith
  have hexp : Real.exp (-D) ≤ u j / v j := by
    have h := Real.exp_le_exp.mpr hlogLower
    rwa [Real.exp_log (div_pos (hu.1 j hj) (hv.1 j hj))] at h
  exact (le_div_iff₀ (hv.1 j hj)).mp hexp

/-- Recursively normalized orbit, beginning after the first application
of the pseudo-mixing matrix. -/
private noncomputable def pmOrbit {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => pmStep W u
  | n + 1 => pmStep W (pmOrbit W u n)

private theorem pmOrbitSupport {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u)
    (n : ℕ) :
    HasPosSupport E (pmOrbit W u n) := by
  induction n with
  | zero => exact pmStepSupport W hW E hE hmix u hu
  | succ n ih => exact pmStepSupport W hW E hE hmix _ ih

private theorem pmOrbitUnit {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u)
    (n : ℕ) :
    (∑ i, pmOrbit W u n i) = 1 := by
  cases n with
  | zero => exact pmStepUnit W hW E hE hmix u hu
  | succ n =>
      exact pmStepUnit W hW E hE hmix _
        (pmOrbitSupport W hW E hE hmix u hu n)

/-- Termwise convergence implies convergence of a finite sum. -/
private theorem pmTendstoFiniteSum {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n)
      Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s his ih =>
      have hi := h i (Finset.mem_insert_self i s)
      have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert his] using hi.add hs

private theorem pmVecMulTendsto {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (y : ℕ → Fin m → ℝ) (x : Fin m → ℝ)
    (hy : ∀ j, Filter.Tendsto (fun n => y n j)
      Filter.atTop (nhds (x j)))
    (j : Fin m) :
    Filter.Tendsto (fun n => Matrix.vecMul (y n) W j)
      Filter.atTop (nhds (Matrix.vecMul x W j)) := by
  change Filter.Tendsto
    (fun n => ∑ i : Fin m, (y n i * W i j))
    Filter.atTop (nhds (∑ i : Fin m, (x i * W i j)))
  apply pmTendstoFiniteSum (Finset.univ : Finset (Fin m))
    (fun i n => y n i * W i j) (fun i => x i * W i j)
  intro i _
  exact (hy i).mul tendsto_const_nhds

/-- Existence of the normalized positive eigen-direction by complete
real-coordinate limits of the contractive normalized orbit.
The first-image diameter controls the successive differences, and
also prevents the limit from approaching the boundary of the simplex. -/
private theorem pmFixedDirection {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E)
    (D τ : ℝ) (hD : 0 ≤ D)
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (hcontr : ∀ u v : Fin m → ℝ,
      HasPosSupport E u → HasPosSupport E v →
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
          τ * HilbertDist E u v)
    (hdiam : ∀ u v : Fin m → ℝ,
      HasPosSupport E u → HasPosSupport E v →
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤ D) :
    ∃ x : Fin m → ℝ, HasPosSupport E x ∧
      (∑ i, x i) = 1 ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          Matrix.vecMul x W = fun j => ρ * x j := by
  classical
  let u₀ : Fin m → ℝ := fun i => if i ∈ E then 1 else 0
  have hu₀ : HasPosSupport E u₀ := by
    constructor
    · intro i hi
      simp [u₀, hi]
    · intro i hi
      simp [u₀, hi]
  let y : ℕ → Fin m → ℝ := pmOrbit W u₀
  have hySupport (n : ℕ) : HasPosSupport E (y n) :=
    pmOrbitSupport W hW E hE hmix u₀ hu₀ n
  have hyUnit (n : ℕ) : (∑ i, y n i) = 1 :=
    pmOrbitUnit W hW E hE hmix u₀ hu₀ n
  have hstepContr (u v : Fin m → ℝ)
      (hu : HasPosSupport E u) (hv : HasPosSupport E v) :
      HilbertDist E (pmStep W u) (pmStep W v) ≤
        τ * HilbertDist E u v := by
    rw [pmStepDist W hW E hE hmix u v hu hv]
    exact hcontr u v hu hv
  have hadj (n : ℕ) :
      HilbertDist E (y n) (y (n + 1)) ≤ D * τ ^ n := by
    induction n with
    | zero =>
        have hb := hdiam u₀ (pmStep W u₀) hu₀
          (pmStepSupport W hW E hE hmix u₀ hu₀)
        have heq := pmStepDist W hW E hE hmix
          u₀ (pmStep W u₀) hu₀
          (pmStepSupport W hW E hE hmix u₀ hu₀)
        simpa only [y, pmOrbit, pow_zero, mul_one] using heq.trans_le hb
    | succ n ih =>
        calc
          HilbertDist E (y (n + 1)) (y ((n + 1) + 1)) =
              HilbertDist E (pmStep W (y n))
                (pmStep W (y (n + 1))) := rfl
          _ ≤ τ * HilbertDist E (y n) (y (n + 1)) :=
            hstepContr _ _ (hySupport n) (hySupport (n + 1))
          _ ≤ τ * (D * τ ^ n) :=
            mul_le_mul_of_nonneg_left ih hτpos.le
          _ = D * τ ^ (n + 1) := by rw [pow_succ]; ring
  have hcoord (j : Fin m) (n : ℕ) :
      dist (y n j) (y (n + 1) j) ≤ D * τ ^ n := by
    have hsingle :
        |y n j - y (n + 1) j| ≤
          ∑ i : Fin m, |y n i - y (n + 1) i| :=
      Finset.single_le_sum
        (fun i _ => abs_nonneg (y n i - y (n + 1) i))
        (Finset.mem_univ j)
    have hlone := hilbert_lone_le E hE
      (y n) (y (n + 1)) (hySupport n) (hySupport (n + 1))
      (hyUnit n) (hyUnit (n + 1))
    simpa only [Real.dist_eq] using hsingle.trans (hlone.trans (hadj n))
  have hexists (j : Fin m) :
      ∃ z : ℝ, Filter.Tendsto (fun n => y n j)
        Filter.atTop (nhds z) := by
    have hcauchy : CauchySeq (fun n => y n j) :=
      cauchySeq_of_le_geometric τ D hτlt (hcoord j)
    exact CompleteSpace.complete hcauchy
  choose x hx using hexists
  have himage (n : ℕ) :
      HilbertDist E (y n) (y 0) ≤ D := by
    cases n with
    | zero =>
        simpa only [hilbert_self E (y 0) (hySupport 0)] using hD
    | succ n =>
        have hb := hdiam (y n) u₀ (hySupport n) hu₀
        have heq := pmStepDist W hW E hE hmix
          (y n) u₀ (hySupport n) hu₀
        simpa only [y, pmOrbit] using heq.trans_le hb
  have hxSupport : HasPosSupport E x := by
    constructor
    · intro j hj
      have hlow (n : ℕ) :
          Real.exp (-D) * y 0 j ≤ y n j :=
        pmLowerFromDist E hE (y n) (y 0)
          (hySupport n) (hySupport 0)
          (hyUnit n) (hyUnit 0) D (himage n) j hj
      have hlimit :
          Real.exp (-D) * y 0 j ≤ x j :=
        ge_of_tendsto (hx j) (Filter.Eventually.of_forall hlow)
      exact (mul_pos (Real.exp_pos _) ((hySupport 0).1 j hj)).trans_le hlimit
    · intro j hj
      have hz : (fun n : ℕ => y n j) = fun _ => (0 : ℝ) := by
        funext n
        exact (hySupport n).2 j hj
      have hjlim := hx j
      rw [hz] at hjlim
      exact tendsto_nhds_unique hjlim tendsto_const_nhds
  have hxUnit : (∑ i, x i) = 1 := by
    have hsum := pmTendstoFiniteSum (Finset.univ : Finset (Fin m))
      (fun i n => y n i) x (by intro i _; exact hx i)
    have hconst :
        Filter.Tendsto (fun n => ∑ i, y n i)
          Filter.atTop (nhds (1 : ℝ)) := by
      have heq : (fun n => ∑ i, y n i) = fun _ : ℕ => (1 : ℝ) :=
        funext (fun n => hyUnit n)
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum hconst
  have hmat (j : Fin m) :
      Filter.Tendsto (fun n => Matrix.vecMul (y n) W j)
        Filter.atTop (nhds (Matrix.vecMul x W j)) :=
    pmVecMulTendsto W y x hx j
  let ρ : ℝ := ∑ i, Matrix.vecMul x W i
  have hxW := pseudoMixes_vecMul_support W hW E hmix x hxSupport
  have hρ : 0 < ρ := pmSumPos E hE _ hxW
  have hsumW :
      Filter.Tendsto (fun n => ∑ i, Matrix.vecMul (y n) W i)
        Filter.atTop (nhds ρ) :=
    pmTendstoFiniteSum (Finset.univ : Finset (Fin m))
      (fun i n => Matrix.vecMul (y n) W i)
      (fun i => Matrix.vecMul x W i)
      (by intro i _; exact hmat i)
  have hshift (j : Fin m) :
      Filter.Tendsto (fun n => y (n + 1) j)
        Filter.atTop (nhds (x j)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (hx j)
  have hrec (n : ℕ) (j : Fin m) :
      y (n + 1) j *
          (∑ i, Matrix.vecMul (y n) W i) =
        Matrix.vecMul (y n) W j := by
    have hs := pmSumPos E hE _
      (pseudoMixes_vecMul_support W hW E hmix (y n) (hySupport n))
    change
      ((∑ i, Matrix.vecMul (y n) W i)⁻¹ *
        Matrix.vecMul (y n) W j) *
          (∑ i, Matrix.vecMul (y n) W i) =
        Matrix.vecMul (y n) W j
    calc
      _ = ((∑ i, Matrix.vecMul (y n) W i)⁻¹ *
          (∑ i, Matrix.vecMul (y n) W i)) *
            Matrix.vecMul (y n) W j := by ring
      _ = Matrix.vecMul (y n) W j := by
        rw [inv_mul_cancel₀ hs.ne', one_mul]
  have hEigen : Matrix.vecMul x W = fun j => ρ * x j := by
    funext j
    have hleft :
        Filter.Tendsto
          (fun n => y (n + 1) j *
            (∑ i, Matrix.vecMul (y n) W i))
          Filter.atTop (nhds (x j * ρ)) :=
      (hshift j).mul hsumW
    have hright :
        Filter.Tendsto
          (fun n => y (n + 1) j *
            (∑ i, Matrix.vecMul (y n) W i))
          Filter.atTop (nhds (Matrix.vecMul x W j)) := by
      have heq :
          (fun n => y (n + 1) j *
            (∑ i, Matrix.vecMul (y n) W i)) =
          (fun n => Matrix.vecMul (y n) W j) :=
        funext (fun n => hrec n j)
      rw [heq]
      exact hmat j
    have hlimEq : x j * ρ = Matrix.vecMul x W j :=
      tendsto_nhds_unique hleft hright
    calc
      Matrix.vecMul x W j = x j * ρ := hlimEq.symm
      _ = ρ * x j := mul_comm _ _
  exact ⟨x, hxSupport, hxUnit, ρ, hρ, hEigen⟩

/-- Every positive-support row keeps the same positive support under
every power of a pseudo-mixing matrix. -/
private theorem pmPowerSupport {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u)
    (n : ℕ) :
    HasPosSupport E (Matrix.vecMul u (W ^ n)) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact pseudoMixes_vecMul_support W hW E hmix _ ih

/-- Repeated pseudo-mixing contracts distance to a positive eigen-direction.
Scaling invariance eliminates the eigenvalue from the distance. -/
private theorem pmPowerRate {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (τ : ℝ) (hτpos : 0 < τ)
    (hcontr : ∀ u v : Fin m → ℝ,
      HasPosSupport E u → HasPosSupport E v →
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
          τ * HilbertDist E u v)
    (u x : Fin m → ℝ)
    (hu : HasPosSupport E u) (hx : HasPosSupport E x)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hEigen : Matrix.vecMul x W = fun j => ρ * x j)
    (n : ℕ) :
    HilbertDist E (Matrix.vecMul u (W ^ (n + 1))) x ≤
      τ ^ n * HilbertDist E (Matrix.vecMul u W) x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hy := pmPowerSupport W hW E hmix u hu (n + 1)
      have hyW := pseudoMixes_vecMul_support W hW E hmix _ hy
      have heqPower :
          Matrix.vecMul u (W ^ ((n + 1) + 1)) =
            Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W := by
        rw [pow_succ, ← Matrix.vecMul_vecMul]
      have heqDist :
          HilbertDist E (Matrix.vecMul u (W ^ ((n + 1) + 1))) x =
          HilbertDist E
            (Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W)
            (Matrix.vecMul x W) := by
        rw [heqPower, hEigen]
        simpa only [one_mul] using
          (hilbert_scale E
            (Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W)
            x hyW hx 1 ρ (by norm_num) hρ).symm
      calc
        HilbertDist E (Matrix.vecMul u (W ^ ((n + 1) + 1))) x =
            HilbertDist E
              (Matrix.vecMul (Matrix.vecMul u (W ^ (n + 1))) W)
              (Matrix.vecMul x W) := heqDist
        _ ≤ τ * HilbertDist E (Matrix.vecMul u (W ^ (n + 1))) x :=
          hcontr _ x hy hx
        _ ≤ τ * (τ ^ n * HilbertDist E (Matrix.vecMul u W) x) :=
          mul_le_mul_of_nonneg_left ih hτpos.le
        _ = τ ^ (n + 1) * HilbertDist E (Matrix.vecMul u W) x := by
          rw [pow_succ]
          ring

/-- Repaired Proposition 27 of Bienvenu–Cifuentes–Gimbert
(arXiv:2604.12457v1, pp. 21–22): the nonempty pseudo-mixed
support admits a normalized positive left eigenvector, and every
positive starting direction converges to it uniformly at a geometric
rate from the first application onward. -/
theorem pseudoMixes_geometric_convergence {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    ∃ x : Fin m → ℝ, HasPosSupport E x ∧ (∑ i, x i) = 1 ∧
      (∃ ρ : ℝ, 0 < ρ ∧ Matrix.vecMul x W = fun j => ρ * x j) ∧
      ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ τ < 1 ∧
        ∀ u : Fin m → ℝ, HasPosSupport E u → ∀ k : ℕ, 1 ≤ k →
          HilbertDist E (Matrix.vecMul u (W ^ k)) x ≤ c * τ ^ k := by
  classical
  obtain ⟨D, hD, hdiam⟩ := pmImageDiameter W hW E hE hmix
  obtain ⟨τ, hτpos, hτlt, hcontr⟩ :=
    pseudoMixes_contraction W hW E hE hmix
  obtain ⟨x, hx, hxUnit, ρ, hρ, hEigen⟩ :=
    pmFixedDirection W hW E hE hmix D τ
      hD hτpos hτlt hcontr hdiam
  let c : ℝ := (D + 1) / τ
  have hc : 0 < c := div_pos (by linarith) hτpos
  refine ⟨x, hx, hxUnit, ⟨ρ, hρ, hEigen⟩, c, τ, hc, hτpos, hτlt, ?_⟩
  intro u hu k hk
  have huW := pseudoMixes_vecMul_support W hW E hmix u hu
  have hfirstEq :
      HilbertDist E (Matrix.vecMul u W) x =
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul x W) := by
    rw [hEigen]
    simpa only [one_mul] using
      (hilbert_scale E (Matrix.vecMul u W) x huW hx
        1 ρ (by norm_num) hρ).symm
  have hfirst :
      HilbertDist E (Matrix.vecMul u W) x ≤ D := by
    rw [hfirstEq]
    exact hdiam u x hu hx
  cases k with
  | zero => omega
  | succ n =>
      have hpow :
          0 ≤ τ ^ n := pow_nonneg hτpos.le n
      calc
        HilbertDist E (Matrix.vecMul u (W ^ (n + 1))) x ≤
            τ ^ n * HilbertDist E (Matrix.vecMul u W) x :=
          pmPowerRate W hW E hmix τ hτpos hcontr
            u x hu hx ρ hρ hEigen n
        _ ≤ τ ^ n * D :=
          mul_le_mul_of_nonneg_left hfirst hpow
        _ ≤ c * τ ^ (n + 1) := by
          calc
            τ ^ n * D ≤ τ ^ n * (D + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hpow
            _ = c * τ ^ (n + 1) := by
              dsimp [c]
              rw [pow_succ]
              field_simp [hτpos.ne']

end Agafonov

#print axioms Agafonov.pseudoMixes_geometric_convergence
