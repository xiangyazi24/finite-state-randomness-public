module
public import Agafonov.Algthermo.Affine.StageTestSums
@[expose] public section

/-!
# The tape of affine residual stages

The family of bounded affine tests at each depth determines the stage sample.
Each horizon exceeds the preceding horizon and the resulting late blocks are
disjoint. On each late stage and its preceding gap the tape equals the local
residual (note 35, §§3.4.1–3.4.5).
-/

namespace Agafonov.Algthermo.Affine

section
open Agafonov.Algthermo Filter
open scoped Classical
noncomputable section

/-- The base context at a stage records only the residue, late cutoff,
and uniform phase mesh. -/
def initialStagePartition (m : ℕ) (κ : ℝ) : AffinePastPartition := by
  classical
  exact ⟨[], 1, by decide, insert (κ, 0) (phaseMesh m)⟩

/-- The base cuts persist at all refinement depths. -/
theorem initialStagePartition_pairs_subset
    (m : ℕ) (κ : ℝ) (L : List PastForm) (A : ℕ) (hA : 0 < A) (j : ℕ) :
    (initialStagePartition m κ).pairs ⊆
      (pastPartitionChain (initialStagePartition m κ) L A hA j).pairs := by
  classical
  induction j with
  | zero => exact Finset.Subset.rfl
  | succ j ih => exact ih.trans Finset.subset_union_left

/-- A finite family of affine tests admits an arbitrarily long
large-variance stage with a small drop and valid lower coordinates. -/
theorem exists_simultaneous_stage {B : Type*} (z : ℕ → B) (P : B → Prop)
    (κ : ℝ) (hκ : 0 < κ)
    (h : ∀ D : PastContext, κ ≤ limsup (fun N =>
      empiricalFiberSquaredError (Finset.Icc 1 N) (fun t => if P (z t) then 1 else 0)
        (D.observe z N) / (N : ℝ)) atTop)
    (F : Finset OrderedAffineTest) (m U H : ℕ) (hm : 0 < m) :
    ∃ (N : ℕ) (C : AffinePastPartition) (L : List PastForm) (A : ℕ) (hA : 0 < A),
      H ≤ N ∧ (U : ℝ) < κ * (N : ℝ) ∧
      (κ, 0) ∈ C.pairs ∧ phaseMesh m ⊆ C.pairs ∧
      3 * κ * (N : ℝ) / 4 ≤ pastStageError (P ∘ z) z C N ∧
      pastStageError (P ∘ z) z C N - pastStageError (P ∘ z) z (C.refine L A hA) N ≤
        (N : ℝ) / (4 * (m : ℝ)) ∧
      ∀ f ∈ F, ∃ K, StageTestGeometry f.top f.lower C L A K ∧
        (f.top.cell K : ℝ) ≤ κ * (N : ℝ) ∧
        ∀ b ∈ f.lower, ∀ n ≥ K, U < b.cell n := by
  classical
  let L := F.toList.flatMap OrderedAffineTest.pastForms
  let A := ∏ f ∈ F, f.top.slope
  have hA : 0 < A := Finset.prod_pos fun f _ => f.top.positive
  let C₀ := initialStagePartition m κ
  let C := pastPartitionChain C₀ L A hA
  have getGeometry (j : ℕ) (f : OrderedAffineTest) (hf : f ∈ F) :=
    exists_stageTestGeometry f (C j) L A U
      (Finset.dvd_prod_of_mem (fun f : OrderedAffineTest => f.top.slope) hf)
      (fun p hp => List.mem_flatMap.mpr ⟨f, Finset.mem_toList.mpr hf, hp⟩)
  choose K hGeom hSep using getGeometry
  have hbeyond (b : ℝ) : ∀ᶠ N : ℕ in atTop, b < κ * (N : ℝ) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (b / κ)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have H' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    simpa only [mul_comm] using (div_lt_iff₀ hκ).mp (hN₀.trans_le H')
  have hsim : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.range m, ∀ f (hf : f ∈ F),
      (f.top.cell (K j f hf) : ℝ) ≤ κ * (N : ℝ) := by
    apply (eventually_all_finset _).mpr
    intro j _
    have hJ : ∀ᶠ N : ℕ in atTop, ∀ f ∈ F.attach,
        (f.val.top.cell (K j f.val f.property) : ℝ) ≤ κ * (N : ℝ) := by
      apply (eventually_all_finset F.attach).mpr
      intro f _
      exact (hbeyond (f.val.top.cell (K j f.val f.property) : ℝ)).mono (fun _ h => h.le)
    exact hJ.mono fun _ hN f hf => hN ⟨f, hf⟩ (Finset.mem_attach _ _)
  obtain ⟨V, hV⟩ := eventually_atTop.mp (hsim.and (hbeyond (U : ℝ)))
  obtain ⟨N, hN, j, hj, hlarge, hdrop⟩ :=
    exists_pastStage_of_limsup (P ∘ z) z C₀ L A hA κ hκ h m (max H V) hm
  have hp := initialStagePartition_pairs_subset m κ L A hA j
  have hV' := hV N ((le_max_right H V).trans hN)
  refine ⟨N, C j, L, A, hA, (le_max_left H V).trans hN, hV'.2,
    hp (Finset.mem_insert_self _ _), Finset.subset_insert _ _ |>.trans hp,
    hlarge, hdrop, ?_⟩
  intro f hf
  exact ⟨K j f hf, hGeom j f hf, hV'.1 j (Finset.mem_range.mpr hj) f hf, hSep j f hf⟩

end

end

section
open Agafonov.Algthermo Filter
noncomputable section

/-- The finite family of forms with slope at most d+1 and offset
between -d and d. -/
def affineFormsAtDepth (d : ℕ) : Finset AffineForm := by
  classical
  exact ((Finset.range (d + 1)).product (Finset.Icc (-(d : ℤ)) (d : ℤ))).image
    (fun p : ℕ × ℤ => ⟨p.1 + 1, Nat.succ_pos _, p.2⟩)

/-- Each individual positive-slope form belongs to all sufficiently
large boxes. -/
theorem eventually_mem_affineFormsAtDepth (f : AffineForm) :
    ∀ᶠ d in atTop, f ∈ affineFormsAtDepth d := by
  classical
  filter_upwards [eventually_ge_atTop (max f.slope f.offset.natAbs)] with d hd
  have hs := (le_max_left f.slope f.offset.natAbs).trans hd
  have ho := (le_max_right f.slope f.offset.natAbs).trans hd
  unfold affineFormsAtDepth
  refine Finset.mem_image.mpr ⟨(f.slope - 1, f.offset), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact (show -(d : ℤ) ≤ f.offset by omega)
    · exact (show f.offset ≤ (d : ℤ) by omega)
  · apply affineForm_pair_injective
    apply Prod.ext
    · simpa using Nat.sub_add_cancel f.positive
    · rfl

/-- Every finite family is included in a sufficiently large affine box. -/
theorem eventually_subset_affineFormsAtDepth (S : Finset AffineForm) :
    ∀ᶠ d in atTop, S ⊆ affineFormsAtDepth d := by
  exact (eventually_all_finset _).mpr fun f _ => eventually_mem_affineFormsAtDepth f

/-- At a fixed depth, include every nonempty family from its box. -/
def affineTestsAtDepth (d : ℕ) : Finset OrderedAffineTest := by
  classical
  let targets := (affineFormsAtDepth d).powerset.filter Finset.Nonempty
  exact targets.attach.image fun S => orderAffineTest S.1 (Finset.mem_filter.mp S.2).2

/-- Each ordered nonempty affine test eventually belongs to the stage family. -/
theorem eventually_mem_affineTestsAtDepth (S : Finset AffineForm) (hS : S.Nonempty) :
    ∀ᶠ d in atTop, orderAffineTest S hS ∈ affineTestsAtDepth d := by
  classical
  filter_upwards [eventually_subset_affineFormsAtDepth S] with d hd
  unfold affineTestsAtDepth
  exact Finset.mem_image.mpr
    ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hd, hS⟩⟩, by simp, rfl⟩

/-- The chosen top cell and lower set split the product of the original
distinct affine coordinates. -/
theorem orderAffineTest_prod (S : Finset AffineForm) (hS : S.Nonempty)
    (g : AffineForm → ℝ) :
    (∏ b ∈ S, g b) = g (orderAffineTest S hS).top *
      ∏ b ∈ (orderAffineTest S hS).lower, g b := by
  classical
  have ha := (Classical.choose_spec (exists_top_affineForm S hS)).1
  unfold orderAffineTest
  exact (Finset.mul_prod_erase _ _ ha).symm

end

end

section
open Agafonov.Algthermo Filter
noncomputable section

/-- The finite data of one stage in the residual schedule. -/
structure AffineResidualStage {B : Type*} (z : ℕ → B) (P : B → Prop)
    (κ : ℝ) (d U : ℕ) where
  horizon : ℕ
  coarse : AffinePastPartition
  maps : List PastForm
  modulusFactor : ℕ
  positive : 0 < modulusFactor
  growth : (d + 1) * (U + 1) ≤ horizon
  separation : (U : ℝ) < κ * (horizon : ℝ)
  cut_mem : (κ, 0) ∈ coarse.pairs
  mesh_subset : phaseMesh (d ^ 2) ⊆ coarse.pairs
  variance : 3 * κ * (horizon : ℝ) / 4 ≤ pastStageError (P ∘ z) z coarse horizon
  drop : pastStageError (P ∘ z) z coarse horizon -
    pastStageError (P ∘ z) z (coarse.refine maps modulusFactor positive) horizon ≤
      (horizon : ℝ) / (4 * ((d ^ 2 : ℕ) : ℝ))
  geometry : ∀ f ∈ affineTestsAtDepth d, ∃ K,
    StageTestGeometry f.top f.lower coarse maps modulusFactor K ∧
      (f.top.cell K : ℝ) ≤ κ * (horizon : ℝ) ∧
      ∀ b ∈ f.lower, ∀ n ≥ K, U < b.cell n

/-- The fixed family of this depth admits a stage beyond a prescribed
earlier horizon. -/
theorem nonempty_affineResidualStage {B : Type*} {z : ℕ → B} {P : B → Prop}
    {κ : ℝ} (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ)
    {d : ℕ} (hd : 0 < d) (U : ℕ) :
    Nonempty (AffineResidualStage z P κ d U) := by
  classical
  obtain ⟨N, C, L, A, hA, hH, hS, hcut, hm, hV, hdrop, hG⟩ :=
    exists_simultaneous_stage z P κ hκ h (affineTestsAtDepth d) (d^2) U
      ((d+1)*(U+1)) (pow_pos hd _)
  exact ⟨⟨N, C, L, A, hA, hH, hS, hcut, hm, hV, hdrop, hG⟩⟩

/-- At depth i+1, choose a stage after the preceding stage's horizon. -/
def residualSchedule {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
    (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ) :
    (i : ℕ) → Σ U, AffineResidualStage z P κ (i + 1) U
  | 0 => ⟨0, Classical.choice (nonempty_affineResidualStage hκ h (by decide) 0)⟩
  | i + 1 =>
      let U := (residualSchedule hκ h i).2.horizon
      ⟨U, Classical.choice (nonempty_affineResidualStage hκ h (Nat.succ_pos _) U)⟩

/-- The schedule records the previous horizon as the next lower cutoff. -/
theorem residualSchedule_prev {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
    (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ) (i : ℕ) :
    (residualSchedule hκ h (i+1)).1 = (residualSchedule hκ h i).2.horizon := rfl

end

end

section
open Agafonov.Algthermo Filter
noncomputable section

variable {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
variable (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ)

abbrev stage (i : ℕ) := (residualSchedule hκ h i).2

/-- The physical sampling horizon at each selected stage. -/
def residualHorizon (i : ℕ) : ℕ := (stage hκ h i).horizon

/-- The physical cutoff preceding the current stage. -/
def residualPreceding (i : ℕ) : ℕ := (residualSchedule hκ h i).1

/-- Membership in the late part of a stage. -/
def residualBlock (i t : ℕ) : Prop :=
  t ∈ Finset.Icc 1 (residualHorizon hκ h i) ∧ κ * (residualHorizon hκ h i : ℝ) < (t : ℝ)

/-- The stage-local residual in physical coordinates. -/
def localResidual (i t : ℕ) : ℝ :=
  stageResidual (P ∘ z) z (stage hκ h i).coarse κ (residualHorizon hκ h i) t

/-- The residual on the full tape, with zero in every gap. -/
def residualTape (t : ℕ) : ℝ := by
  classical
  exact if ht : ∃ i, residualBlock hκ h i t then
    localResidual hκ h (Classical.choose ht) t else 0

/-- The next horizon is at least twice the previous horizon. -/
theorem residualHorizon_double (i : ℕ) :
    2 * residualHorizon hκ h i ≤ residualHorizon hκ h (i+1) := by
  have hh := (stage hκ h (i+1)).growth
  change (i + 1 + 1 + 1) * ((residualSchedule hκ h (i+1)).1 + 1) ≤
    residualHorizon hκ h (i+1) at hh
  rw [residualSchedule_prev] at hh
  refine le_trans ?_ hh
  change 2 * residualHorizon hκ h i ≤ (i+1+1+1) * (residualHorizon hκ h i + 1)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The stage horizons are strictly increasing. -/
theorem residualHorizon_strictMono : StrictMono (residualHorizon hκ h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hh := (stage hκ h (i+1)).growth
  change (i + 1 + 1 + 1) * ((residualSchedule hκ h (i+1)).1 + 1) ≤
    residualHorizon hκ h (i+1) at hh
  rw [residualSchedule_prev] at hh
  have hle := Nat.mul_le_mul_right (residualHorizon hκ h i + 1) (show 1 ≤ i+1+1+1 by omega)
  have hpos : residualHorizon hκ h i + 1 ≤ residualHorizon hκ h (i+1) :=
    (by simpa only [one_mul] using hle.trans hh)
  omega

/-- Every retained cell exceeds the preceding cutoff. -/
theorem residualPreceding_lt_of_block {i t : ℕ} (ht : residualBlock hκ h i t) :
    residualPreceding hκ h i < t := by
  have hlt : (residualPreceding hκ h i : ℝ) < (t : ℝ) :=
    (stage hκ h i).separation.trans ht.2
  exact_mod_cast hlt

private theorem horizon_le_preceding {i j : ℕ} (hij : i < j) :
    residualHorizon hκ h i ≤ residualPreceding hκ h j := by
  cases j with
  | zero => omega
  | succ j =>
    change residualHorizon hκ h i ≤ residualHorizon hκ h j
    exact (residualHorizon_strictMono hκ h).monotone (Nat.le_of_lt_succ hij)

/-- A physical address can belong to at most one late block. -/
theorem residualBlock_unique {i j t : ℕ}
    (hi : residualBlock hκ h i t) (hj : residualBlock hκ h j t) : i = j := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hji
    exact (residualPreceding_lt_of_block hκ h hi).not_ge
      ((Finset.mem_Icc.mp hj.1).2.trans (horizon_le_preceding hκ h hji))
  · apply le_of_not_gt
    intro hij
    exact (residualPreceding_lt_of_block hκ h hj).not_ge
      ((Finset.mem_Icc.mp hi.1).2.trans (horizon_le_preceding hκ h hij))

/-- Every global residual has absolute value at most one. -/
theorem residualTape_abs_le (t : ℕ) : |residualTape hκ h t| ≤ 1 := by
  classical
  unfold residualTape
  split
  · exact stageResidual_abs_le _ _ _ _ _ _
  · norm_num

/-- From just after the preceding horizon through the current one,
the global value equals the local value including the zero gap. -/
theorem residualTape_eq_local {i t : ℕ} (hprev : residualPreceding hκ h i < t)
    (ht : t ≤ residualHorizon hκ h i) :
    residualTape hκ h t = localResidual hκ h i t := by
  classical
  by_cases hi : residualBlock hκ h i t
  · have hex : ∃ j, residualBlock hκ h j t := ⟨i, hi⟩
    have he := residualBlock_unique hκ h (Classical.choose_spec hex) hi
    simp only [residualTape, dite_eq_left hex, he]
  · have hn : ¬ ∃ j, residualBlock hκ h j t := by
      rintro ⟨j, hj⟩
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact hprev.not_ge ((Finset.mem_Icc.mp hj.1).2.trans (horizon_le_preceding hκ h hji))
      · exact hi hj
      · exact (residualPreceding_lt_of_block hκ h hj).not_ge
          (ht.trans (horizon_le_preceding hκ h hij))
    simp only [residualTape, dite_eq_right hn, localResidual, stageResidual]
    rw [ite_eq_right]
    exact hi

end

end

end Agafonov.Algthermo.Affine
