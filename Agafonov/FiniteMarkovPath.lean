import Agafonov.FiniteMarkovKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Finite-dimensional distributions of a finite-state Markov path

This module proves the finite-cylinder formula for the trajectory
measure associated with a finite row-stochastic matrix. It identifies
the finite-history marginal of the Ionescu--Tulcea trajectory measure,
records its one-step recursion, and computes the probability of every
finite path. These are the finite-dimensional distribution statements
in Lemma 21 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1.
-/

namespace Agafonov

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

private def markovHistoryIndex (n : ℕ) (i : Finset.Iic n) : Fin (n + 1) :=
  ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩

private def markovHistoryCylinder (n : ℕ) (s : Fin (n + 1) → S) :
    Set (Finset.Iic n → S) :=
  {x | ∀ i, x i = s (markovHistoryIndex n i)}

/-- The cylinder of paths whose first n+1 states are s 0, ..., s n. -/
def markovCylinder (n : ℕ) (s : Fin (n + 1) → S) :
    Set (ℕ → S) :=
  {w | ∀ i : Fin (n + 1), w i.1 = s i}

omit [Fintype S] [DecidableEq S] in
private theorem measurable_markovHistoryCylinder (n : ℕ)
    (s : Fin (n + 1) → S) :
    MeasurableSet (markovHistoryCylinder n s) := by
  classical
  have hEq :
      markovHistoryCylinder n s =
        Set.pi Set.univ
          (fun i : Finset.Iic n =>
            ({s (markovHistoryIndex n i)} : Set S)) := by
    ext x
    simp [markovHistoryCylinder, Set.pi]
  rw [hEq]
  exact MeasurableSet.pi Set.countable_univ
    (fun i _ =>
      measurableSet_singleton (s (markovHistoryIndex n i)))

omit [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] in
private theorem markovCylinder_eq_frestrictLe_preimage (n : ℕ)
    (s : Fin (n + 1) → S) :
    markovCylinder n s =
      (Preorder.frestrictLe n) ⁻¹' markovHistoryCylinder n s := by
  ext w
  simp only [markovCylinder, markovHistoryCylinder, Set.mem_setOf_eq,
    Set.mem_preimage, Preorder.frestrictLe_apply]
  constructor
  · intro hw i
    simpa [markovHistoryIndex] using
      hw (markovHistoryIndex n i)
  · intro hw j
    let i : Finset.Iic n :=
      ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩
    have hidx : markovHistoryIndex n i = j := by
      apply Fin.ext
      rfl
    simpa [hidx] using hw i

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovCylinder_succ_preimage (n : ℕ)
    (s : Fin (n + 2) → S) :
    markovCylinder (n + 1) s =
      (fun w : ℕ → S =>
        (Preorder.frestrictLe n w, w (n + 1))) ⁻¹'
        (markovHistoryCylinder n (fun i => s i.castSucc) ×ˢ
          {s (Fin.last (n + 1))}) := by
  ext w
  simp only [markovCylinder, markovHistoryCylinder,
    Preorder.frestrictLe_apply, Set.mem_setOf_eq,
    Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · intro hw
    constructor
    · intro i
      have hi := hw (markovHistoryIndex n i).castSucc
      simpa [markovHistoryIndex] using hi
    · exact hw (Fin.last (n + 1))
  · rintro ⟨hp, hl⟩ j
    by_cases hj : j.1 ≤ n
    · let i : Finset.Iic n :=
        ⟨j.1, Finset.mem_Iic.mpr hj⟩
      have hidx : (markovHistoryIndex n i).castSucc = j := by
        apply Fin.ext
        rfl
      have hi := hp i
      simpa [markovHistoryIndex, hidx] using hi
    · have hlast : j = Fin.last (n + 1) := by
        apply Fin.ext
        rw [Fin.val_last]
        omega
      simpa [hlast] using hl

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Restricting an Ionescu--Tulcea trajectory measure to the first
n+1 coordinates gives the measure obtained by running the finite
partial-trajectory kernel from the initial distribution. This is the
measure-level finite-history marginal underlying Lemma 21. -/
theorem trajMeasure_finite_marginal
    (μ₀ : Measure S)
    (κ : (n : ℕ) → Kernel (Finset.Iic n → S) S)
    [∀ n, IsMarkovKernel (κ n)] [IsProbabilityMeasure μ₀]
    (n : ℕ) :
    (ProbabilityTheory.Kernel.trajMeasure
        (X := fun _ : ℕ => S) μ₀ κ).map
        (Preorder.frestrictLe n) =
      ProbabilityTheory.Kernel.partialTraj
        (X := fun _ : ℕ => S) κ 0 n ∘ₘ
        (μ₀.map (MeasurableEquiv.piUnique _).symm) := by
  unfold ProbabilityTheory.Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop),
    ProbabilityTheory.Kernel.traj_map_frestrictLe
      (X := fun _ : ℕ => S)]

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- The finite partial-trajectory measures satisfy the one-step
composition recursion. The next history is obtained by first running
the prefix kernel and then the kernel for the next time. This is the
finite-history recursion used in Lemma 21. -/
theorem partialTraj_measure_succ
    (κ : (n : ℕ) → Kernel (Finset.Iic n → S) S)
    (μ₀ : Measure (Finset.Iic 0 → S)) (n : ℕ) :
    ProbabilityTheory.Kernel.partialTraj
        (X := fun _ : ℕ => S) κ 0 (n + 1) ∘ₘ μ₀ =
      ProbabilityTheory.Kernel.partialTraj
        (X := fun _ : ℕ => S) κ n (n + 1) ∘ₘ
        (ProbabilityTheory.Kernel.partialTraj
        (X := fun _ : ℕ => S) κ 0 n ∘ₘ μ₀) := by
  rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
      (X := fun _ : ℕ => S) (κ := κ) (a := 0) (b := n) (Nat.zero_le n),
    ← Measure.comp_assoc]

private theorem markovHistoryKernel_singleton
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (n : ℕ) (x : Finset.Iic n → S) (t : S) :
    markovHistoryKernel P hP n x {t} =
      ENNReal.ofReal
        (P (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) t) := by
  change
    (markovStepKernel P hP ∘ₖ
      Kernel.deterministic
        (fun y : Finset.Iic n → S =>
          y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _)) x {t} = _
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton t)]
  rw [Kernel.lintegral_deterministic'
    (measurable_pi_apply _)
    (Kernel.measurable_coe _ (measurableSet_singleton t))]
  exact markovStepKernel_singleton P hP _ t

/-- The finite-history marginal of the finite-state Markov path
measure. -/
theorem markovPathMeasure_finite_marginal
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S) (n : ℕ) :
    (markovPathMeasure P hP μ hμ).map (Preorder.frestrictLe n) =
      ProbabilityTheory.Kernel.partialTraj
        (X := fun _ : ℕ => S)
        (fun k => markovHistoryKernel P hP k) 0 n ∘ₘ
        ((markovInitialMeasure μ).map (MeasurableEquiv.piUnique _).symm) := by
  letI : IsProbabilityMeasure (markovInitialMeasure μ) :=
    markovInitialMeasure_isProbabilityMeasure μ hμ
  exact trajMeasure_finite_marginal
    (μ₀ := markovInitialMeasure μ)
    (κ := fun k => markovHistoryKernel P hP k) n

/-- The joint law of the history through time n and the next state is
the pushforward of the infinite trajectory measure by restriction and
evaluation. This is the one-step marginal identity of Lemma 21. -/
theorem markovPathMeasure_one_step_joint
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S) (n : ℕ) :
    (markovPathMeasure P hP μ hμ).map (Preorder.frestrictLe n) ⊗ₘ
        markovHistoryKernel P hP n =
      (markovPathMeasure P hP μ hμ).map
        (fun w : ℕ → S => (Preorder.frestrictLe n w, w (n + 1))) := by
  letI : IsProbabilityMeasure (markovInitialMeasure μ) :=
    markovInitialMeasure_isProbabilityMeasure μ hμ
  exact
    (ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => S) (μ₀ := markovInitialMeasure μ)
      (κ := fun k => markovHistoryKernel P hP k) (a := n))

private theorem markovPathMeasure_time_zero_map
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S) :
    (markovPathMeasure P hP μ hμ).map
      (fun w : ℕ → S => w 0) = markovInitialMeasure μ := by
  let e : MeasurableEquiv (Finset.Iic 0 → S) S :=
    MeasurableEquiv.piUnique _
  let i₀ : Finset.Iic 0 :=
    ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have hi₀ : (default : Finset.Iic 0) = i₀ :=
    Subsingleton.elim _ _
  have hfun :
      (fun w : ℕ → S => w 0) =
        (fun x : Finset.Iic 0 → S => x default) ∘
          Preorder.frestrictLe 0 := by
    funext w
    simp [Preorder.frestrictLe_apply, hi₀]
    rfl
  have hinv :
      (fun f : Finset.Iic 0 → S => f default) ∘ e.symm = id := by
    funext y
    exact e.apply_symm_apply y
  rw [hfun]
  erw [← Measure.map_map
      (measurable_pi_apply (default : Finset.Iic 0))
      (Preorder.measurable_frestrictLe 0)]
  rw [
    markovPathMeasure_finite_marginal P hP μ hμ 0,
    ProbabilityTheory.Kernel.partialTraj_self
      (X := fun _ : ℕ => S),
    ProbabilityTheory.Kernel.id, Measure.deterministic_comp_eq_map measurable_id,
    Measure.map_id,
    Measure.map_map (measurable_pi_apply (default : Finset.Iic 0))
      e.symm.measurable,
    hinv, Measure.map_id]

/-- The time-zero marginal of the trajectory measure is the prescribed
initial probability vector. This is the initial condition in Lemma 21
of Bienvenu, Cifuentes, and Gimbert. -/
theorem markovPathMeasure_time_zero
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S) (t : S) :
    markovPathMeasure P hP μ hμ {w : ℕ → S | w 0 = t} =
      ENNReal.ofReal (μ t) := by
  calc
    markovPathMeasure P hP μ hμ {w : ℕ → S | w 0 = t} =
        ((markovPathMeasure P hP μ hμ).map
          (fun w : ℕ → S => w 0)) {t} := by
            rw [Measure.map_apply (measurable_pi_apply 0)
              (measurableSet_singleton t)]
            rfl
    _ = markovInitialMeasure μ {t} := by
      rw [markovPathMeasure_time_zero_map P hP μ hμ]
    _ = ENNReal.ofReal (μ t) := by
      simpa [markovInitialMeasure] using
        finiteWeightedDiracMeasure_singleton μ
          (fun x => hμ.1 x) t

/-- One-step recursion for finite cylinders. Appending one state
multiplies the preceding cylinder probability by the transition
probability from the preceding final state. -/
theorem markovPathMeasure_cylinder_succ
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S)
    (n : ℕ) (s : Fin (n + 2) → S) :
    markovPathMeasure P hP μ hμ (markovCylinder (n + 1) s) =
      markovPathMeasure P hP μ hμ
        (markovCylinder n (fun i => s i.castSucc)) *
        ENNReal.ofReal
          (P (s ((Fin.last n).castSucc)) (s (Fin.last (n + 1)))) := by
  let ν := markovPathMeasure P hP μ hμ
  let κ : (k : ℕ) → Kernel (Finset.Iic k → S) S :=
    fun k => markovHistoryKernel P hP k
  let sPrefix : Fin (n + 1) → S := fun i => s i.castSucc
  let B := markovHistoryCylinder n sPrefix
  let t := s (Fin.last (n + 1))
  let pairMap := fun w : ℕ → S =>
    (Preorder.frestrictLe n w, w (n + 1))
  let νPrefix := ν.map (Preorder.frestrictLe n)
  let c := ENNReal.ofReal (P (s ((Fin.last n).castSucc)) t)
  letI : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hB : MeasurableSet B := by
    change MeasurableSet
      (markovHistoryCylinder n (fun i => s i.castSucc))
    exact measurable_markovHistoryCylinder n _
  have hpairMeas : Measurable pairMap := by
    dsimp [pairMap]
    fun_prop
  have hjoint :
      νPrefix ⊗ₘ κ n = ν.map pairMap := by
    simpa only [νPrefix, pairMap, ν] using
      (markovPathMeasure_one_step_joint P hP μ hμ n)
  have hrect :
      ν (markovCylinder (n + 1) s) =
        (νPrefix ⊗ₘ κ n) (B ×ˢ {t}) := by
    calc
      ν (markovCylinder (n + 1) s) =
          ν (pairMap ⁻¹' (B ×ˢ {t})) := by
            rw [markovCylinder_succ_preimage]
      _ = (ν.map pairMap) (B ×ˢ {t}) := by
            symm
            exact Measure.map_apply hpairMeas
              (hB.prod (measurableSet_singleton t))
      _ = (νPrefix ⊗ₘ κ n) (B ×ˢ {t}) := by
            rw [← hjoint]
  have hconst : ∀ x ∈ B, κ n x {t} = c := by
    intro x hx
    change ∀ i : Finset.Iic n,
      x i = sPrefix (markovHistoryIndex n i) at hx
    let iLast : Finset.Iic n :=
      ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    have hidx : markovHistoryIndex n iLast = Fin.last n := by
      apply Fin.ext
      rfl
    have hxLast : x iLast = s ((Fin.last n).castSucc) := by
      have h := hx iLast
      rw [hidx] at h
      simpa [sPrefix] using h
    change markovHistoryKernel P hP n x {t} = c
    rw [markovHistoryKernel_singleton, hxLast]
  have hIntegral :
      (∫⁻ x in B, κ n x {t} ∂νPrefix) = c * νPrefix B := by
    calc
      (∫⁻ x in B, κ n x {t} ∂νPrefix) =
          ∫⁻ x in B, c ∂νPrefix := by
            apply setLIntegral_congr_fun hB
            intro x hx
            exact hconst x hx
      _ = c * νPrefix B := by
            rw [setLIntegral_const]
  have hprefix :
      νPrefix B = ν (markovCylinder n sPrefix) := by
    change (ν.map (Preorder.frestrictLe n)) B = _
    rw [Measure.map_apply
      (Preorder.measurable_frestrictLe n) hB,
      ← markovCylinder_eq_frestrictLe_preimage n sPrefix]
  have hrect' := hrect
  rw [Measure.compProd_apply_prod hB
    (measurableSet_singleton t)] at hrect'
  rw [hIntegral, hprefix] at hrect'
  exact hrect'.trans (mul_comm _ _)

/-- The probability of a finite state path is its initial mass times
the product of the successive transition probabilities. This is the
finite-cylinder formula in Lemma 21 of Bienvenu, Cifuentes, and
Gimbert, arXiv:2604.12457v1. -/
theorem markovPathMeasure_cylinder
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S)
    (n : ℕ) (s : Fin (n + 1) → S) :
    markovPathMeasure P hP μ hμ (markovCylinder n s) =
      ENNReal.ofReal
        (μ (s 0) *
          ∏ i : Fin n, P (s i.castSucc) (s i.succ)) := by
  induction n with
  | zero =>
      simpa [markovCylinder] using
        markovPathMeasure_time_zero P hP μ hμ (s 0)
  | succ n ih =>
      rw [markovPathMeasure_cylinder_succ P hP μ hμ n s]
      rw [ih (fun i => s i.castSucc)]
      have hprod :
          (∏ i : Fin (n + 1), P (s i.castSucc) (s i.succ)) =
            (∏ i : Fin n,
              P (s (i.castSucc.castSucc))
                (s (i.succ.castSucc))) *
              P (s ((Fin.last n).castSucc))
                (s (Fin.last (n + 1))) := by
        rw [Fin.prod_univ_castSucc]
        simp
      rw [hprod]
      have hnonneg :
          0 ≤ μ (s 0) *
            ∏ i : Fin n,
              P (s (i.castSucc.castSucc))
                (s (i.succ.castSucc)) := by
        apply mul_nonneg
        · exact hμ.1 (s 0)
        · apply Finset.prod_nonneg
          intro i _hi
          exact Matrix.nonneg_of_mem_rowStochastic hP
      rw [Fin.castSucc_zero]
      rw [← mul_assoc]
      rw [← ENNReal.ofReal_mul hnonneg]

end Agafonov

#print axioms Agafonov.trajMeasure_finite_marginal
#print axioms Agafonov.partialTraj_measure_succ
#print axioms Agafonov.markovPathMeasure_finite_marginal
#print axioms Agafonov.markovPathMeasure_one_step_joint
#print axioms Agafonov.markovPathMeasure_time_zero
#print axioms Agafonov.markovPathMeasure_cylinder_succ
#print axioms Agafonov.markovPathMeasure_cylinder

