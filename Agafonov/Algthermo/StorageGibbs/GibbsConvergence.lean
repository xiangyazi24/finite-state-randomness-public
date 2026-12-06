module
public import Agafonov.Algthermo.StorageGibbs.ClassEntranceLimits
public import Agafonov.Algthermo.StorageGibbs.GibbsReverseLaw
public import Agafonov.Algthermo.StorageGibbs.NonmatchingClass
public import Agafonov.Algthermo.StorageGibbs.RareLikelihood
public import Agafonov.Algthermo.StorageGibbs.TerminalTransient
@[expose] public section

/-!
# Convergence of Gibbs-generic hidden Markov likelihoods

Theorem A of *Gibbs-generic likelihood ratios*. Sum the convergent
matching class contributions and the vanishing other contributions
from the finite hidden-state decomposition.
-/

namespace Agafonov.Algthermo

open Algthermo.StorageGibbs Filter MeasureTheory Topology
open scoped BigOperators

/-- Every Gibbs-generic tape has a bounded and convergent sequence
of hidden Markov likelihood ratios. -/
theorem gibbsLikelihoodConvergence_holds : GibbsLikelihoodConvergenceStatement := by
  classical
  intro b d hb μ hG H x hx
  have hG' := hG
  obtain ⟨hProb,_,φ,p,C,θ,K,_,_,_,hK,_,hBound⟩ := hG'
  obtain ⟨hPos,_⟩ := gibbsCylinderProduct b hb μ hProb φ p K hK hBound
  let M := H.emission
  let S := closedClasses (fun i j => 0 < hiddenTransition M i j)
  let P := cylinderProbability μ
  let R (n : ℕ) := emissionMass M H.initial (prefixList x n) / P (prefixList x n)
  have hα (i : Fin d) : H.initial i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => H.initial_nonneg j) (Finset.mem_univ i)).trans_eq H.initial_sum
  have hRev := fun u z => holderGibbs_reverseRatios hb μ hG hx u z
  have hLimit (J : {j // j ∈ S}) : ∃ l : ℝ,
      Tendsto (fun n : ℕ => classEndMass M H.initial J.val (prefixList x n) /
        P (prefixList x n)) atTop (𝓝 l) := by
    have hJ := (mem_closedClasses _).mp J.property
    obtain ⟨π,hπ,hπpos⟩ := exists_classStationary M H.nonneg H.stochastic J.val hJ
    by_cases hMatch : ∀ w, emissionMass (classEmission M J.val) π w = P w
    · exact classEndLikelihood_tendsto_of_match hb hG M H.nonneg H.stochastic H.initial
        H.initial_nonneg hα J.val hJ π hπpos hπ.1.2 hMatch hRev x hx
    · push Not at hMatch
      obtain ⟨w,hw⟩ := hMatch
      exact ⟨0, classEndLikelihood_tendsto_of_nonmatch hb μ hG M H.nonneg H.stochastic
        H.initial H.initial_nonneg hα J.val hJ π hπ ⟨w,Ne.symm hw⟩ x hx⟩
  choose L hL using hLimit
  have hsum := tendsto_finsetSum (Finset.univ : Finset {j // j ∈ S}) (fun J _ => hL J)
  have hTr := terminalTransientLikelihood_tendsto hb μ hG M H.nonneg H.stochastic H.initial
    H.initial_nonneg hα x hx hPos
  have h : Tendsto R atTop (𝓝 (∑ J : {j // j ∈ S}, L J)) := by
    rw [← zero_add (∑ J : {j // j ∈ S}, L J)]
    refine (hTr.add hsum).congr (fun n => ?_)
    have hSplit := emissionMass_classes_split M H.initial (prefixList x n)
    change emissionMass M H.initial (prefixList x n) = _ at hSplit
    unfold R
    rw [hSplit,add_div,Finset.sum_div,← Finset.sum_attach S]
    rfl
  have hNonneg (n : ℕ) : 0 ≤ R n :=
    div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (H.initial_nonneg i) (emissionProduct_nonnegative M H.nonneg _ _ _)))) (hPos _).le
  exact ⟨⟨_,ge_of_tendsto' h hNonneg,h⟩,bounded_ratio_of_tendsto h⟩

end Agafonov.Algthermo
