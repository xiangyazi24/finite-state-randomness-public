import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Constructions
import Mathlib.Order.Filter.Finite

namespace Agafonov.Kamae1973

open Filter
open scoped Uniformity

private def extendPrefix {X : Type*} (x₀ : X) (r : ℕ)
    (w : Fin r → X) : ℕ → X :=
  fun n => if h : n < r then w ⟨n, h⟩ else x₀

private theorem continuous_extendPrefix {X : Type*} [TopologicalSpace X]
    (x₀ : X) (r : ℕ) :
    Continuous (extendPrefix x₀ r : (Fin r → X) → (ℕ → X)) := by
  apply continuous_pi
  intro n
  by_cases hn : n < r
  · have heval : Continuous (fun w : Fin r → X => w ⟨n, hn⟩) :=
      continuous_apply _
    simpa [extendPrefix, hn] using heval
  · have hconst : Continuous (fun _ : Fin r → X => x₀) :=
      continuous_const
    simpa [extendPrefix, hn] using hconst

private theorem exists_finite_coordinates {X : Type*} [UniformSpace X]
    {U : Set ((ℕ → X) × (ℕ → X))}
    (hU : U ∈ 𝓤 (ℕ → X)) :
    ∃ s : Finset ℕ, ∀ ω η : ℕ → X,
      (∀ n ∈ s, ω n = η n) → (ω, η) ∈ U := by
  classical
  rw [Pi.uniformity] at hU
  obtain ⟨s, hs⟩ := (Filter.mem_iInf_finite U).mp hU
  obtain ⟨V, hV, hVU⟩ := (Filter.mem_iInf_finset).mp hs
  refine ⟨s, ?_⟩
  intro ω η heq
  rw [hVU]
  refine Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_
  have hVn : V n ∈ Filter.comap
      (fun p : (ℕ → X) × (ℕ → X) => (p.1 n, p.2 n)) (𝓤 X) :=
    hV n hn
  obtain ⟨W, hW, hsub⟩ :
      ∃ W : Set (X × X), W ∈ 𝓤 X ∧
        (fun p : (ℕ → X) × (ℕ → X) => (p.1 n, p.2 n)) ⁻¹' W ⊆ V n := by
    exact hVn
  apply hsub
  change (ω n, η n) ∈ W
  rw [heq n hn]
  exact refl_mem_uniformity hW

/-- A continuous real observable on the compact one-sided shift is uniformly
approximated by an observable of a finite prefix.
Kamae (1973), pp. 121–124; compact-metric reduction, §1. -/
theorem exists_prefix_approx {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (F : (ℕ → X) → ℝ) (hF : Continuous F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (G : (Fin r → X) → ℝ), Continuous G ∧
      ∀ ω : ℕ → X, |F ω - G (fun j : Fin r => ω j.val)| ≤ ε := by
  classical
  have hUniform : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous hF
  have hNear :
      {p : (ℕ → X) × (ℕ → X) | dist (F p.1) (F p.2) < ε}
        ∈ 𝓤 (ℕ → X) := by
    change (fun p : (ℕ → X) × (ℕ → X) => (F p.1, F p.2)) ⁻¹'
      {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 (ℕ → X)
    exact hUniform (Metric.dist_mem_uniformity hε)
  obtain ⟨s, hControl⟩ := exists_finite_coordinates hNear
  let r : ℕ := s.sup id + 1
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  refine ⟨r, (fun w => F (extendPrefix x₀ r w)), ?_, ?_⟩
  · exact hF.comp (continuous_extendPrefix x₀ r)
  · intro ω
    have hBound (n : ℕ) (hn : n ∈ s) : n < r := by
      change n < s.sup id + 1
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    have hAgree : ∀ n ∈ s,
        ω n = extendPrefix x₀ r (fun j : Fin r => ω j.val) n := by
      intro n hn
      simp [extendPrefix, hBound n hn]
    have hDist :
        dist (F ω)
          (F (extendPrefix x₀ r (fun j : Fin r => ω j.val))) < ε :=
      hControl ω _ hAgree
    simpa only [Real.dist_eq] using (le_of_lt hDist)

/-- The same finite-prefix approximation also holds for an empty alphabet:
the stream space is then empty, so the universal error bound is vacuous.
Kamae (1973), pp. 121–124; compact-metric reduction, §1. -/
theorem exists_prefix_approx_unrestricted {X : Type*}
    [MetricSpace X] [CompactSpace X]
    (F : (ℕ → X) → ℝ) (hF : Continuous F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (G : (Fin r → X) → ℝ), Continuous G ∧
      ∀ ω : ℕ → X, |F ω - G (fun j : Fin r => ω j.val)| ≤ ε := by
  classical
  by_cases hX : Nonempty X
  · letI : Nonempty X := hX
    exact exists_prefix_approx F hF ε hε
  · refine ⟨0, (fun _ => 0), continuous_const, ?_⟩
    intro ω
    exact False.elim (hX ⟨ω 0⟩)

#print axioms exists_prefix_approx
#print axioms exists_prefix_approx_unrestricted

end Agafonov.Kamae1973
