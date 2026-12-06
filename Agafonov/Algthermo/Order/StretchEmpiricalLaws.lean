module
public import Agafonov.Algthermo.Order.SampleEntropy
public import Agafonov.Algthermo.AffineProbeProfiles
@[expose] public section

/-!
# Joint empirical laws of stretched samples

Item 7, Theorem 4 takes a limit of the joint observation of the source
coordinates, the root signs and the active phase. The observation may
depend on the sample cutoff through its phase.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A finite observation at a positive sample cutoff. -/
def stretchEmpiricalLaw {D : Type*} (y : ℕ → ℕ → D) (N : ℕ) (z : D) : ℝ :=
  frequency (fun t => y N t = z) N

/-- Along a further subsequence the cutoff-dependent empirical law
converges to a probability mass function. -/
theorem stretch_empiricalLaw_subsequence {D : Type*} [Fintype D]
    (y : ℕ → ℕ → D) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : D → ℝ, (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
      ∀ z, Tendsto (fun k => stretchEmpiricalLaw y (n (φ k)) z) atTop (𝓝 (p z)) := by
  let : Encodable D := Fintype.toEncodable D
  let u : ℕ → (D → unitInterval) := fun k z =>
    ⟨stretchEmpiricalLaw y (n k) z, frequency_mem_unitInterval _ _⟩
  have hcompact : IsCompact (Set.univ : Set (D → unitInterval)) := isCompact_univ
  let : MetricSpace (D → unitInterval) := PiCountable.metricSpace
  obtain ⟨v, _, φ, hφ, hv⟩ := hcompact.tendsto_subseq (x := u) (fun k => Set.mem_univ (u k))
  let p (z : D) : ℝ := v z
  have hlim (z : D) : Tendsto (fun k => stretchEmpiricalLaw y (n (φ k)) z) atTop (𝓝 (p z)) := by
    have H : Tendsto (fun k => u (φ k) z) atTop (𝓝 (v z)) := by
      simpa only [Function.comp_apply] using (tendsto_pi_nhds.1 hv) z
    exact (continuous_subtype_val.tendsto (v z)).comp H
  have H := tendsto_finsetSum Finset.univ (fun z _ => hlim z)
  have hsum : (∑ z, p z) = 1 := by
    apply tendsto_nhds_unique H
    exact tendsto_const_nhds.congr (fun k => (sampleMass_sum (y (n (φ k))) (hn (φ k))).symm)
  exact ⟨φ, hφ, p, fun z => (v z).property.1, hsum, hlim⟩

/-- Convergence of a finite joint sample law gives convergence of
all its fixed real observables. -/
theorem stretch_empiricalLaw_score {D : Type*} [Fintype D]
    {y : ℕ → ℕ → D} {n : ℕ → ℕ} {p : D → ℝ}
    (hp : ∀ z, Tendsto (fun k => stretchEmpiricalLaw y (n k) z) atTop (𝓝 (p z)))
    (score : D → ℝ) : Tendsto (fun k => (∑ t ∈ Finset.range (n k), score (y (n k) t)) / (n k : ℝ))
      atTop (𝓝 (∑ z, p z * score z)) := by
  apply (tendsto_finsetSum Finset.univ (fun z _ => (hp z).mul_const (score z))).congr
  intro k
  exact (affineEmpiricalScore_eq (y (n k)) score (n k)).symm

/-- A fixed initial interval is negligible even when the two bounded
observations depend on the cutoff. -/
theorem stretch_empirical_initial_error {u v : ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ N t, |u N t-v N t| ≤ C) (M : ℕ)
    (htail : ∀ N t, M ≤ t → u N t = v N t) :
    Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, u N t) / (N : ℝ) -
      (∑ t ∈ Finset.range N, v N t) / (N : ℝ)) atTop (𝓝 0) := by
  have H (N : ℕ) : |(∑ t ∈ Finset.range N, u N t) / (N : ℝ) -
      (∑ t ∈ Finset.range N, v N t) / (N : ℝ)| ≤ ((M : ℝ)*C) / (N : ℝ) := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hN]
    apply div_le_div_of_nonneg_right _ hN
    let S := (Finset.range N).filter (fun t => t < M)
    have hs : (∑ t ∈ Finset.range N, |u N t - v N t|) = ∑ t ∈ S, |u N t-v N t| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t < M
      · simp [h]
      · simp [h, htail N t (le_of_not_gt h)]
    have hsub : S ⊆ Finset.range M := fun _ ht =>
      Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    have hc : S.card ≤ M := (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
    calc
      _ ≤ ∑ t ∈ Finset.range N, |u N t - v N t| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := hs
      _ ≤ ∑ t ∈ S, C := Finset.sum_le_sum (fun t _ => hbound N t)
      _ = (S.card : ℝ)*C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hC
  have hlim := tendsto_const_div_atTop_nhds_zero_nat ((M : ℝ)*C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hlim.neg) hlim
  · exact Eventually.of_forall fun N => (abs_le.mp (H N)).1
  · exact Eventually.of_forall fun N => (abs_le.mp (H N)).2

end

end Agafonov.Algthermo.Order
