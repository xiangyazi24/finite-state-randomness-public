module
public import Agafonov.WeightedNormalAlmostSure
@[expose] public section

/-!
# A frequency law from finite fair prefixes

The masked alarm count of the adaptive three-head separation (§4)
comes from a predictably sampled sequence. Its finite prefix law
suffices for the usual square-subsequence argument. The existing
Bernoulli finite-word deviation bound transfers directly to the
sampled sequence without constructing a new product measure.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem prefixPredicate_mass_le_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → ℕ → Fin 2) (n : ℕ)
    (hcyl : ∀ w : Fin n → Fin 2, μ {z | (fun i => y z i.val) = w} ≤ ((2 : ℝ≥0∞)⁻¹)^n)
    (P : (Fin n → Fin 2) → Prop) :
    μ {z | P (fun i => y z i.val)} ≤
      (LetterDistribution.uniform 2 (by decide)).bernoulli {x | P (fun i => x i.val)} := by
  let B := Finset.univ.filter P
  have hE : {z | P (fun i => y z i.val)} = ⋃ w ∈ B, {z | (fun i => y z i.val) = w} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · rintro ⟨w,hw,h⟩
      rw [h]
      exact (Finset.mem_filter.mp hw).2
  rw [hE, LetterDistribution.bernoulli_prefix_predicate]
  calc
    _ ≤ ∑ w ∈ B, μ {z | (fun i => y z i.val) = w} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ B, ((2 : ℝ≥0∞)⁻¹)^n := Finset.sum_le_sum (fun w _ => hcyl w)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => LetterDistribution.wordMass_nonneg _ _)]
      apply Finset.sum_congr rfl
      intro w _
      rw [LetterDistribution.uniform_wordMass, List.length_ofFn, Nat.cast_ofNat,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]

/-- Uniform finite prefixes give frequency one half for the one
symbol. An upper bound on every prefix cylinder is sufficient. -/
theorem ae_half_of_fair_prefix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → ℕ → Fin 2)
    (hcyl : ∀ n (w : Fin n → Fin 2), μ {z | (fun i => y z i.val) = w} ≤ ((2 : ℝ≥0∞)⁻¹)^n) :
    ∀ᵐ z ∂μ, Tendsto (fun n : ℕ => (stepBlockCount (y z) [1] 1 0 n : ℝ) / n)
      atTop (𝓝 (1/2 : ℝ)) := by
  let α := LetterDistribution.uniform 2 (by decide)
  have hmass : α.wordMass [1] = (1/2 : ℝ) := by norm_num [α, LetterDistribution.uniform]
  have hdev (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
      μ {z | ε ≤ |(stepBlockCount (y z) [1] 1 0 n : ℝ) / n - 1/2|} ≤
        ENNReal.ofReal (1 / (n : ℝ) / ε^2) := by
    let P (w : Fin n → Fin 2) := ε ≤ |(finiteResidueCount [1] (List.ofFn w) 0 : ℝ) / n - 1/2|
    have he (x : ℕ → Fin 2) : P (fun i => x i.val) ↔
        ε ≤ |(stepBlockCount x [1] 1 0 n : ℝ) / n - 1/2| := by
      unfold P
      have H := finiteResidueCount_prefix_window x [1] n 0 (by simp)
      simpa only [List.length_singleton, Nat.mul_one, Nat.sub_self, Nat.add_zero, prefixList,
        Fin.val_cast] using
        Iff.of_eq (congrArg (fun t : ℕ => ε ≤ |(t : ℝ) / n - 1/2|) H)
    have hcompare := prefixPredicate_mass_le_uniform μ y n (hcyl n) P
    have hleft : {z | P (fun i => y z i.val)} =
        {z | ε ≤ |(stepBlockCount (y z) [1] 1 0 n : ℝ) / n - 1/2|} := Set.ext (fun z => he (y z))
    have hright : {x | P (fun i => x i.val)} =
        {x | ε ≤ |(stepBlockCount x [1] 1 0 n : ℝ) / n - 1/2|} := Set.ext he
    rw [hleft,hright] at hcompare
    apply hcompare.trans
    simpa only [hmass,List.length_singleton] using α.measure_stepBlockCount_deviation_le
      [1] n 0 (by simp) hn ε hε
  have hs : ∀ᵐ z ∂μ, Tendsto
      (fun n : ℕ => (stepBlockCount (y z) [1] 1 0 ((n+1)^2) : ℝ) / ((n+1)^2 : ℕ))
      atTop (𝓝 (1/2 : ℝ)) := by
    apply ae_tendsto_of_quadratic_tail μ _ _ 1
    intro n ε hε
    have H := hdev ((n+1)^2) (by positivity) ε hε
    push_cast at H
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using H
  filter_upwards [hs] with z hz
  exact tendsto_div_of_square_subsequence _ _
    (fun m n hmn => Nat.cast_le.mpr (stepBlockCount_monotone (y z) [1] 1 0 hmn)) hz

end
end Agafonov.Algthermo.Heads
