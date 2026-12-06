module
public import Agafonov.Algthermo.StorageGibbs.BlockTiltSuppression
public import Agafonov.Algthermo.StorageGibbs.WindowScores
@[expose] public section

/-!
# Suppression from separation of stationary scores

In *Gibbs-generic likelihood ratios*, §3, a cylinder whose mean
distinguishes the reference source from the closed output law
yields a separating block score.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

/-- A strict gap at the level of stationary hidden rows suffices
for a uniformly separating finite block score. -/
theorem stationaryScore_genericDecay {b d : ℕ} (hb : 0 < b)
    (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (tapeShift 1) μ μ) (x : ℕ → Fin b) (hx : CylinderGeneric μ x)
    (D : ℝ) (hD : 1 ≤ D) (P : List (Fin b) → ℝ) (hPμ : P = cylinderProbability μ)
    (hP : ∀ w, 0 < P w) (hP₁ : ∀ w, P w ≤ 1)
    (hQB : ∀ u v, P u * P v / D ≤ P (u++v))
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hRow : ∀ i, (∑ a, ∑ j, M a i j) ≤ 1)
    (r : ℕ) (G : List (Fin b) → ℝ) (hG : ∀ w, G w ∈ Set.Icc (0:ℝ) 1)
    (c : ℝ) (hc₀ : 0 ≤ c) (hGap : c < ∑ w : Fin r → Fin b, P (List.ofFn w) * G (List.ofFn w))
    (hStat : ∀ v : Fin d → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) ≤ 1 →
      v ᵥ* hiddenTransition M = v → dotProduct v (windowScoreVector M G r) ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      totalEmission M (prefixList x n) ≤ Real.exp (-δ*n) * P (prefixList x n) := by
  let f := windowScoreVector M G r
  let A := hiddenTransition M
  let e := ∑ w : Fin r → Fin b, P (List.ofFn w) * G (List.ofFn w)
  let m := (c+e)/2
  have hm₀ : 0 ≤ m := by dsimp [m]; linarith only [hc₀,hGap]
  have hm : c < m := by dsimp [m]; linarith only [hGap]
  have hmE : m < e := by dsimp [m]; linarith only [hGap]
  have hA (i j : Fin d) : 0 ≤ A i j := by
    simp only [A,hiddenTransition,Matrix.sum_apply]
    exact Finset.sum_nonneg fun a _ => hM a _ _
  have hRowA (i : Fin d) : (∑ j, A i j) ≤ 1 := by
    simp only [A,hiddenTransition,Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact hRow i
  have hEv : ∀ᶠ n : ℕ in atTop, ∀ q,
      dotProduct (FiniteMarkov.cesaroRow A q n) f < m := eventually_all.mpr fun q => by
    have h := substochastic_cesaroRow_eventually_lt A hA hRowA f c hStat (m-c) (sub_pos.mpr hm) q
    simpa only [show c + (m-c) = m by ring] using h
  obtain ⟨n,hn,hN⟩ := ((eventually_ge_atTop (1:ℕ)).and hEv).exists
  let L := n+r
  let F := containedWindowScore r n G
  have hHidden (q : Fin d) :
      (∑ w : Fin L → Fin b, stateEmissionMass M q (List.ofFn w) * F (List.ofFn w)) ≤ m := by
    calc
      _ = (∑ i ∈ Finset.range (n+1), ∑ w : Fin L → Fin b, stateEmissionMass M q (List.ofFn w) *
        G (((List.ofFn w).drop i).take r)) / ((n:ℝ)+1) := by
        unfold F containedWindowScore
        simp_rw [← mul_div_assoc, Finset.mul_sum]
        rw [← Finset.sum_div, Finset.sum_comm]
      _ ≤ (∑ i ∈ Finset.range (n+1), dotProduct (fun s => (A^i) q s) f) / ((n:ℝ)+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro i hi
        have hin := Finset.mem_range.mp hi
        change (∑ w : Fin (n+r) → Fin b, stateEmissionMass M q (List.ofFn w) *
          G (((List.ofFn w).drop i).take r)) ≤ _
        rw [show n+r = (i+r)+(n-i) by omega]
        exact hidden_window_score_upper M hM hRow G (fun w => (hG w).1) i r (n-i) q
      _ = dotProduct (FiniteMarkov.cesaroRow A q n) f := by
        unfold FiniteMarkov.cesaroRow dotProduct
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.sum_mul, div_mul_eq_mul_div]
      _ ≤ _ := (hN q).le
  have hGap' : m < ∑ w : Fin L → Fin b, P (List.ofFn w) * F (List.ofFn w) := by
    simpa only [L,F,e,hPμ,containedWindowScore_reference_mean μ hμ] using hmE
  exact separatingScore_genericDecay hb μ hμ x hx D hD P hPμ hP hP₁ hQB M hM hRow L
    (by dsimp [L]; omega) F (fun w => containedWindowScore_mem_Icc r n G hG (List.ofFn w))
    m hm₀ hHidden hGap'

end

end Agafonov.Algthermo.StorageGibbs
