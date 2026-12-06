module
public import Agafonov.Algthermo.Energy.WeightedExpectation
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Cuts of expected energies at a channel state

The cut inequalities in §4 of *Partition functions of finite-state
energies and loss of normality* control the cost of exposing a
fixed number of return blocks before averaging the continuation.
-/

namespace Agafonov.Algthermo.Energy

/-- Integrating a bounded prefix cut gives a bound on the bias caused
by moving to the cluster at the end of that prefix. -/
theorem channelMean_prefixCut {I Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (A : List Ω → I → ℝ) (move : List Ω → I → I)
    (B K : ℝ) (hA : ∀ xs s, |A xs s| ≤ B * (xs.map ℓ).sum)
    (hcut : ∀ xs ys s,
      A (xs ++ ys) s ≤ A xs s + A ys (move xs s) ∧
        A xs s + A ys (move xs s) ≤ A (xs ++ ys) s + K)
    (t n : ℕ) (s : I) :
    let expect := fun k => plantingWeightedExpect (List.replicate k p)
    |expect (t+n) (fun xs => A xs s) -
      expect t (fun xs => expect n (fun ys => A ys (move xs s)))| ≤
      K + B * ((List.replicate t p).map PlantingLaw.meanLength).sum := by
  let pre := List.replicate t p
  let post := List.replicate n p
  let H (xs : List Ω) := plantingWeightedExpect post (fun ys => A (xs ++ ys) s)
  let G (xs : List Ω) := plantingWeightedExpect post (fun ys => A ys (move xs s))
  have hAbound (j : I) : PlantingLengthBound ℓ (fun ys => A ys j) :=
    ⟨0, B, fun ys => by simpa only [zero_add] using hA ys j⟩
  have hH : PlantingLengthBound ℓ H := plantingLengthBound_eval_suffix post (hAbound s)
  have hG : PlantingLengthBound ℓ G := by
    refine ⟨B * (post.map PlantingLaw.meanLength).sum, 0, fun xs => ?_⟩
    simpa only [G, zero_mul, add_zero, zero_add] using
      plantingWeightedExpect_abs_le post (fun ys => A ys (move xs s)) (C := 0)
        (fun ys => by simpa only [zero_add] using hA ys (move xs s))
  have hpoint (xs : List Ω) : |H xs - G xs| ≤ K + B * (xs.map ℓ).sum := by
    have hf : PlantingLengthBound ℓ (fun ys => A (xs ++ ys) s) := by
      refine ⟨B * (xs.map ℓ).sum, B, fun ys => ?_⟩
      simpa only [List.map_append, List.sum_append, mul_add] using hA (xs ++ ys) s
    change |plantingWeightedExpect post (fun ys => A (xs ++ ys) s) -
      plantingWeightedExpect post (fun ys => A ys (move xs s))| ≤ _
    rw [← plantingWeightedExpect_sub post _ _ hf (hAbound (move xs s))]
    have hbetween (ys : List Ω) :
        |A (xs ++ ys) s - A ys (move xs s)| ≤ K + B * (xs.map ℓ).sum := by
      have hupper := (hcut xs ys s).1
      have hlower := (hcut xs ys s).2
      have hzero := (hcut xs ys s).1.trans (hcut xs ys s).2
      have hK : 0 ≤ K := by linarith only [hzero]
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hA xs s)
      exact abs_le.mpr ⟨by linarith only [hlower, hlo], by linarith only [hupper, hhi, hK]⟩
    simpa only [zero_mul, add_zero] using
      plantingWeightedExpect_abs_le post
        (fun ys => A (xs ++ ys) s - A ys (move xs s)) (D := 0)
        (fun ys => by simpa only [zero_mul, add_zero] using hbetween ys)
  dsimp only
  rw [List.replicate_add, plantingWeightedExpect_append]
  change |plantingWeightedExpect pre H - plantingWeightedExpect pre G| ≤ _
  rw [← plantingWeightedExpect_sub pre H G hH hG]
  exact plantingWeightedExpect_abs_le pre (fun xs => H xs - G xs) hpoint

/-- Extending the horizon by a fixed number of blocks changes the
expected energy by at most their mean length cost plus the cut loss. -/
theorem channelMean_suffixCut {I Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (A : List Ω → I → ℝ) (move : List Ω → I → I)
    (B K : ℝ) (hA : ∀ xs s, |A xs s| ≤ B * (xs.map ℓ).sum)
    (hcut : ∀ xs ys s,
      A (xs ++ ys) s ≤ A xs s + A ys (move xs s) ∧
        A xs s + A ys (move xs s) ≤ A (xs ++ ys) s + K)
    (n t : ℕ) (s : I) :
    let expect := fun k => plantingWeightedExpect (List.replicate k p)
    |expect (n+t) (fun xs => A xs s) - expect n (fun xs => A xs s)| ≤
      K + B * ((List.replicate t p).map PlantingLaw.meanLength).sum := by
  let pre := List.replicate n p
  let post := List.replicate t p
  let H (xs : List Ω) := plantingWeightedExpect post (fun ys => A (xs ++ ys) s)
  have hAbound : PlantingLengthBound ℓ (fun xs => A xs s) :=
    ⟨0, B, fun xs => by simpa only [zero_add] using hA xs s⟩
  have hH : PlantingLengthBound ℓ H := plantingLengthBound_eval_suffix post hAbound
  let bound := K + B * (post.map PlantingLaw.meanLength).sum
  have hpoint (xs : List Ω) : |H xs - A xs s| ≤ bound := by
    have hf : PlantingLengthBound ℓ (fun ys => A (xs ++ ys) s) := by
      refine ⟨B * (xs.map ℓ).sum, B, fun ys => ?_⟩
      simpa only [List.map_append, List.sum_append, mul_add] using hA (xs ++ ys) s
    have hg : PlantingLengthBound ℓ (fun _ => A xs s) := by
      refine ⟨|A xs s|, 0, fun _ => ?_⟩
      simp only [zero_mul, add_zero, le_refl]
    change |plantingWeightedExpect post (fun ys => A (xs ++ ys) s) - A xs s| ≤ _
    rw [← plantingWeightedExpect_const post (A xs s), ← plantingWeightedExpect_sub post _ _ hf hg]
    apply plantingWeightedExpect_abs_le
    intro ys
    have hupper := (hcut xs ys s).1
    have hlower := (hcut xs ys s).2
    have hzero := hupper.trans hlower
    have hK : 0 ≤ K := by linarith only [hzero]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hA ys (move xs s))
    exact abs_le.mpr ⟨by linarith only [hlower, hlo], by linarith only [hupper, hhi, hK]⟩
  dsimp only
  rw [List.replicate_add, plantingWeightedExpect_append]
  change |plantingWeightedExpect pre H - plantingWeightedExpect pre (fun xs => A xs s)| ≤ bound
  rw [← plantingWeightedExpect_sub pre H _ hH hAbound]
  simpa only [zero_mul, add_zero] using
    plantingWeightedExpect_abs_le pre (fun xs => H xs - A xs s) (D := 0)
      (fun xs => by simpa only [zero_mul, add_zero] using hpoint xs)

end Agafonov.Algthermo.Energy
