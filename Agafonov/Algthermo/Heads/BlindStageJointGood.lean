module
public import Agafonov.Algthermo.Heads.BlindStageProbability
@[expose] public section

/-!
# One successful sample for all stage constraints

The supply, radius, visibility and centered tests concern
the same finite uniform experiment. The sum of their
failure masses is less than one for sufficiently long
prepared stages. Thus a single realization passes all
tests, including every active blind record.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- The toggle coefficient and the finite record packet. -/
def blindStagePacketCoefficient {m : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2) :
    Option (Fin m) → (ℕ → Fin 2) → ℕ → ℝ
  | none => blindToggleCoefficient
  | some j => blindRecordCoefficient (F j) (w j) (letter j)

/-- Each packet coefficient is bounded by one. -/
theorem blindStagePacketCoefficient_abs {m : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2) (j : Option (Fin m)) (x : ℕ → Fin 2) (i : ℕ) :
    |blindStagePacketCoefficient k l F w letter j x i| ≤ 1 := by
  cases j with
  | none => exact blindToggleCoefficient_abs x i
  | some j => exact blindRecordCoefficient_abs _ _ _ _ _

/-- Every packet coefficient is a physical pre-read test. -/
theorem blindStagePacketCoefficient_prefix {m : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2) (j : Option (Fin m)) (x y : ℕ → Fin 2)
    (n : ℕ) (h : ∀ i < n, x i = y i) :
    blindStagePacketCoefficient k l F w letter j x n = blindStagePacketCoefficient k l F w letter j y n := by
  cases j with
  | none => exact blindToggleCoefficient_prefix_eq x y n h
  | some j => exact blindRecordCoefficient_prefix_eq _ _ _ x y n h

/-- The physical sample has all four good tests simultaneously. -/
theorem blindStageJoint_exists {m : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : Fin m → ℕ, ∃ B : Fin m → ℝ, (∀ j, 0 < M j ∧ 0 < B j) ∧
      ∃ J : ℕ, 2 ≤ J ∧ ∀ K ≥ J, ∀ N d b : ℕ, 100 ≤ N → K^16 ≤ N/2-5 →
        N/2-5 < (K+1)^16 → (∀ j, M j ≤ K) → ∀ _hd : 0 < d, b ≤ d → ∀ old : ℕ → Fin 2,
        let R := K^4
        let L := N/2-5
        let S := N/2/R+1
        let H := max (N/2) (S*R+2)
        have hH : N/2 ≤ H := le_max_left _ _
        ∃ z : BlindFiniteStageSample H N d,
          blindStageSupplyGood (toggleRun old N) N (blindFiniteStageStreams b z) ∧
          z ∉ blindStageOccupationBad k F M B b K ∧
          z ∉ blindStageVisibilityBad k l F w letter old b K S ∧
          z ∉ blindStageCenteredBad k F (blindStagePacketCoefficient k l F w letter) hH old b R (δ*(L : ℝ)) := by
  obtain ⟨M,B,hMB,hoccup⟩ := blindStageOccupation_uniform k F
  obtain ⟨J,hJ,hsmall⟩ := blindStageFailureBound_small k M δ hδ
  refine ⟨M,B,hMB,J,hJ,?_⟩
  intro K hK N d b hN hscale hscale' hM hd hb old R L S H hH
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let μ := finiteUniformLaw (BlindFiniteStageSample H N d)
  let A : Set (BlindFiniteStageSample H N d) := {z |
    ¬ blindStageSupplyGood (toggleRun old N) N (blindFiniteStageStreams b z)}
  let B₀ := blindStageOccupationBad (H := H) (N := N) (d := d) k F M B b K
  let C := blindStageVisibilityBad (H := H) (N := N) (d := d) k l F w letter old b K S
  let D := blindStageCenteredBad (d := d) k F (blindStagePacketCoefficient k l F w letter) hH old b R (δ*(L : ℝ))
  have hA := blindStageSupply_finite_failure (toggleRun old N) N H d b hN hH hd
  have hB := hoccup H N d b K hN hH hd hb (by omega) hscale hM
  have hC := blindStageVisibility_uniform (H := H) (N := N) (d := d) k l F w letter old b K S hd (by omega) (le_max_right _ _)
  have hLpos : 0 < (L : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold L
    omega
  have hVpos : 0 < δ*(L : ℝ) := mul_pos hδ hLpos
  have hD := blindStageCentered_uniform (d := d) k F (blindStagePacketCoefficient k l F w letter) hH
    (blindStagePacketCoefficient_abs k l F w letter) (blindStagePacketCoefficient_prefix k l F w letter)
    old b R hd hb (δ*(L : ℝ)) hVpos
  rw [Fintype.card_option,Fintype.card_fin] at hD
  have hmass : μ (((A∪B₀)∪C)∪D) ≤ blindStageFailureBound k M δ N K := by
    have H' := (measure_union_le (μ := μ) ((A∪B₀)∪C) D).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    unfold blindStageFailureBound
    exact H'.trans (add_le_add (add_le_add (add_le_add hA hB) hC) hD)
  have hprob := hmass.trans_lt (hsmall K hK N hscale hscale')
  by_contra h
  have he : (((A∪B₀)∪C)∪D : Set (BlindFiniteStageSample H N d)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_contra hz
    have hzA : z ∉ A := fun hA' => hz (Or.inl (Or.inl (Or.inl hA')))
    have hzB : z ∉ B₀ := fun hB' => hz (Or.inl (Or.inl (Or.inr hB')))
    have hzC : z ∉ C := fun hC' => hz (Or.inl (Or.inr hC'))
    have hzD : z ∉ D := fun hD' => hz (Or.inr hD')
    exact h ⟨z,not_not.mp hzA,hzB,hzC,hzD⟩
  rw [he,measure_univ] at hprob
  exact lt_irrefl _ hprob

end
end Agafonov.Algthermo.Heads
