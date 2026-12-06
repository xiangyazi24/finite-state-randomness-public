module
public import Agafonov.Algthermo.Heads.BlindBehavioralReplay
public import Agafonov.Algthermo.Heads.BlindIntervalOccupation
public import Agafonov.Algthermo.Heads.ToggleFairSpeed
@[expose] public section

/-!
# Fair occupation bounds for each prescribed blind entrance

In the restricted blind separator (§2.3), the radius veto
compares a watched position with the actual toggle position.
The erased additive displacement gives this comparison at
every time in a fixed target word from a prescribed entrance.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The erased path weight translates the initial physical
displacement into the final physical displacement. -/
theorem blindBehavioral_displacement (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (p c : ℕ) (w : List (Fin 2)) :
    (((w.foldl (blindBehavioralStep k F) (p,s)).1 : ℕ) : ℤ)-
      (w.foldl finiteToggleStep (s.2,c)).2 = (p : ℤ)-c+blindDriftWordWeight k F s w := by
  induction w generalizing p c s with
  | nil => simp [blindDriftWordWeight,rejoiningPathWeight]
  | cons b w ih =>
    let s' := blindDriftStep k F s b
    let p' := p+(F s.1 b).toNat
    let c' := c+(if b = 1 then 0 else (!s.2).toNat)
    have hT : finiteToggleStep (s.2,c) b = (s'.2,c') := by
      by_cases h : b = 1 <;> simp [finiteToggleStep,c',s',blindDriftStep,h]
    simp only [List.foldl_cons,blindBehavioralStep,hT]
    change _ - _ = (p : ℤ)-c+
      (blindDriftIncrementInt F s b+blindDriftWordWeight k F s' w)
    rw [ih (s := s') (p := p') (c := c')]
    unfold blindDriftIncrementInt p' c'
    by_cases h : b = 1 <;> simp only [h,ite_true,ite_false,Nat.cast_add,Nat.cast_zero] <;> ring

private theorem blindBehavioral_near_iff (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (p c R : ℕ) (hR : 0 < R) (w : List (Fin 2)) :
    let P := (w.foldl (blindBehavioralStep k F) (p,s)).1
    let C := (w.foldl finiteToggleStep (s.2,c)).2
    let y := -(2*(R : ℤ))+1-((p : ℤ)-c)
    let V := blindDriftWordWeight k F s w
    ¬ blindRadiusAway R P C ↔ y ≤ V ∧ V < y+(4*R-1 : ℕ) := by
  intro P C y V
  rw [blindRadiusNear_iff]
  have H : (P : ℤ)-C = (p : ℤ)-c+V := blindBehavioral_displacement k F s p c w
  change _ ↔ -(2*(R : ℤ))+1-((p : ℤ)-c) ≤ V ∧
    V < -(2*(R : ℤ))+1-((p : ℤ)-c)+(4*R-1 : ℕ)
  dsimp only [P,C,V] at H ⊢
  omega

/-- A prescribed target entrance under the fair-word law loses
few guarded candidates to a single watched head. The bound is
uniform over both incoming physical positions. -/
theorem blindPermission_fair_tail (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (s : BlindDriftState), s.1.length ≤ k → ∀ p c R j L d : ℕ, 0 < R → 0 < d → ∀ t : ℝ, 0 ≤ t →
      let N := j*M
      let κ := ((4*R-1 : ℕ) : ℝ)*B/Real.sqrt ((d : ℝ)+1)
      let bad (x : ℕ → Fin 2) (i : ℕ) :=
        let w := prefixList x (16*i+7)
        ¬ blindRadiusAway R (w.foldl (blindBehavioralStep k F) (p,s)).1
          (w.foldl finiteToggleStep (s.2,c)).2
      fairRootLaw ℕ {x | (N : ℝ)+2*κ*L+(d : ℝ)*(t+1) <
        (((Finset.range ((N+L)/16)).filter (bad x)).card : ℝ)} ≤
        (1-((2 : ℝ≥0∞)⁻¹)^M)^j+(d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨M,hM,B,hB,H⟩ := blindDrift_intervalBand_tail k F
  refine ⟨M,hM,B,hB,?_⟩
  intro s hs p c R j L d hR hd t ht N κ bad
  let y : ℤ := -(2*(R : ℤ))+1-((p : ℤ)-c)
  let hit (x : ℕ → Fin 2) (i : ℕ) :=
    let V := blindDriftWordWeight k F s (prefixList x i)
    y ≤ V ∧ V < y+(4*R-1 : ℕ)
  have hsub : {x | (N : ℝ)+2*κ*L+(d : ℝ)*(t+1) <
      (((Finset.range ((N+L)/16)).filter (bad x)).card : ℝ)} ⊆
      {x | 2*κ*L+(d : ℝ)*(t+1) < (((Finset.Ico N (N+L)).filter (hit x)).card : ℝ)} := by
    intro x hx
    let S := (Finset.range ((N+L)/16)).filter (bad x)
    let A := Finset.range N
    let B₀ := (Finset.Ico N (N+L)).filter (hit x)
    let m (i : ℕ) := 16*i+7
    have hi : Function.Injective m := fun a b h => by unfold m at h; omega
    have hcover : S.image m ⊆ A∪B₀ := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      by_cases h : m i < N
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hcap : 16*((N+L)/16) ≤ N+L := by omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega,by unfold m; omega⟩,
            (blindBehavioral_near_iff k F s p c R hR (prefixList x (m i))).1 (Finset.mem_filter.mp hi).2⟩)
    have hcard : S.card ≤ N+B₀.card := by
      rw [← Finset.card_image_of_injective S hi]
      exact (Finset.card_le_card hcover).trans (by simpa only [A,Finset.card_range] using Finset.card_union_le A B₀)
    have hc : (S.card : ℝ) ≤ (N : ℝ)+B₀.card := by exact_mod_cast hcard
    change (N : ℝ)+2*κ*L+(d : ℝ)*(t+1) < (S.card : ℝ) at hx
    change 2*κ*L+(d : ℝ)*(t+1) < (B₀.card : ℝ)
    linarith only [hx,hc]
  exact (measure_mono hsub).trans (H s hs j L d (4*R-1) hd y t ht)

end
end Agafonov.Algthermo.Heads
