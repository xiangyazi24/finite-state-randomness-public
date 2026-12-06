module
public import Agafonov.Algthermo.Heads.FairRootPredictable
public import Agafonov.Algthermo.Heads.BlindPhysicalStage
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section

/-!
# Raw-slot supply on independent virtual streams

The restricted blind separator's physical stage (§2.2) has
independent virtual target and source streams before transport
is tested. The guard and flank estimates combine on their
product law, so no transport conditioning is involved.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

private theorem blindVirtualPosition_le (x : ℕ → Fin 2) (n : ℕ) :
    (toggleRun x n).2 ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toggleRun]
    by_cases h : x n = 1
    · simp only [ite_eq_left h]
      omega
    · simp only [ite_eq_right h]
      have H := Bool.toNat_le (!(toggleRun x n).1)
      omega

private theorem blindVirtualGuard_stable (v v' : ℕ → Fin 2) (m : ℕ)
    (h : ∀ i < 16*m, v i = v' i) :
    blindVirtualGuards v m = blindVirtualGuards v' m := by
  ext i
  have hi := i.isLt
  have h₀ (j : ℕ) (hj : j ≤ 5) : v (0+16*i.val+j) = v' (0+16*i.val+j) := h _ (by omega)
  have h₁ : v (0+16*i.val+6) = v' (0+16*i.val+6) := h _ (by omega)
  have hmem (u : ℕ → Fin 2) :
      i ∈ blindVirtualGuards u m ↔ blindSlotGuard u 0 i.val := by
    change i ∈ Finset.univ.filter (fun j : Fin m => blindSlotGuard u 0 j.val) ↔ _
    exact ⟨fun hu => (Finset.mem_filter.mp hu).2,
      fun hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  rw [hmem v, hmem v']
  unfold blindSlotGuard
  rw [h₁]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [h₀ j hj]

/-- Raw target guards and source flanks depend only on their bounded prefixes. -/
theorem blindVirtualRetained_stable (v v' x x' : ℕ → Fin 2) (m : ℕ)
    (hv : ∀ i < 16*m, v i = v' i) (hx : ∀ i < 16*m+5, x i = x' i) :
    blindVirtualRetained v x m = blindVirtualRetained v' x' m := by
  ext i
  have hi := i.isLt
  have hstate := blindStage_toggle_eq v v' (0+16*i.val+7) (fun j hj => hv j (by omega))
  have he : blindVirtualCenter v i.val = blindVirtualCenter v' i.val := by
    simp only [blindVirtualCenter,blindSlotSource,hstate]
  let c := blindVirtualCenter v' i.val
  have hc : 2 ≤ c := by unfold c blindVirtualCenter; omega
  have hbound : c+2 < 16*m+5 := by
    have H := blindVirtualPosition_le v' (0+16*i.val+7)
    unfold c blindVirtualCenter blindSlotSource
    omega
  simp only [blindVirtualRetained,Finset.mem_filter,blindVirtualGuard_stable v v' m hv,he]
  rw [blindFlankQualified_iff _ c hc,blindFlankQualified_iff _ c hc]
  rw [hx (c-2) (by omega),hx (c-1) (by omega),hx (c+1) (by omega),hx (c+2) hbound]

/-- The raw candidate count is measurable because both of its
stream views use bounded physical prefixes. -/
theorem measurableSet_blindVirtualCount (m : ℕ) (c : ℝ) :
    MeasurableSet {p : (ℕ → Fin 2) × (ℕ → Fin 2) |
      ((blindVirtualRetained p.1 p.2 m).card : ℝ) < c} := by
  let L := 16*m+5
  let read (p : (ℕ → Fin 2) × (ℕ → Fin 2)) : (Fin L → Fin 2) × (Fin L → Fin 2) :=
    (fun i => p.1 i.val,fun i => p.2 i.val)
  let pad (x : Fin L → Fin 2) (i : ℕ) : Fin 2 := if h : i < L then x ⟨i,h⟩ else 0
  let E : Set ((Fin L → Fin 2) × (Fin L → Fin 2)) :=
    {p | ((blindVirtualRetained (pad p.1) (pad p.2) m).card : ℝ) < c}
  have hm : Measurable read :=
    (Measurable.of_eval (fun i => (measurable_pi_apply i.val).comp measurable_fst)).prodMk
      (Measurable.of_eval (fun i => (measurable_pi_apply i.val).comp measurable_snd))
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  convert hm hE using 1
  ext p
  change ((blindVirtualRetained p.1 p.2 m).card : ℝ) < c ↔
    ((blindVirtualRetained (pad (read p).1) (pad (read p).2) m).card : ℝ) < c
  rw [blindVirtualRetained_stable p.1 (pad (read p).1) p.2 (pad (read p).2) m
    (fun i hi => by simp only [pad,dite_eq_left (show i < L by dsimp [L]; omega),read]) (fun i hi => by simp only [pad,dite_eq_left (show i < L from hi),read])]

/-- The joint raw count falls below one half the expected guard
count times one half the expected flank fraction only with the
sum of the two exponential failure bounds. -/
theorem blindVirtualRetained_joint_tail (m : ℕ) :
    ((fairRootLaw ℕ).prod (fairRootLaw ℕ)) {p |
      ((blindVirtualRetained p.1 p.2 m).card : ℝ) < (m : ℝ)/8192} ≤
        ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(m : ℝ)))+
          ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(m : ℝ))) := by
  let μ := fairRootLaw ℕ
  let P : Set (ℕ → Fin 2) := {v | ((blindVirtualGuards v m).card : ℝ) < (m : ℝ)/256}
  let A : Set ((ℕ → Fin 2) × (ℕ → Fin 2)) := {p |
    ((blindVirtualRetained p.1 p.2 m).card : ℝ) < (m : ℝ)/8192}
  have hP : MeasurableSet P := by
    apply measurableSet_of_finite_root_read (Finset.range (16*m))
    intro v v' h
    exact Iff.of_eq (congrArg (fun X : Finset (Fin m) => (X.card : ℝ) < (m : ℝ)/256)
      (blindVirtualGuard_stable v v' m (fun i hi => h i (Finset.mem_range.mpr hi))))
  have hA : MeasurableSet A := measurableSet_blindVirtualCount m _
  have hM : ((μ.prod μ) (Prod.fst ⁻¹' P)) = μ P := by
    rw [← Measure.map_apply measurable_fst hP]
    rw [(measurePreserving_fst (μ := μ) (ν := μ)).map_eq]
  let B := A ∩ (Prod.fst ⁻¹' P)ᶜ
  have hB : MeasurableSet B := hA.inter (hP.preimage measurable_fst).compl
  have hrow (v : ℕ → Fin 2) : μ (Prod.mk v ⁻¹' B) ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(m : ℝ))) := by
    by_cases hv : v ∈ P
    · have he : Prod.mk v ⁻¹' B = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h.2 hv)
      rw [he,measure_empty]
      exact zero_le
    · have hgood : (m : ℝ)/256 ≤ ((blindVirtualGuards v m).card : ℝ) := le_of_not_gt hv
      have hsub : Prod.mk v ⁻¹' B ⊆
          {x | ((blindVirtualRetained v x m).card : ℝ) < ((blindVirtualGuards v m).card : ℝ)/32} := by
        intro x hx
        have hh : ((blindVirtualRetained v x m).card : ℝ) < (m : ℝ)/8192 := hx.1
        change ((blindVirtualRetained v x m).card : ℝ) < ((blindVirtualGuards v m).card : ℝ)/32
        apply hh.trans_le
        calc
          (m : ℝ)/8192 = ((m : ℝ)/256)/32 := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hgood (by norm_num)
      apply (measure_mono hsub).trans ((blindVirtualFlank_lower_tail v m).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hlog : Real.log 2 < 1 := by
        have H := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        norm_num at H
        exact H
      nlinarith only [mul_le_mul_of_nonneg_left hgood
        (show 0 ≤ (1-Real.log 2)/32 by linarith)]
  have hmassB : (μ.prod μ) B ≤ ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(m : ℝ))) := by
    rw [Measure.prod_apply hB]
    exact (lintegral_mono hrow).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  calc
    _ ≤ (μ.prod μ) ((Prod.fst ⁻¹' P) ∪ B) := measure_mono (by
      intro v hv
      by_cases h : v.1 ∈ P
      · exact Or.inl h
      · exact Or.inr ⟨hv,h⟩)
    _ ≤ (μ.prod μ) (Prod.fst ⁻¹' P)+(μ.prod μ) B := measure_union_le _ _
    _ ≤ _ := by rw [hM]; exact add_le_add (blindVirtualGuard_lower_tail _) hmassB

end
end Agafonov.Algthermo.Heads
