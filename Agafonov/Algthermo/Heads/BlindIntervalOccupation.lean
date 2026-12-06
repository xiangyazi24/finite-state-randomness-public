module
public import Agafonov.Algthermo.Heads.BlindCollarOccupation
public import Agafonov.Algthermo.Heads.StrideRowOccupancy
@[expose] public section

/-!
# Summing erased displacement tests on a physical interval

The restricted blind separator (§2.3) charges all positions at
which a watched head is near the toggle, including times before
the erased chain settles. After the deterministic collar, the
stride rows give a uniform bound for the remaining interval.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- A fair erased run from any bounded record has exponentially
small probability of exceeding the interval band budget. The
transient error is paid once for all of the stride rows. -/
theorem blindDrift_intervalBand_tail (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (s : BlindDriftState), s.1.length ≤ k → ∀ (j L d w : ℕ), 0 < d → ∀ (y : ℤ) (t : ℝ), 0 ≤ t →
      let N := j*M
      let κ := (w : ℝ)*B/Real.sqrt ((d : ℝ)+1)
      let hit (x : ℕ → Fin 2) (i : ℕ) :=
        let V := blindDriftWordWeight k F s (prefixList x i)
        y ≤ V ∧ V < y+w
      fairRootLaw ℕ {x | 2*κ*L+(d : ℝ)*(t+1) <
        (((Finset.Ico N (N+L)).filter (hit x)).card : ℝ)} ≤
        (1-((2 : ℝ≥0∞)⁻¹)^M)^j+(d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨M,hM,hTransient⟩ := blindDrift_transient_tail k F
  obtain ⟨B,hB,hRows⟩ := blindDrift_collarRow_tail k F
  refine ⟨M,hM,B,hB,?_⟩
  intro s hs j L d w hd y t ht N κ hit
  let G (x : ℕ → Fin 2) := ∃ C : Finset BlindDriftState,
    ClosedLetterClass (blindDriftStep k F) C ∧ (prefixList x N).foldl (blindDriftStep k F) s ∈ C
  let n (r : Fin d) := (L-1-r.val)/d
  let E (r : Fin d) : Set (ℕ → Fin 2) := {x | G x ∧
    2*κ*(n r : ℝ)+t ≤ (bandHitCount (fun i : Fin (n r) => decide (hit x (N+r.val+(i.val+1)*d))) : ℝ)}
  have hcover : {x | 2*κ*L+(d : ℝ)*(t+1) <
      (((Finset.Ico N (N+L)).filter (hit x)).card : ℝ)} ⊆ {x | ¬ G x} ∪ ⋃ r, E r := by
    intro x hx
    by_cases hG : G x
    · right
      by_contra h
      have hrows (r : Fin d) :
          ((((Finset.range (n r)).filter (fun i => hit x (N+r.val+(i+1)*d))).card : ℕ) : ℝ) ≤
            (2*κ)*(n r : ℝ)+t := by
        have hr : x ∉ E r := fun he => h (Set.mem_iUnion.mpr ⟨r,he⟩)
        have H : (bandHitCount (fun i : Fin (n r) =>
            decide (hit x (N+r.val+(i.val+1)*d))) : ℝ) < 2*κ*(n r : ℝ)+t :=
          not_le.mp (fun he => hr ⟨hG,he⟩)
        have heq :
            bandHitCount (fun i : Fin (n r) => decide (hit x (N+r.val+(i.val+1)*d))) =
              ((Finset.range (n r)).filter (fun i => hit x (N+r.val+(i+1)*d))).card := by
          unfold bandHitCount
          apply Finset.card_bij (fun i _ => i.val)
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
              decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2⟩
          · intro i _ j _ hij
            exact Fin.ext hij
          · intro i hi
            obtain ⟨hin,hP⟩ := Finset.mem_filter.mp hi
            exact ⟨⟨i,Finset.mem_range.mp hin⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hP⟩,rfl⟩
        rw [heq] at H
        exact H.le
      have hocc := strideRowOccupancy_le (hit x) N L d hd (2*κ) t
        (by unfold κ; positivity) ht (fun r hr _ => by
          refine le_trans ?_ (hrows ⟨r,hr⟩)
          exact Nat.cast_le.mpr (Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter] at hi ⊢
            exact hi)))
      apply (not_lt_of_ge ?_) (Set.mem_ofPred.mp hx)
      refine le_trans ?_ hocc
      exact Nat.cast_le.mpr (Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter] at hi ⊢
        exact hi))
    · exact Or.inl hG
  calc
    _ ≤ fairRootLaw ℕ ({x | ¬ G x} ∪ ⋃ r, E r) := measure_mono hcover
    _ ≤ fairRootLaw ℕ {x | ¬ G x} + fairRootLaw ℕ (⋃ r, E r) := measure_union_le _ _
    _ ≤ (1-((2 : ℝ≥0∞)⁻¹)^M)^j+∑ _r : Fin d, ENNReal.ofReal ((2 : ℝ)^(-t)) := by
      refine add_le_add (hTransient s hs j) ((measure_iUnion_fintype_le _ _).trans ?_)
      exact Finset.sum_le_sum (fun r _ => hRows s N r.val d w (n r) y t)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end Agafonov.Algthermo.Heads
