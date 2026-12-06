module
public import Agafonov.Algthermo.Heads.BlindStageSpeedLaw
public import Agafonov.Algthermo.Heads.BlindPermissionLaw
public import Agafonov.Algthermo.Heads.BlindDrawWordLaw
@[expose] public section

/-!
# Transferring blind radius occupations to the copied stage

The restricted separator (§2.3) tests a fixed guessed
behavioral entrance on the emitted target. Its permission
loss is a finite target-only event, so the averaged guarded
law gives the same bound as the fair occupation theorem.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The radius occupation count for one guessed incoming
behavioral state and a prescribed target word. -/
def blindPermissionCount (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (p c R slots : ℕ) (w : List (Fin 2)) : ℕ :=
  ((Finset.range slots).filter (fun i =>
    let u := w.take (16*i+7)
    ¬ blindRadiusAway R (u.foldl (blindBehavioralStep k F) (p,s)).1
      (u.foldl finiteToggleStep (s.2,c)).2)).card

/-- At a matching entrance the guessed occupation counts
exactly the physical candidate slots near the watched head. -/
theorem blindPermissionCount_matches {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (start R slots L : ℕ) (hL : 16*slots ≤ L) :
    let w := prefixList (fun i => x (start+i)) L
    blindPermissionCount k (blindDriftTable F) (blindDriftStateOf F x start)
      (feedbackRun F x start).1 (toggleRun x start).2 R slots w =
    ((Finset.range slots).filter (fun i => ¬ blindRadiusAway R (feedbackRun F x (start+16*i+7)).1
      (blindSlotSource x start i))).card := by
  intro w
  unfold blindPermissionCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  apply and_congr_right
  intro hi
  have h : 16*i+7 ≤ L := by omega
  have hw : w.take (16*i+7) = prefixList (fun j => x (start+j)) (16*i+7) := by
    unfold w
    rw [← Nat.add_sub_of_le h,prefix_add,List.take_append_of_le_length]
    · rw [List.take_of_length_le (by rw [prefix_length])]
    · rw [prefix_length]
  rw [hw,blindBehavioralWord_matches F hF x start,
    show (blindDriftStateOf F x start).2 = (toggleRun x start).1 from rfl]
  rw [← toggleRun_word x start (16*i+7)]
  simp only [blindSlotSource,Nat.add_assoc]

/-- A fixed-entrance permission-loss test has its fair bound
under the uniform finite source and noisy-target draws. -/
theorem blindPermissionCount_uniform_tail (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : ℝ, 0 < B ∧
    ∀ (L d b : ℕ), 0 < L → 0 < d → b ≤ d →
    ∀ (s : BlindDriftState), s.1.length ≤ k → ∀ p c R j n stride : ℕ,
      0 < R → 0 < stride → ∀ t : ℝ, 0 ≤ t → ∀ (permit : List (Fin 2) → ℕ → Prop),
      let D := j*M+n
      let slots := D/16
      let κ := ((4*R-1 : ℕ) : ℝ)*B/Real.sqrt ((stride : ℝ)+1)
      ENNReal.ofReal (∑ src : Fin L → Fin 2, ∑ a : Fin D → Fin (2*d),
        (1/(2*(d : ℝ)))^D*(if ((j*M : ℕ) : ℝ)+2*κ*n+(stride : ℝ)*(t+1) <
          (blindPermissionCount k F s p c R slots
            (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots permit src))
              (finiteEmissionDraws (fun i => blindUniformDraw b (a i))) D) : ℝ)
          then (1/2 : ℝ)^L else 0)) ≤
        (1-((2 : ℝ≥0∞)⁻¹)^M)^j+(stride : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨M,hM,B,hB,h⟩ := blindPermission_fair_tail k F
  refine ⟨M,hM,B,hB,?_⟩
  intro L d b hL hd hb s hs p c R j n stride hR hstride t ht permit D slots κ
  let T (w : List (Fin 2)) := ((j*M : ℕ) : ℝ)+2*κ*n+(stride : ℝ)*(t+1) <
    (blindPermissionCount k F s p c R slots w : ℝ)
  rw [show (∑ src : Fin L → Fin 2, ∑ a : Fin D → Fin (2*d), (1/(2*(d : ℝ)))^D*
      (if T (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots permit src))
        (finiteEmissionDraws (fun i => blindUniformDraw b (a i))) D) then (1/2 : ℝ)^L else 0)) =
      Agafonov.wordProb D (fun a => T (List.ofFn a)) from
    blindUniformTarget_wordProb hL hd hb slots permit T,
    ← fairRoot_test_eq_wordProb D (fun a => T (List.ofFn a))]
  have he (x : ℕ → Fin 2) (i : ℕ) (hi : i < slots) :
      (prefixList x D).take (16*i+7) = prefixList x (16*i+7) := by
    have H : 16*i+7 ≤ D := by dsimp [slots] at hi; omega
    rw [← Nat.add_sub_of_le H,prefix_add,List.take_append_of_le_length]
    · rw [List.take_of_length_le (by rw [prefix_length])]
    · rw [prefix_length]
  have hset : {x : ℕ → Fin 2 | T (List.ofFn (fun i : Fin D => x i.val))} =
      {x | ((j*M : ℕ) : ℝ)+2*κ*n+(stride : ℝ)*(t+1) <
        (((Finset.range slots).filter (fun i =>
          let w := prefixList x (16*i+7)
          ¬ blindRadiusAway R (w.foldl (blindBehavioralStep k F) (p,s)).1
            (w.foldl finiteToggleStep (s.2,c)).2)).card : ℝ)} := by
    ext x
    have hc : blindPermissionCount k F s p c R slots (prefixList x D) =
        ((Finset.range slots).filter (fun i =>
          let w := prefixList x (16*i+7)
          ¬ blindRadiusAway R (w.foldl (blindBehavioralStep k F) (p,s)).1
            (w.foldl finiteToggleStep (s.2,c)).2)).card := by
      unfold blindPermissionCount
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      exact and_congr_right (fun hi => by rw [he x i hi])
    change T (prefixList x D) ↔ _
    simp only [T,Set.mem_ofPred_eq,hc]
  rw [hset]
  exact h s hs p c R j n stride hR hstride t ht

end
end Agafonov.Algthermo.Heads
