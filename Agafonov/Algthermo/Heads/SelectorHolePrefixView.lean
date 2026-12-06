module
public import Agafonov.Algthermo.Heads.SelectorHoleRoots
public import Agafonov.Algthermo.Heads.CorridorPhysicalHole
@[expose] public section

/-!
# The exterior old view of a fixed adaptive copy block

In *Selection-based multi-head Kamae–Weiss* (§3.14.14), fix the
physical source hole, target entrance and guessed hole exit. The
old view can be reconstructed from the exterior raw coordinates
and the guessed constant-lag stage schedule.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- Reconstruct the entire old physical word using only the exterior
raw coordinates and the guessed state at the end of the hole. -/
def selectorHolePrefixWord {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (a c t left first last lag : ℕ)
    (exitState : Fin q) (exitTail exitRank : ℕ) (v : selectorHoleOutside a c t → Fin 2) : List (Fin 2) :=
  let raw := selectorHoleExterior a c t v
  let x := selectorGatedTape R K M P u raw
  let s := corridorActualTrace R x left a
  let exit := corridorMaskedHoleExit s exitState exitTail c exitRank
  let side := fun i => raw (left+i)
  let source := selectorStageReplaySchedule first last lag
  ((prefixList (fun i => raw (c+i)) (t-c)).foldl (fun z b => corridorStep R side source b z) exit).leader

/-- If the first hidden source rank is the source of the target
entrance pair, every earlier accepted copy points strictly before it. -/
theorem selectorStageReplaySchedule_earlier {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (a t n first last lag : ℕ) (hnt : n < t) (hf : adaptiveFlag R x n) (hlag : lag ≤ first)
    (ha : retained (adaptiveFlag R x) a = 2*(retained (adaptiveFlag R x) t/2-lag))
    (j : ℕ) (hj : selectorStageReplaySchedule first last lag (retained (adaptiveFlag R x) n) = some j) :
    j < retained (adaptiveFlag R x) a := by
  let F := adaptiveFlag R x
  let r := retained F n
  have hcount := retainedMonotone F (Nat.succ_le_of_lt hnt)
  rw [retained_succ,ite_eq_left hf] at hcount
  unfold selectorStageReplaySchedule at hj
  split at hj
  next h =>
    have he := Option.some.inj hj
    have hpar : r%2 = 1 := h.1
    have hfirst : first ≤ r/2 := h.2.1
    change 2*(r/2-lag) = j at he
    change retained F a = 2*(retained F t/2-lag) at ha
    change r+1 ≤ retained F t at hcount
    change j < retained F a
    omega
  next => contradiction

/-- The reconstructed old word agrees with the true old word
outside the withheld physical source interval, on a matched fixed
stage schedule and source exit. -/
theorem selectorHolePrefixWord_agrees {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (a c t left first last lag : ℕ) (exitState : Fin q) (exitTail exitRank : ℕ)
    (ha : corridorStageStart K j ≤ a) (hac : a ≤ c) (hct : c ≤ t)
    (ht : t ≤ corridorStageStart K j+corridorStageWidth K j) (hu : u.length ≤ a)
    (hlag : lag ≤ first) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let y := output x F
    let v := fun i : selectorHoleOutside a c t => raw i.val
    let side := fun i => selectorHoleExterior a c t v (left+i)
    exitState = (R.run x c).1 → exitTail = (R.run x c).2 0-left → exitRank = retained F c →
    retained F a = 2*(retained F t/2-lag) →
    (∀ i, selectorStageCopyPair R K M P j x i ↔ first ≤ i ∧ i < last) →
    (∀ i, first ≤ i → i < last → sparseSelectorSource P y i = i-lag) →
    (∀ n, c ≤ n → n < t → left ≤ (R.run x n).2 0 ∧
      side ((R.run x n).2 0-left) = x ((R.run x n).2 0)) →
    maskedWordAgreement a c (prefixList x t)
      (selectorHolePrefixWord R K M P u a c t left first last lag exitState exitTail exitRank v) := by
  intro x F y v side hstate htail hrank hsource hinterval hcopy hside
  let extRaw := selectorHoleExterior a c t v
  let x' := selectorGatedTape R K M P u extRaw
  have hbefore : ∀ i < a, x' i = x i := by
    have hpre := selectorGatedTape_prefix R K M P u extRaw (a-u.length)
    have hpre' := selectorGatedTape_prefix R K M P u raw (a-u.length)
    have he : selectorGatedWord R K M P u extRaw (a-u.length) = selectorGatedWord R K M P u raw (a-u.length) := by
      apply selectorGatedWord_congr_fresh
      intro i hi
      have hlt : i < a := by omega
      exact selectorHoleExterior_eq a c t raw i (by omega) (Or.inl hlt)
    rw [Nat.add_sub_of_le hu] at hpre hpre'
    have hp := hpre.trans (he.trans hpre'.symm)
    intro i hi
    exact congrFun (List.ofFn_injective hp) ⟨i,hi⟩
  have htrace := corridorActualTrace_congr_prefix R x x' left a hbefore
  let masked := corridorMaskedHoleExit (corridorActualTrace R x' left a) exitState exitTail c exitRank
  have hstart : CorridorMaskedAgreement a c (retained F a) exitRank (corridorActualTrace R x left c) masked := by
    change CorridorMaskedAgreement a c (retained F a) exitRank _
      (corridorMaskedHoleExit (corridorActualTrace R x' left a) exitState exitTail c exitRank)
    rw [htrace]
    exact corridorMaskedHoleExit_agrees R x left a c hac exitState exitTail exitRank hstate htail hrank
  let source := selectorStageReplaySchedule first last lag
  have hstep (i : ℕ) (hi : i < t-c) : corridorActualTrace R x left (c+i+1) =
      corridorStep R side source (extRaw (c+i)) (corridorActualTrace R x left (c+i)) := by
    have hpos := hside (c+i) (Nat.le_add_right _ _) (by omega)
    have hraw : extRaw (c+i) = raw (c+i) := selectorHoleExterior_eq a c t raw _ (by omega) (Or.inr (Nat.le_add_right _ _))
    rw [hraw]
    apply corridorActualTrace_step R x side raw source left (c+i) hpos.1 hpos.2
    exact selectorStageCopySchedule_letter R K M P j hK u raw first last lag left (c+i)
      (by omega) (by omega) (by omega) hinterval hcopy
  have hold (i : ℕ) (hi : i < t-c) : R.accepts (corridorActualTrace R x left (c+i)).state = true →
      ∀ k, source (corridorActualTrace R x left (c+i)).selected.length = some k → k < retained F a ∨ exitRank ≤ k := by
    intro hf k hk
    left
    change selectorStageReplaySchedule first last lag (selectedWord x F (c+i)).length = some k at hk
    rw [selectedWord_length] at hk
    exact selectorStageReplaySchedule_earlier R x a t (c+i) first last lag (by omega) hf hlag hsource k hk
  have H := corridorMaskedPhysicalReplay_agrees R x side extRaw source left a c (retained F a) exitRank
    (t-c) masked hstart hstep hold
  rw [Nat.add_sub_of_le hct] at H
  exact H.leader

end
end Agafonov.Algthermo.Heads
