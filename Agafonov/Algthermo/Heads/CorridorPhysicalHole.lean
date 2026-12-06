module
public import Agafonov.Algthermo.Heads.SelectorStageReplaySchedule
public import Agafonov.Algthermo.Heads.BlockReplay
@[expose] public section

/-!
# Reconstructing a physical old view around a withheld source hole

The noncontact replay in *Selection-based multi-head Kamae–Weiss*
(§3.14.14) guesses the source exit control, position and retained
count. Replacing the hidden physical and selected entries by zeros
then preserves all exterior letters along every continuation whose
copy references avoid the hidden selected interval.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- Matching the old physical prefix matches its full corridor trace. -/
theorem corridorActualTrace_congr_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x y : ℕ → Fin 2) (left t : ℕ) (h : ∀ i < t, y i = x i) :
    corridorActualTrace R y left t = corridorActualTrace R x left t := by
  have hr := selectionRun_congr_prefix R x y t h
  have hw : prefixList y t = prefixList x t := congrArg List.ofFn (funext (fun i : Fin t => h i.val i.isLt))
  unfold corridorActualTrace
  rw [hr,hw,selectedWord_congr_physical_prefix R x y t h]

/-- The guessed hole exit fills the hidden entries in both words
with zeros, leaves the exterior prefixes intact and resets the
control and relative trailer to the guessed exit. -/
def corridorMaskedHoleExit {Q : Type} (before : CorridorTrace Q) (state : Q) (tail endTime endRank : ℕ) : CorridorTrace Q :=
  ⟨state,tail,before.leader++List.replicate (endTime-before.leader.length) 0,
    before.selected++List.replicate (endRank-before.selected.length) 0⟩

private theorem maskedPrefix_zero (x : ℕ → Fin 2) (a b : ℕ) (hab : a ≤ b) :
    maskedWordAgreement a b (prefixList x b)
      (prefixList x a++List.replicate (b-a) 0) := by
  refine ⟨?_,?_⟩
  · rw [prefix_length,List.length_append,prefix_length,List.length_replicate,Nat.add_sub_of_le hab]
  · intro i hi
    rcases hi with hi|hi
    · have h₀ : i < (prefixList x b).length := by rw [prefix_length]; omega
      have h₁ : i < (prefixList x a).length := by rw [prefix_length]; omega
      rw [List.getElem?_append_left h₁,List.getElem?_eq_getElem h₀,List.getElem?_eq_getElem h₁]
      simp only [prefixList,List.getElem_ofFn]
    · have h₀ : (prefixList x b).length ≤ i := by rwa [prefix_length]
      have h₁ : (prefixList x a++List.replicate (b-a) 0).length ≤ i := by
        rw [List.length_append,prefix_length,List.length_replicate,Nat.add_sub_of_le hab]
        exact hi
      rw [List.getElem?_eq_none h₀,List.getElem?_eq_none h₁]

/-- At a matched source exit the zero-filled replay agrees with
all exterior cells and retained entries. -/
theorem corridorMaskedHoleExit_agrees {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (left a b : ℕ) (hab : a ≤ b)
    (state : Fin q) (tail rank : ℕ)
    (hs : state = (R.run x b).1) (hp : tail = (R.run x b).2 0-left)
    (hr : rank = retained (adaptiveFlag R x) b) :
    CorridorMaskedAgreement a b (retained (adaptiveFlag R x) a) rank
      (corridorActualTrace R x left b)
      (corridorMaskedHoleExit (corridorActualTrace R x left a) state tail b rank) := by
  refine ⟨hs.symm,hp.symm,?_,?_⟩
  · change maskedWordAgreement a b (prefixList x b)
      (prefixList x a++List.replicate (b-(prefixList x a).length) 0)
    rw [prefix_length]
    exact maskedPrefix_zero x a b hab
  · let y := output x (adaptiveFlag R x)
    change maskedWordAgreement (retained (adaptiveFlag R x) a) rank (selectedWord x (adaptiveFlag R x) b)
      (selectedWord x (adaptiveFlag R x) a++List.replicate (rank-(selectedWord x (adaptiveFlag R x) a).length) 0)
    rw [hr,selectedWord_eq_output,selectedWord_eq_output,prefix_length]
    exact maskedPrefix_zero y _ _ (retainedMonotone (adaptiveFlag R x) hab)

/-- The actual continuation and the masked replay agree outside
both holes, if every intervening copy points to an exterior rank. -/
theorem corridorMaskedPhysicalReplay_agrees {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x side raw : ℕ → Fin 2) (source : ℕ → Option ℕ) (left a b r s N : ℕ)
    (masked : CorridorTrace (Fin q))
    (hstart : CorridorMaskedAgreement a b r s (corridorActualTrace R x left b) masked)
    (hstep : ∀ i < N, corridorActualTrace R x left (b+i+1) =
      corridorStep R side source (raw (b+i)) (corridorActualTrace R x left (b+i)))
    (hcopy : ∀ i < N, R.accepts (corridorActualTrace R x left (b+i)).state = true →
      ∀ j, source (corridorActualTrace R x left (b+i)).selected.length = some j → j < r ∨ s ≤ j) :
    CorridorMaskedAgreement a b r s (corridorActualTrace R x left (b+N))
      ((prefixList (fun i => raw (b+i)) N).foldl (fun t c => corridorStep R side source c t) masked) := by
  induction N with
  | zero => simpa only [Nat.add_zero,prefix_zero,List.foldl_nil] using hstart
  | succ N ih =>
      have h := ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self N)))
        (fun i hi => hcopy i (hi.trans (Nat.lt_succ_self N)))
      rw [show b+(N+1) = b+N+1 by omega,hstep N (Nat.lt_succ_self _),
        AdaptiveMultiheadGambler.prefixList_snoc',List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact corridorStep_masked_agrees R side source (raw (b+N)) a b r s _ _ h (hcopy N (Nat.lt_succ_self _))

/-- The old word reconstructed by the masked replay has exactly the
same block capital as the matching physical old word whenever all
trailer read windows avoid the hidden physical interval. -/
theorem maskedPhysicalBlock_factors {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (a b : ℕ) (v w : List (Fin 2)) (h : maskedWordAgreement a b v w)
    (state : Fin q) (pos : Fin k → ℕ) (u : List (Fin 2))
    (haway : ∀ i : Fin k, pos i+u.length < a ∨ b ≤ pos i) :
    (blockTrace G v state pos u).factors = (blockTrace G w state pos u).factors := by
  apply (blockTrace_local G v w h.1 state pos u ?_).2.2
  intro i t ht hpos hhi
  have ht' : t < w.length := h.1 ▸ ht
  have he := h.2 t (by rcases haway i with h₀|h₁ <;> omega)
  rw [List.getElem?_eq_getElem ht,List.getElem?_eq_getElem ht'] at he
  exact Option.some.inj he

end Agafonov.Algthermo.Heads
