module
public import Agafonov.Algthermo.Heads.FlaggedCleanGeometry
public import Agafonov.Algthermo.Heads.FlaggedWindowCapital
@[expose] public section

/-!
# Eligibility of a flag-and-copy block from its preceding flags

The non-contact event for Theorem E in *Selection-based multi-head
Kamae–Weiss* (§3.7.2) excludes phase changes and the initial
catch-up part of each copy phase. It also excludes a read window
touching the interval of eligible source ranks. The event is
determined by the old flags of a fixed configuration.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- A block is within its copy phase and no selected source candidate
in the requisite rank interval lies in an old data window. -/
def flaggedNoncontact (g : ℕ → ℕ) (f : ℕ → Fin 2) (N L : ℕ) (O : Finset ℕ) : Prop :=
  let R := retained (fun j => f j = 1) N
  ∃ a : ℕ, L < g a ∧ a+g a < R/2 ∧
    (∀ i, a ≤ i → i ≤ R/2+L → g i = g a) ∧
    ∀ i ∈ O, f i = 1 →
      let r := retained (fun j => f j = 1) i
      ¬ (R-(2*g a+2) ≤ r ∧ r ≤ R-(2*g a+2)+L+2)

private theorem retained_congr_before (f f' : ℕ → Fin 2) (N : ℕ)
    (h : ∀ j < N, f j = f' j) :
    retained (fun j => f j = 1) N = retained (fun j => f' j = 1) N := by
  induction N with
  | zero => simp [retained]
  | succ n ih =>
    rw [retained_succ,retained_succ,ih (fun j hj => h j (by omega)),h n (by omega)]

private theorem flaggedNoncontact_congr (g : ℕ → ℕ) (f f' : ℕ → Fin 2) (N L : ℕ) (O : Finset ℕ)
    (hO : ∀ i ∈ O, i < N) (h : ∀ j < N, f j = f' j) :
    flaggedNoncontact g f N L O ↔ flaggedNoncontact g f' N L O := by
  unfold flaggedNoncontact
  dsimp only
  rw [retained_congr_before f f' N h]
  apply exists_congr
  intro a
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
  constructor <;> intro hn i hi hset
  · rw [← retained_congr_before f f' i (fun j hj => h j (hj.trans (hO i hi)))]
    exact hn i hi ((h i (hO i hi)).trans hset)
  · rw [retained_congr_before f f' i (fun j hj => h j (hj.trans (hO i hi)))]
    exact hn i hi ((h i (hO i hi)).symm.trans hset)

/-- On the canonical rooted flag-and-copy tape, a non-contact block
of a fixed incoming configuration gives the uniform Markov bound. -/
theorem flaggedNoncontact_block_tail (g : ℕ → ℕ) (N L : ℕ)
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (s : Fin q)
    (p : Fin k → ℕ) (T : ℝ) (hT : 0 < T) :
    fairRootLaw FlagCopyRoots {z | flaggedNoncontact g (copyFlags z) N L (flaggedPastData N L p) ∧
      T ≤ (blockTrace G (prefixList (flaggedRootTape g z) (2*N)) s p
        (prefixList (fun t => flaggedRootTape g z (2*N+t)) (2*L))).factors.prod} ≤
      ENNReal.ofReal (1/T) := by
  let O := flaggedPastData N L p
  have hO (i : ℕ) (hi : i ∈ O) : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  let pad (w : Fin N → Fin 2) (t : ℕ) := if ht : t < N then w ⟨t,ht⟩ else 0
  let eligible (w : Fin N → Fin 2) := flaggedNoncontact g (pad w) N L O
  have he (f : ℕ → Fin 2) : eligible (fun i : Fin N => f i.val) ↔ flaggedNoncontact g f N L O := by
    apply flaggedNoncontact_congr g _ _ N L O hO
    intro t ht
    exact dite_eq_left ht
  have hgeom (f : ℕ → Fin 2) (h : eligible (fun i : Fin N => f i.val)) :
      Function.Injective (fun j : Fin L => flaggedPairRoot g f (N+j.val)) ∧
      ∀ i : O, ∀ j : Fin L, flaggedPairRoot g f i.val ≠ flaggedPairRoot g f (N+j.val) := by
    obtain ⟨a,hL,hstart,hflat,hn⟩ := (he f).1 h
    obtain ⟨hinj,hd⟩ := flaggedPairRoot_clean_window g f N L a O hO hL hstart hflat hn
    have hm (j : Fin L) : N+j.val ∈ Set.Ico N (N+L) :=
      ⟨Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _⟩
    exact ⟨fun i j hij => Fin.ext (Nat.add_left_cancel (hinj (hm i) (hm j) hij)),
      fun i j => hd i.val i.property _ (hm j)⟩
  have H := flaggedWindow_blockTrace_tail g N L G s p T hT eligible hgeom
  simpa only [he] using H

end
end Agafonov.Algthermo.Heads
