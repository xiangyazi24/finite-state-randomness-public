module
public import Agafonov.Algthermo.Heads.BlindReadFootprint
public import Agafonov.Algthermo.Heads.BlindSlots
@[expose] public section

/-!
# Radius permission and the loss of source centers

The permission tests in the restricted blind separator (§§2.3–2.4)
keep every watched trailer outside a radius about the current
source. The finite permission loss is bounded by the sum of the
watched occupations, and a passing contact misses an entire
short source block in each watched record window.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

/-- A watched trailer is far enough from a source cell for a
short-block replay. -/
def blindRadiusAway (R p c : ℕ) : Prop := p+2*R ≤ c ∨ c+2*R ≤ p

/-- A failed radius test is a hit in a fixed integer band for
the displacement from the toggle. -/
theorem blindRadiusNear_iff (R p c : ℕ) :
    ¬ blindRadiusAway R p c ↔ -(2*(R : ℤ))+1 ≤ (p : ℤ)-c ∧ (p : ℤ)-c < 2*(R : ℤ) := by
  unfold blindRadiusAway
  omega

/-- The stage permits a retained guarded slot when every watched
physical trailer passes its radius test. -/
def blindRadiusPermit {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (x : ℕ → Fin 2) (start R i : ℕ) : Prop :=
  ∀ h, blindRadiusAway R (feedbackRun (F h) x (start+16*i+7)).1 (blindSlotSource x start i)

/-- All losses from the watched radius tests charge their
individual near-band occupations. The argument allows several
heads to veto the same slot. -/
theorem blindRadius_permitted_card {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (x : ℕ → Fin 2) (start R n : ℕ) :
    let T := (Finset.range n).filter (blindSlotRetained x start)
    let P := T.filter (blindRadiusPermit k F x start R)
    let O (h : Fin m) := (Finset.range n).filter (fun i =>
      ¬ blindRadiusAway R (feedbackRun (F h) x (start+16*i+7)).1 (blindSlotSource x start i))
    T.card ≤ P.card+∑ h, (O h).card := by
  intro T P O
  have hsub : T ⊆ P∪Finset.univ.biUnion O := by
    intro i hi
    by_cases hp : blindRadiusPermit k F x start R i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hp⟩)
    · unfold blindRadiusPermit at hp
      push Not at hp
      obtain ⟨h,hh⟩ := hp
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨h,Finset.mem_univ _,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hh⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

/-- A permitted slot has no watched trailer read in its short
source block throughout a complete preleader record window. -/
theorem blindRadiusPermit_outside_records {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (x : ℕ → Fin 2) (start R i a b l : ℕ) (h : Fin m)
    (hl : l < R) (hlt : l ≤ start+16*i+7)
    (hc : a ≤ blindSlotSource x start i ∧ blindSlotSource x start i ≤ b)
    (hb : b-a ≤ R) (hperm : blindRadiusPermit k F x start R i) :
    ∀ j : Fin l, let p := (feedbackRun (F h) x (start+16*i+7+j.val-l)).1
      p < a ∨ b < p :=
  blindSourceBlock_outside_records (F h) x l (start+16*i+7) a b (blindSlotSource x start i) R
    hl hlt hc hb (hperm h)

end Agafonov.Algthermo.Heads
