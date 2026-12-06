module
public import Agafonov.Algthermo.Heads.SelectorFreeStreamLaw
public import Agafonov.Algthermo.Heads.FairRootQueryComparison
@[expose] public section

/-!
# The two prescribed selector streams and their shared retained letters

In *Selection-based multi-head Kamae–Weiss* (§3.14.10–12),
the even source clock and odd front clock read the same
retained letter at each paired rank. The other coordinates are
private to their own clock, including every dummy hold letter.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- Common retained rank roots and the two disjoint private root sets. -/
abbrev SelectorPairedRoots := ℕ ⊕ (Bool × SelectorFreeRoots)

/-- The source (`false`) shares its even retained roots; the
front (`true`) shares its odd retained roots with the source. -/
def selectorPairedRoot (side : Bool) : SelectorFreeRoots → SelectorPairedRoots
  | .inl (.inl (p,i)) => if p = side.toNat then .inl i else .inr (side,.inl (.inl (p,i)))
  | .inl (.inr i) => .inr (side,.inl (.inr i))
  | .inr r => .inr (side,.inr r)

private def selectorPairedLocalRoot (side : Bool) : SelectorPairedRoots → SelectorFreeRoots
  | .inl i => .inl (.inl (side.toNat,i))
  | .inr (_,r) => r

/-- Neither local reader identifies two of its own independent roots. -/
theorem selectorPairedRoot_injective (side : Bool) : Function.Injective (selectorPairedRoot side) := by
  apply Function.LeftInverse.injective (g := selectorPairedLocalRoot side)
  intro a
  rcases a with (a|a)
  · rcases a with (a|a)
    · obtain ⟨p,i⟩ := a
      change selectorPairedLocalRoot side (if p = side.toNat then .inl i else .inr (side,.inl (.inl (p,i)))) = .inl (.inl (p,i))
      by_cases h : p = side.toNat
      · subst p
        rw [ite_eq_left rfl]
        rfl
      · rw [ite_eq_right h]
        rfl
    · rfl
  · rfl

/-- Exactly the aligned even/source and odd/front retained
coordinates are identified across the two histories. -/
theorem selectorPairedRoot_cross_eq (a b : SelectorFreeRoots) :
    selectorPairedRoot false a = selectorPairedRoot true b ↔
      ∃ i : ℕ, a = .inl (.inl (0,i)) ∧ b = .inl (.inl (1,i)) := by
  constructor
  · intro h
    rcases a with (a|a)
    · rcases a with (a|a)
      · obtain ⟨p,i⟩ := a
        rcases b with (b|b)
        · rcases b with (b|b)
          · obtain ⟨q,j⟩ := b
            by_cases hp : p = 0 <;> by_cases hq : q = 1
            · subst p
              subst q
              have he : i = j := Sum.inl.inj h
              exact ⟨i,rfl,by rw [he]⟩
            · simp [selectorPairedRoot,hp,hq] at h
            · simp [selectorPairedRoot,hp,hq] at h
            · simp [selectorPairedRoot,hp,hq] at h
          · by_cases hp : p = 0 <;> simp [selectorPairedRoot,hp] at h
        · by_cases hp : p = 0 <;> simp [selectorPairedRoot,hp] at h
      · rcases b with (b|b)
        · rcases b with (b|b)
          · obtain ⟨q,j⟩ := b
            by_cases hq : q = 1 <;> simp [selectorPairedRoot,hq] at h
          · simp [selectorPairedRoot] at h
        · simp [selectorPairedRoot] at h
    · rcases b with (b|b)
      · rcases b with (b|b)
        · obtain ⟨q,j⟩ := b
          by_cases hq : q = 1 <;> simp [selectorPairedRoot,hq] at h
        · simp [selectorPairedRoot] at h
      · simp [selectorPairedRoot] at h
  · rintro ⟨i,rfl,rfl⟩
    rfl

/-- Complete free history on the shared/private array with a
prescribed entering control and cached trailer letter. -/
def selectorPairedWord {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (side : Bool) (x : SelectorPairedRoots → Fin 2) (n : ℕ) : List (Fin 2 × Fin 2) :=
  causalPairWord (selectorPairedRoot side ∘ selectorFreeLeaderRoot R s side)
    (fun w a => selectorPairedRoot side (selectorFreeTrailerRoot R s side w a)) x n

/-- A local marginal is the ordinary single-clock free reader. -/
theorem selectorPairedWord_marginal {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (side : Bool) (x : SelectorPairedRoots → Fin 2) (n : ℕ) :
    selectorPairedWord R s side x n = causalPairWord (selectorFreeLeaderRoot R s side)
      (selectorFreeTrailerRoot R s side) (x ∘ selectorPairedRoot side) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold selectorPairedWord at ih ⊢
    rw [causalPairWord,causalPairWord,ih]
    rfl

end Agafonov.Algthermo.Heads
