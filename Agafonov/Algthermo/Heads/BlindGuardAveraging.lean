module
public import Agafonov.Algthermo.Heads.BlindFlankLaw
public import Agafonov.Algthermo.Heads.BlindSourceAverage
@[expose] public section

/-!
# Fair copied target likelihood under four-flank qualification

The fixed-word replay in the restricted blind separator (§2.3)
has spaced source centers and a mask fixed by the behavioral
entrance and target word. The four-flank qualification misses
every center, so the target likelihood preserves all tests of
the outside source and, in particular, the raw qualification count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- Extend the source corridor by a default letter beyond its
finite right endpoint. -/
def blindFiniteSource {L : ℕ} (x : Fin L → Fin 2) (i : ℕ) : Fin 2 :=
  if h : i < L then x ⟨i,h⟩ else 0

/-- Four-flank qualification in a finite source corridor. -/
def blindFiniteQualified {L : ℕ} (x : Fin L → Fin 2) (c : Fin L) : Prop :=
  blindFlankQualified (blindFiniteSource x) c.val

/-- Every guarded source center is absent from the flank tests
at every guarded center in the ordered, spaced list. -/
theorem blindFiniteQualified_flip {L : ℕ} {J : Type*} (T : Finset J) (c : J → Fin L)
    (hmin : ∀ i ∈ T, 2 ≤ (c i).val) (hmax : ∀ i ∈ T, (c i).val+2 < L)
    (hspace : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (c i).val+5 ≤ (c j).val ∨ (c j).val+5 ≤ (c i).val)
    (i : J) (hi : i ∈ T) (j : J) (hj : j ∈ T) (x : Fin L → Fin 2) :
    blindFiniteQualified (blindSourceFlip (c j) x) (c i) ↔ blindFiniteQualified x (c i) := by
  let v := (c i).val
  have hlo := hmin i hi
  have hup := hmax i hi
  have he (p : ℕ) (hp : v-2 ≤ p ∧ p ≤ v+2) (hn : p ≠ v) :
      blindFiniteSource (blindSourceFlip (c j) x) p = blindFiniteSource x p := by
    have hL : p < L := hp.2.trans_lt hup
    have hne : (⟨p,hL⟩ : Fin L) ≠ c j := by
      intro hh
      have HE := congrArg Fin.val hh
      by_cases hij : i = j
      · subst j
        exact hn HE
      · have H := hspace i hi j hj hij
        change p = (c j).val at HE
        change (c i).val-2 ≤ p ∧ p ≤ (c i).val+2 at hp
        change 2 ≤ (c i).val at hlo
        omega
    simp only [blindFiniteSource,dite_eq_left hL,blindSourceFlip,ite_eq_right hne]
  unfold blindFiniteQualified
  rw [blindFlankQualified_iff _ _ hlo,blindFlankQualified_iff _ _ hlo]
  change (blindFiniteSource (blindSourceFlip (c j) x) (v-2) = 0 ∧
    blindFiniteSource (blindSourceFlip (c j) x) (v-1) = 1 ∧
    blindFiniteSource (blindSourceFlip (c j) x) (v+1) = 1 ∧
    blindFiniteSource (blindSourceFlip (c j) x) (v+2) = 0) ↔ _
  rw [he (v-2) (by omega) (by omega),he (v-1) (by omega) (by omega),
    he (v+1) (by omega) (by omega),he (v+2) (by omega) (by omega)]

/-- With a fixed target and behavioral mask, averaging the
copied likelihood leaves the original source mass of any test
that survives the center flips. -/
theorem blindGuard_average_likelihood {L : ℕ} {J : Type*} (T : Finset J) (c : J → Fin L)
    (hmin : ∀ i ∈ T, 2 ≤ (c i).val) (hmax : ∀ i ∈ T, (c i).val+2 < L)
    (hspace : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (c i).val+5 ≤ (c j).val ∨ (c j).val+5 ≤ (c i).val)
    (target : J → Fin 2) (gate : J → Prop) (η : ℝ) (base : (Fin L → Fin 2) → ℝ)
    (hb : ∀ j ∈ T, ∀ x, base (blindSourceFlip (c j) x) = base x) :
    (∑ x : Fin L → Fin 2, base x*∏ i ∈ T,
      (1+(if gate i ∧ blindFiniteQualified x (c i) then η*kernelLetterSign (target i) else 0)*
        kernelLetterSign (x (c i)))) = ∑ x : Fin L → Fin 2, base x := by
  have hc : Set.InjOn c T := by
    intro i hi j hj h
    by_contra hne
    have H := hspace i hi j hj hne
    rw [h] at H
    omega
  refine blindSource_average_likelihood T c hc base
    (fun i x => if gate i ∧ blindFiniteQualified x (c i) then η*kernelLetterSign (target i) else 0) hb ?_
  intro i hi j hj x
  exact if_congr (and_congr Iff.rfl (blindFiniteQualified_flip T c hmin hmax hspace i hi j hj x)) rfl rfl

/-- The raw count of guarded flank qualifications is unchanged
under every designated source-center flip. -/
theorem blindGuard_count_flip {L : ℕ} {J : Type*} (T : Finset J) (c : J → Fin L)
    (hmin : ∀ i ∈ T, 2 ≤ (c i).val) (hmax : ∀ i ∈ T, (c i).val+2 < L)
    (hspace : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (c i).val+5 ≤ (c j).val ∨ (c j).val+5 ≤ (c i).val)
    (j : J) (hj : j ∈ T) (x : Fin L → Fin 2) :
    (T.filter (fun i => blindFiniteQualified (blindSourceFlip (c j) x) (c i))).card =
      (T.filter (fun i => blindFiniteQualified x (c i))).card := by
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  exact and_congr_right (fun hi => blindFiniteQualified_flip T c hmin hmax hspace i hi j hj x)

end
end Agafonov.Algthermo.Heads
