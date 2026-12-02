import Agafonov.MultiheadLanguage.Theorem12Plan
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Autonomous marker-phase orbits

Ďuriš, Královič and Pardubská, Tight hierarchy of data-independent
multi-head automata, JCSS 114 (2020), Theorem 12, finite orbit
decomposition used in the corrected Lemma 15.

On the frozen unary marker vector, choose a legal enabled action
or the stationary padding action if none exists. An autonomous
orbit of q states repeats within q+1 visits. The associated prefix
displacements are periodic up to addition of the displacement of
one period. No positive velocity or nonempty transient is assumed.
-/

namespace Agafonov.MultiheadLanguage

variable {α : Type} {h q : ℕ}

/-- Displacement is nondecreasing even for an arbitrary autonomous
table, since each movement is zero or one. -/
theorem twelveOrbitDisplacement_mono (F : Fin q → Action q h)
    (s : Fin q) (i : Fin h) :
    Monotone (fun t => twelveOrbitDisplacement F s t i) := by
  apply monotone_nat_of_le_succ
  intro t
  change twelveOrbitDisplacement F s t i ≤
    twelveOrbitDisplacement F s t i + ((F (twelveOrbitState F s t)).2 i).toNat
  exact Nat.le_add_right _ _

/-- Equality of the states at two times propagates to all common
offsets, with a constant difference in displacement. -/
theorem twelveOrbit_cycle_shift (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) (he : twelveOrbitState F s (u + p) = twelveOrbitState F s u)
    (r : ℕ) :
    twelveOrbitState F s (u + p + r) = twelveOrbitState F s (u + r) ∧
    ∀ i, twelveOrbitDisplacement F s (u + p + r) i =
      twelveOrbitDisplacement F s (u + r) i +
        (twelveOrbitDisplacement F s (u + p) i - twelveOrbitDisplacement F s u i) := by
  induction r with
  | zero =>
      constructor
      · exact he
      · intro i
        change twelveOrbitDisplacement F s (u + p) i =
          twelveOrbitDisplacement F s u i +
            (twelveOrbitDisplacement F s (u + p) i - twelveOrbitDisplacement F s u i)
        have hm : twelveOrbitDisplacement F s u i ≤
            twelveOrbitDisplacement F s (u + p) i :=
          twelveOrbitDisplacement_mono F s i (Nat.le_add_right _ _)
        omega
  | succ r ih =>
      constructor
      · change (F (twelveOrbitState F s (u + p + r))).1 =
          (F (twelveOrbitState F s (u + r))).1
        rw [ih.1]
      · intro i
        change twelveOrbitDisplacement F s (u + p + r) i +
              ((F (twelveOrbitState F s (u + p + r))).2 i).toNat =
            (twelveOrbitDisplacement F s (u + r) i +
              ((F (twelveOrbitState F s (u + r))).2 i).toNat) +
              (twelveOrbitDisplacement F s (u + p) i - twelveOrbitDisplacement F s u i)
        rw [ih.1, ih.2 i]
        omega

/-- Iterating the cycle shift gives the precise displacement
identity for any number of periods and any residual offset. -/
private theorem twelve_periodic_of_cycle (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) (hp : 0 < p) (hub : u + p ≤ q)
    (he : twelveOrbitState F s (u + p) = twelveOrbitState F s u) :
    TwelveOrbitPeriodic F s u p := by
  refine ⟨hp, hub, ?_⟩
  intro z
  induction z with
  | zero =>
      intro r _
      simp
  | succ z ih =>
      intro r hr
      have hx := ih r hr
      have hy := twelveOrbit_cycle_shift F s u p he (p * z + r)
      have hidx : u + p * (z + 1) + r = u + p + (p * z + r) := by
        rw [Nat.mul_succ]
        omega
      have hidx' : u + (p * z + r) = u + p * z + r := by omega
      rw [hidx'] at hy
      rw [hidx]
      constructor
      · exact hy.1.trans hx.1
      · intro i
        rw [hy.2 i, hx.2 i, Nat.succ_mul]
        omega

/-- The orbit from any finite state has a transient and a positive
period whose sum is at most the state count. -/
theorem twelveOrbit_exists_period (F : Fin q → Action q h) (s : Fin q) :
    ∃ u p, TwelveOrbitPeriodic F s u p := by
  classical
  let f : Fin (q + 1) → Fin q := fun i => twelveOrbitState F s i.val
  have hn : ¬ Function.Injective f :=
    Fintype.not_injective_of_card_lt f (by simp)
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
  have heq : twelveOrbitState F s i.val = twelveOrbitState F s j.val := he
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : i.val < j.val := hij
    have hsum : i.val + (j.val - i.val) = j.val := by omega
    refine ⟨i.val, j.val - i.val, twelve_periodic_of_cycle F s _ _
      (by omega) ?_ ?_⟩
    · rw [hsum]
      exact Nat.le_of_lt_succ j.isLt
    · rw [hsum]
      exact heq.symm
  · have hlt : j.val < i.val := hji
    have hsum : j.val + (i.val - j.val) = i.val := by omega
    refine ⟨j.val, i.val - j.val, twelve_periodic_of_cycle F s _ _
      (by omega) ?_ ?_⟩
    · rw [hsum]
      exact Nat.le_of_lt_succ i.isLt
    · rw [hsum]
      exact heq

/-- Theorem 12, corrected Lemma 15: a frozen finite table can use
a legal transition where one exists, and identity with zero movement
otherwise. Its autonomous orbit has the required periodic formula. -/
theorem twelveOrbitStatement_holds : twelveOrbitStatement := by
  classical
  intro α h q A a right _hA
  let F : Fin q → Action q h := fun s =>
    if he : ∃ z, TwelveFrozenEnabled A a right s z then
      Classical.choose he
    else (s, fun _ => false)
  refine ⟨F, ?_, fun s => twelveOrbit_exists_period F s⟩
  intro s
  by_cases he : ∃ z, TwelveFrozenEnabled A a right s z
  · left
    have hf : F s = Classical.choose he := by
      simp only [F, dif_pos he]
    rw [hf]
    exact Classical.choose_spec he
  · right
    refine ⟨fun z hz => he ⟨z, hz⟩, ?_⟩
    simp only [F, dif_neg he]

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveOrbitDisplacement_mono
#print axioms Agafonov.MultiheadLanguage.twelveOrbit_cycle_shift
#print axioms Agafonov.MultiheadLanguage.twelveOrbit_exists_period
#print axioms Agafonov.MultiheadLanguage.twelveOrbitStatement_holds
