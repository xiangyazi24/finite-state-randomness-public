module
public import Agafonov.Algthermo.Heads.MarkedClassPaths
public import Agafonov.Algthermo.Heads.CausalPairCylinders
@[expose] public section

/-!
# Pre-read stopping cylinders of a designated retained clock

In the paired free process of *Selection-based multi-head
Kamae–Weiss* (§3.14.10–12), the prescribed rank boundary is
immediately before a designated retained read. Its history has
consumed exactly the previous common tag letters.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical

/-- At the next marked pre-read vertex exactly `k` tags have been
consumed by the physical history. -/
def markedClockStop {A Q B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (tag : A → B) (s : Q) (k : ℕ) (w : List A) : Prop :=
  mark (w.foldl step s) = true ∧ (markedTagWord step mark tag s w).length = k

/-- No two distinct prefix-comparable marked pre-read histories stop
at the same designated rank. -/
theorem markedClockStop_prefix_free {A Q B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (tag : A → B) (s : Q) (k : ℕ) (u v w : List A)
    (hu : markedClockStop step mark tag s k u) (hv : markedClockStop step mark tag s k v)
    (happend : v = u++w) : u = v := by
  subst v
  cases w with
  | nil => simp
  | cons a w =>
      have h := hv.2
      rw [markedTagWord_append,List.length_append,hu.2,markedTagWord,ite_eq_left hu.1,List.length_cons] at h
      omega

/-- Every tag already consumed by a physical word has a pre-read
cut strictly before that word's endpoint. -/
theorem markedClockStop_take_exists {A Q B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (tag : A → B) (s : Q) (w : List A) (k : ℕ)
    (hk : k < (markedTagWord step mark tag s w).length) :
    ∃ n < w.length, markedClockStop step mark tag s k (w.take n) := by
  induction w generalizing s k with
  | nil => simp [markedTagWord] at hk
  | cons a w ih =>
      cases hm : mark s
      · have h : k < (markedTagWord step mark tag (step s a) w).length := by
          simpa only [markedTagWord,hm,Bool.false_eq_true,ite_false] using hk
        obtain ⟨i,hi,hstop⟩ := ih (step s a) k h
        refine ⟨i+1,by simp only [List.length_cons]; omega,?_⟩
        simpa only [markedClockStop,List.take_succ_cons,List.foldl_cons,markedTagWord,hm,
          Bool.false_eq_true,ite_false] using hstop
      · cases k with
        | zero => exact ⟨0,by simp,⟨hm,rfl⟩⟩
        | succ k =>
            have h : k < (markedTagWord step mark tag (step s a) w).length := by
              simp only [markedTagWord,hm,ite_true,List.length_cons] at hk
              omega
            obtain ⟨i,hi,hstop⟩ := ih (step s a) k h
            refine ⟨i+1,by simp only [List.length_cons]; omega,?_⟩
            refine ⟨hstop.1,?_⟩
            simp only [List.take_succ_cons,markedTagWord,hm,ite_true,List.length_cons,hstop.2]

/-- A common-rank prefix cut subtracts its consumed tag count
from the remaining physical path's designated boundary. -/
theorem markedClockStop_suffix {A Q B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (tag : A → B) (s : Q) (k r : ℕ) (u v : List A)
    (hu : markedClockStop step mark tag s k u) (hv : markedClockStop step mark tag s (k+r) (u++v)) :
    markedClockStop step mark tag (u.foldl step s) r v := by
  refine ⟨?_,?_⟩
  · have H := hv.1
    rwa [List.foldl_append] at H
  · have H := hv.2
    rw [markedTagWord_append,List.length_append,hu.2] at H
    omega

/-- Prescribed stopped cylinders for any prefix-free stopping rule
are pairwise disjoint in the paired-read experiment. -/
theorem causalPairStopped_disjoint {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (stop : List (Fin 2 × Fin 2) → Prop)
    (hstop : ∀ u v w, stop u → stop v → v = u++w → u = v) :
    Pairwise (fun u v : {w // stop w} => Disjoint
      {z : I → Fin 2 | causalPairWord leader trailer z u.val.length = u.val}
      {z : I → Fin 2 | causalPairWord leader trailer z v.val.length = v.val}) := by
  intro u v hne
  apply Set.disjoint_left.mpr
  intro z hu hv
  have H (u v : {w // stop w}) (h : u.val.length ≤ v.val.length)
      (hu : causalPairWord leader trailer z u.val.length = u.val)
      (hv : causalPairWord leader trailer z v.val.length = v.val) : u = v := by
    have he := causalPairWord_take leader trailer z v.val.length u.val.length h
    rw [hv,hu] at he
    apply Subtype.ext
    exact hstop u.val v.val (v.val.drop u.val.length) u.property v.property
      (by calc
        v.val = v.val.take u.val.length ++ v.val.drop u.val.length := (List.take_append_drop _ _).symm
        _ = _ := by rw [he])
  by_cases h : u.val.length ≤ v.val.length
  · exact hne (H u v h hu hv)
  · exact hne (H v u (le_of_not_ge h) hv hu).symm

/-- In the shared paired experiment, simultaneous cuts at deterministic
ranks give disjoint joint history cylinders, even though their physical
lengths may vary independently. -/
theorem causalPairJointStopped_disjoint {I : Type*} (L₀ L₁ : List (Fin 2 × Fin 2) → I)
    (T₀ T₁ : List (Fin 2 × Fin 2) → Fin 2 → I)
    (P₀ P₁ : List (Fin 2 × Fin 2) → Prop)
    (h₀ : ∀ u v w, P₀ u → P₀ v → v = u++w → u = v)
    (h₁ : ∀ u v w, P₁ u → P₁ v → v = u++w → u = v) :
    Pairwise (fun u v : {w // P₀ w} × {w // P₁ w} => Disjoint
      {z : I → Fin 2 | causalPairWord L₀ T₀ z u.1.val.length = u.1.val ∧ causalPairWord L₁ T₁ z u.2.val.length = u.2.val}
      {z : I → Fin 2 | causalPairWord L₀ T₀ z v.1.val.length = v.1.val ∧ causalPairWord L₁ T₁ z v.2.val.length = v.2.val}) := by
  intro u v hne
  apply Set.disjoint_left.mpr
  intro z hu hv
  apply hne
  apply Prod.ext
  · by_contra h
    have hd := causalPairStopped_disjoint L₀ T₀ P₀ h₀ h
    exact Set.disjoint_left.mp hd hu.1 hv.1
  · by_contra h
    have hd := causalPairStopped_disjoint L₁ T₁ P₁ h₁ h
    exact Set.disjoint_left.mp hd hu.2 hv.2

end Agafonov.Algthermo.Heads
