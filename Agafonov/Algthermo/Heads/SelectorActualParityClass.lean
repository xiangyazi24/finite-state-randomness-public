module
public import Agafonov.Algthermo.Heads.SelectorClockMacroBlock
@[expose] public section

/-!
# The common reached absolute-parity class of the physical selector

For the actual source/front coupling in *Selection-based multi-head
Kamae–Weiss* (§3.14.10–12), the two marked entrances both belong
to the class reached from the prescribed access prefix. This is
true for every continuation because its successive free edges
remain in that closed class.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The physical parity-lifted vertex before reading the next leader. -/
noncomputable def selectorActualParityVertex {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) (n : ℕ) :
    (Fin q × Fin 2) × Bool := (selectorFreeState R x n,decide (retained (adaptiveFlag R x) n%2 = 1))

/-- The actual retained parity changes exactly on a retained read. -/
theorem selectorActualParityVertex_succ {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) :
    selectorActualParityVertex R x (n+1) =
      (selectorParityLift (selectorFreeControl R)).step (selectorActualParityVertex R x n) (selectorFreeLabel R x n) := by
  apply Prod.ext
  · exact selectorFreeState_succ R x n
  · change decide (retained (adaptiveFlag R x) (n+1)%2 = 1) =
      if R.accepts (selectorFreeState R x n).1 then !decide (retained (adaptiveFlag R x) n%2 = 1)
      else decide (retained (adaptiveFlag R x) n%2 = 1)
    rw [retained_succ]
    by_cases h : adaptiveFlag R x n
    · have ha : R.accepts (selectorFreeState R x n).1 = true := h
      rw [ite_eq_left h,ha]
      by_cases he : retained (adaptiveFlag R x) n%2 = 1
      · have hf : ¬ (retained (adaptiveFlag R x) n+1)%2 = 1 := by omega
        simp [he,hf]
      · have ht : (retained (adaptiveFlag R x) n+1)%2 = 1 := by omega
        simp [he,ht]
    · have ha : R.accepts (selectorFreeState R x n).1 = false := by
        cases H : R.accepts (selectorFreeState R x n).1
        · rfl
        · exact (h H).elim
      rw [ite_eq_right h,ha]
      simp

/-- Every future physical parity vertex is in the closed lifted
class reached at the prescribed prefix. -/
theorem selectorActualParityVertex_closed {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (x : ℕ → Fin 2) (K : ℕ) (hK : selectorActualParityVertex R x K ∈ D) :
    ∀ n ≥ K, selectorActualParityVertex R x n ∈ D := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simpa only [Nat.add_zero] using hK
  | succ d ih =>
      rw [Nat.add_succ,selectorActualParityVertex_succ]
      exact hD.2.1 _ (ih (Nat.le_add_right _ _)) _

/-- A selected position of prescribed absolute parity in the reached
class is a marked vertex of the corresponding paired clock. -/
noncomputable def selectorActualClockVertex {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (x : ℕ → Fin 2) (n : ℕ) (p : Bool)
    (hD : selectorActualParityVertex R x n ∈ D) (hkeep : adaptiveFlag R x n)
    (hp : retained (adaptiveFlag R x) n%2 = p.toNat) : SelectorMarkedVertex (selectorFreeControl R) D p :=
  ⟨⟨selectorActualParityVertex R x n,hD⟩,by
    change (R.accepts (selectorFreeState R x n).1 && (decide (retained (adaptiveFlag R x) n%2 = 1) == p)) = true
    have ha : R.accepts (selectorFreeState R x n).1 = true := hkeep
    cases p <;> simp_all⟩

end Agafonov.Algthermo.Heads
