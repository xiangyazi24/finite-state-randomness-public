module
public import Agafonov.Algthermo.Heads.FiniteClassPhysicalAtoms
public import Agafonov.Algthermo.Heads.SelectorRankLaw
@[expose] public section

/-!
# Selected-rank atoms at physical input times

In the unbalanced cycle case of *Selection-based multi-head
Kamae–Weiss* (§3.9.3), the keep indicator on selector edges has
no drift potential. A specified selected rank at a specified
physical time implies an atom of its additive count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal

private theorem selectorWeight_of_potential {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (d : ℝ) (V : Fin q → ℝ)
    (hV : ∀ s ∈ C, ∀ b, ((S.keep s).toNat : ℝ) = d+V (S.step s b)-V s)
    (s : Fin q) (hs : s ∈ C) (w : List (Fin 2)) :
    ((S.select s w).length : ℝ) = d*w.length+V (S.run s w)-V s := by
  induction w generalizing s with
  | nil => simp [Selector.select,Selector.run]
  | cons b w ih =>
    have H := ih (S.step s b) (hC.2.1 s hs b)
    have he : ((S.select s (b::w)).length : ℝ) =
        ((S.keep s).toNat : ℝ)+((S.select (S.step s b) w).length : ℝ) := by
      cases hk : S.keep s <;> simp [Selector.select,hk,add_comm]
    rw [he,hV s hs b,H]
    simp only [List.length_cons,Nat.cast_succ,Selector.run]
    ring

private theorem selectorCount_no_potential {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ)) :
    ¬ ∃ d : ℝ, ∃ V : Fin q → ℝ,
      ∀ s ∈ C, ∀ b : Fin 2, (((S.keep s).toNat : ℤ) : ℝ) = d+V (S.step s b)-V s := by
  rintro ⟨d,V,hV⟩
  simp only [Int.cast_natCast] at hV
  have hc (s : Fin q) (hs : s ∈ C) (w : List (Fin 2)) (hr : S.run s w = s) :
      ((S.select s w).length : ℝ) = d*(w.length : ℝ) := by
    simpa only [hr,add_sub_cancel_right] using selectorWeight_of_potential S C hC d V hV s hs w
  obtain ⟨u,_,hr,hpos⟩ := selectorClass_positiveReturn S C hC z hz hk
  have hprod : 0 < d*(u.length : ℝ) := by
    rw [← hc z hz u hr]
    exact Nat.cast_pos.mpr hpos
  have hd : 0 < d := pos_of_mul_pos_left hprod (Nat.cast_nonneg _)
  exact hbad ⟨d,hd,fun s hs w _ hr => hc s hs w hr⟩

private theorem selectorCount_eq_pathWeight {q : ℕ} (S : Selector (Fin 2) (Fin q))
    {C : Finset (Fin q)} (hC : ClosedLetterClass S.step C) (s : C) (w : List (Fin 2)) :
    rejoiningPathWeight (finiteClassStep S.step hC) (fun s _ => ((S.keep s.val).toNat : ℤ))
        (fun _ => 0) s w = ((S.select s.val w).length : ℤ) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [rejoiningPathWeight,ih]
    cases hk : S.keep s.val <;>
      simp [finiteClassStep,Selector.select,hk,add_comm]

/-- The input time of any retained rank has point masses bounded
uniformly in the entering state by an inverse square root of the
rank. -/
theorem selectorRankTime_atom {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ C, ∀ k m : ℕ,
      fairRootLaw ℕ {x | selectorRankStop S s k (prefixList x m)} ≤
        ENNReal.ofReal (B/Real.sqrt ((k : ℝ)+1)) := by
  obtain ⟨B,hB,hA⟩ := finiteClassPhysical_atom_of_no_potential S.step
    (fun s _ => ((S.keep s).toNat : ℤ)) C hC (selectorCount_no_potential S C hC z hz hk hbad)
  refine ⟨B,hB,?_⟩
  intro s hs k m
  by_cases hkm : k ≤ m
  · calc
      _ ≤ fairRootLaw ℕ {x | rejoiningPathWeight (finiteClassStep S.step hC)
          (fun s _ => ((S.keep s.val).toNat : ℤ)) (fun _ => 0) ⟨s,hs⟩ (prefixList x m) = (k : ℤ)} :=
        measure_mono (fun x hx => by
          change selectorRankStop S s k (prefixList x m) at hx
          simpa only [Set.mem_ofPred_eq,selectorCount_eq_pathWeight,Int.ofNat_inj] using hx.1)
      _ ≤ ENNReal.ofReal (B/Real.sqrt ((m : ℝ)+1)) := hA ⟨s,hs⟩ m k
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hB.le
        (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hkm 1)))
  · have he : {x | selectorRankStop S s k (prefixList x m)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hm := S.select_length_le s (prefixList x m)
      rw [hx.1,prefix_length] at hm
      exact hkm hm
    simp [he]

end Agafonov.Algthermo.Heads
