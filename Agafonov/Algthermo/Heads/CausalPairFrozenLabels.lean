module
public import Agafonov.Algthermo.Heads.CausalPairCylinders
@[expose] public section

/-!
# Private path masses with a prescribed shared word

Rejoining duration tags in *Selection-based multi-head
Kamae–Weiss* (§3.14) have a fixed shared label word. Once
that word is prescribed, each compatible private path has
the uniform mass of its distinct private coordinate reads.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The prior shared labels in a compatible path contribute
no probability cost under the private root law. -/
theorem causalPairWord_frozen_mass {S I : Type*} [DecidableEq I]
    (leader : List (Fin 2 × Fin 2) → S ⊕ I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → S ⊕ I)
    (w : List (Fin 2 × Fin 2)) (shared : S → Fin 2)
    (hL : ∀ i : Fin w.length, ∀ s, leader (w.take i.val) = .inl s → shared s = w[i.val].1)
    (hT : ∀ i : Fin w.length, ∀ s, trailer (w.take i.val) w[i.val].1 = .inl s → shared s = w[i.val].2)
    (hinj : Function.Injective (causalPairQueries leader trailer w)) :
    let A := causalPairQueries leader trailer w
    let U := (Finset.univ : Finset (Fin w.length ⊕ Fin w.length)).filter (fun i => ∃ j : I, A i = .inr j)
    fairRootLaw I {x | causalPairWord leader trailer (Sum.elim shared x) w.length = w} =
      ((2 : ℝ≥0∞)⁻¹)^U.card := by
  intro A U
  let v (i : Fin w.length ⊕ Fin w.length) := Sum.elim (fun j => w[j.val].1) (fun j => w[j.val].2) i
  have hU (i : U) : ∃ j : I, A i.val = .inr j := (Finset.mem_filter.mp i.property).2
  let addr (i : U) := Classical.choose (hU i)
  have haddr (i : U) : A i.val = .inr (addr i) := Classical.choose_spec (hU i)
  have hI : Function.Injective addr := by
    intro i j h
    apply Subtype.ext
    exact hinj (by change A i.val = A j.val; rw [haddr i,haddr j,h])
  have hshared (i : Fin w.length ⊕ Fin w.length) (s : S) (hs : A i = .inl s) : shared s = v i := by
    cases i with
    | inl i => exact hL i s hs
    | inr i => exact hT i s hs
  have he : {x | causalPairWord leader trailer (Sum.elim shared x) w.length = w} =
      {x | ∀ i : U, x (addr i) = v i.val} := by
    ext x
    rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,causalPairWord_iff]
    have hproj (i : Fin w.length ⊕ Fin w.length)
        (hf : ∀ j : U, x (addr j) = v j.val) : Sum.elim shared x (A i) = v i := by
      cases hi : A i with
      | inl s => simpa only [hi,Sum.elim_inl] using hshared i s hi
      | inr j =>
        have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hi⟩
        let k : U := ⟨i,hiU⟩
        have hk : addr k = j := Sum.inr.inj ((haddr k).symm.trans hi)
        simpa only [hi,Sum.elim_inr,hk] using hf k
    constructor
    · intro h i
      have H (k : Fin w.length ⊕ Fin w.length) : Sum.elim shared x (A k) = v k := by
        cases k with
        | inl j => exact (h j).1
        | inr j => exact (h j).2
      have H' := H i.val
      rwa [haddr i,Sum.elim_inr] at H'
    · exact fun h i => ⟨hproj (.inl i) h,hproj (.inr i) h⟩
  rw [he]
  simpa only [Fintype.card_coe] using fairRoot_injective_mass addr (fun i => v i.val) hI

end
end Agafonov.Algthermo.Heads
