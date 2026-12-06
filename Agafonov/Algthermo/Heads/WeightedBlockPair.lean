module
public import Agafonov.Algthermo.Heads.WeightedReturns
@[expose] public section

/-!
# Equal-length rejoining words at every entrance

A closed class of the erased blind chain (§2.3) with no drift
potential has two different displacement returns of equal length.
Access words and common padding give one block length and one
nonzero displacement difference at every entrance to the class.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

private theorem walkWeight_pad_pair {α Q : Type}
    (step : Q → α → Q) (wt : Q → α → ℝ) (s z : Q)
    (a u v p : List α) (haccess : a.foldl step s = z)
    (hu : u.foldl step z = z) (hv : v.foldl step z = z) :
    ((a++u++p).foldl step s = (a++v++p).foldl step s) ∧
    walkWeight step wt s (a++v++p)-walkWeight step wt s (a++u++p) =
      walkWeight step wt z v-walkWeight step wt z u := by
  constructor
  · simp only [List.foldl_append,haccess,hu,hv]
  · simp only [walkWeight_append,List.foldl_append,haccess,hu,hv]
    ring

/-- One block length and one nonzero displacement difference work
for all starting states in the class. -/
theorem weightedBlockPair_of_no_potential {α Q : Type} [Nonempty α]
    (step : Q → α → Q) (wt : Q → α → ℝ) (C : Finset Q)
    (hC : ClosedLetterClass step C)
    (hbad : ¬ ∃ d : ℝ, ∃ H : Q → ℝ, ∀ q ∈ C, ∀ a, wt q a = d + H (step q a) - H q) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, δ ≠ 0 ∧ ∀ s ∈ C,
      ∃ u v : List α, u.length = L ∧ v.length = L ∧ u.foldl step s = v.foldl step s ∧
        walkWeight step wt s v-walkWeight step wt s u = δ := by
  obtain ⟨z,hz⟩ := hC.1
  obtain ⟨u,v,hL,hlen,hu,hv,hne⟩ := weightedReturns_of_no_potential step wt C hC z hz hbad
  let δ := walkWeight step wt z v-walkWeight step wt z u
  let access (s : Q) : List α :=
    if hs : s ∈ C then Classical.choose (hC.2.2 s hs z hz) else []
  let L := C.sup (fun s => (access s).length)+u.length
  refine ⟨L,by dsimp [L]; omega,δ,sub_ne_zero.mpr hne.symm,?_⟩
  intro s hs
  let p := List.replicate (L - ((access s).length+u.length)) (Classical.choice ‹Nonempty α›)
  have ha : (access s).foldl step s = z := by
    simpa only [access,dite_eq_left hs] using Classical.choose_spec (hC.2.2 s hs z hz)
  have hl : (access s).length+u.length ≤ L :=
    Nat.add_le_add_right (Finset.le_sup (f := fun s => (access s).length) hs) _
  have ⟨hr,hd⟩ := walkWeight_pad_pair step wt s z (access s) u v p ha hu hv
  refine ⟨access s++u++p,access s++v++p,?_,?_,hr,hd⟩
  · simp only [p,List.length_append,List.length_replicate]
    omega
  · simp only [p,List.length_append,List.length_replicate,← hlen]
    omega

end Agafonov.Algthermo.Heads
