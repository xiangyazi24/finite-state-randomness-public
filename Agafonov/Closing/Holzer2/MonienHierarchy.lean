module
public import Agafonov.Closing.Holzer2.PaddingCompression
public import Agafonov.Closing.Holzer2.TwoHeadPadding
public import Agafonov.Closing.Holzer2.Unpadding
public import Agafonov.Closing.Holzer2.UnaryNfaDiagonalProgram
public import Agafonov.Holzer.TrajectoryComparisons
@[expose] public section

/-!
# The nondeterministic unary head hierarchy

Monien, *Two-way multihead automata over a one-letter alphabet*, Theorem 1,
and Holzer (2002), Theorem 17. The padding and unpadding simulations
use their exact head counts. Inductive counting recognizes the
nondeterministic nonacceptance diagonal with a finite number of heads.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

abbrev UnaryNfa (k : ℕ) := HolzerUniformClass (Fin 1) k false false

private def SupportedUnaryNfa : Set (Set (List (Fin 1))) :=
  {L | (∃ k, L ∈ UnaryNfa k) ∧ ∀ w ∈ L, ∃ r, w.length = 2 ^ r}

/-- Recognizing the unary nonacceptance diagonal with finitely many
heads suffices for the exact hierarchy (Monien, Theorem 1). -/
theorem monien_hierarchy_of_diagonal
    (hdiag : ∀ k, 0 < k → ∃ j, unaryNfaDiagonal k ∈ UnaryNfa j)
    (α : Type) [Finite α] [Nonempty α] (k : ℕ) (hk : 0 < k) :
    HolzerProperInclusion (HolzerUniformClass α k false false)
      (HolzerUniformClass α (k + 1) false false) := by
  refine holzerNondeterministicHierarchy_of_padding SupportedUnaryNfa ?_ ?_ ?_ ?_ α k hk
  · intro j hj
    refine ⟨unaryNfaDiagonal j, ⟨hdiag j hj, ?_⟩, unaryNfaDiagonal_not_mem j⟩
    rintro _ ⟨r, hr, _⟩
    exact ⟨r, hr⟩
  · intro L hL b₀
    exact monien_pad_three hL.1 b₀
  · intro L hL b j hb hj h
    exact monien_unpad hL.2 b j hb hj h
  · intro L _ b j hj hb h
    exact monien_compress (by omega) hb h

/-- Both binary hierarchies follow once the unary nonacceptance
diagonal is recognized with a finite number of heads (Holzer, Theorem 17). -/
theorem holzerTheoremSeventeen_of_diagonal
    (hdiag : ∀ k, 0 < k → ∃ j, unaryNfaDiagonal k ∈ UnaryNfa j) :
    HolzerTheoremSeventeenStatement := by
  intro k hk det
  cases det
  · exact monien_hierarchy_of_diagonal hdiag Bool k hk
  · exact holzerDeterministicTheoremSeventeen_holds Bool inferInstance inferInstance k hk


end Agafonov.Closing.Holzer2

namespace Agafonov.Holzer

open Agafonov.Closing.Holzer2

/-- Each additional two-way nondeterministic head strictly increases
recognition power, already on unary words (Monien, Theorem 1). -/
theorem holzerNondeterministicHierarchy (α : Type) [Finite α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) :
    HolzerProperInclusion (HolzerUniformClass α k false false)
      (HolzerUniformClass α (k + 1) false false) :=
  monien_hierarchy_of_diagonal (fun j _ => unaryNfaDiagonal_mem_some j) α k hk

/-- Theorem 17 holds at both binary determinism flags (Holzer, 2002). -/
theorem HolzerTheoremSeventeen_holds : HolzerTheoremSeventeenStatement :=
  holzerTheoremSeventeen_of_diagonal (fun j _ => unaryNfaDiagonal_mem_some j)


end Agafonov.Holzer
