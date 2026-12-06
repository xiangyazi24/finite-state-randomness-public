module
public import Agafonov.Holzer.HeadSpaceAcceptance
public import Agafonov.Holzer.HeadsToLogspace
@[expose] public section

/-!
# From structured head programs to Hartmanis' theorem

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Theorem 6.

The compiler and its blocked-return acceptance theorem turn the
structured simulation into one uniform two-way head machine. The
two logarithmic-space classes supply the required positive space
coefficient and, in the deterministic case, table determinism.
The already proved heads-to-logspace direction is then conjoined
with this reverse direction.
-/

namespace Agafonov.Holzer

/-- Theorem 6: compile the finite structured simulation, preserving
both its accepted language and syntactic determinism. The compilation
and blocked-return correspondence are explicit premises. -/
theorem headLogspaceSupplier_of_compile :
    HeadSpaceProgramStatement → HeadCompileStatement →
    HeadCompiledAcceptStatement → HeadLogspaceSupplier := by
  intro hSpace hCompile hAccept M c hc hspace
  obtain ⟨k,hk,P,hdet,hP⟩ := hSpace M c hc hspace
  obtain ⟨C,hC⟩ := hCompile k Bool P
  refine ⟨k,C.states,hk,headAcceptMachine C,?_,?_⟩
  · intro hM
    exact hC.2.2.1 (hdet hM)
  · intro w
    exact (hAccept k P C hC w).trans (hP w)

/-- Theorem 6: a machine-level head supplier yields the two class
inclusions, with precisely the frozen two-way determinism flags. The
source decider's all-branch time bound is not needed for this direction;
its language equality and space bound are sufficient. -/
theorem holzerLogspaceToHeads_of_supplier :
    HeadLogspaceSupplier → HolzerLogspaceToHeadsStatement := by
  intro hSupplier
  constructor
  · intro A hA
    obtain ⟨c,hc,M,hdet,hdec,hspace⟩ := hA
    obtain ⟨k,q,hk,H,hH,hacc⟩ := hSupplier M c hc hspace
    refine ⟨k,hk,?_⟩
    change Finite Bool ∧ Nonempty Bool ∧ 0 < k ∧
      ∃ q' : ℕ, ∃ H' : HolzerMachine Bool k q',
        (true = true → HolzerDeterministic H'.instruction) ∧
        (false = true → HolzerOneWay H'.instruction) ∧
        HolzerUniformLanguage H' = A
    refine ⟨inferInstance,inferInstance,hk,q,H,fun _ => hH hdet,?_,?_⟩
    · intro h
      cases h
    · apply Set.ext
      intro w
      change HolzerUniformAccepts H w ↔ w ∈ A
      exact (hacc w).trans (hdec w).2
  · intro A hA
    obtain ⟨c,hc,M,hdec,hspace⟩ := hA
    obtain ⟨k,q,hk,H,_hH,hacc⟩ := hSupplier M c hc hspace
    refine ⟨k,hk,?_⟩
    change Finite Bool ∧ Nonempty Bool ∧ 0 < k ∧
      ∃ q' : ℕ, ∃ H' : HolzerMachine Bool k q',
        (false = true → HolzerDeterministic H'.instruction) ∧
        (false = true → HolzerOneWay H'.instruction) ∧
        HolzerUniformLanguage H' = A
    refine ⟨inferInstance,inferInstance,hk,q,H,?_,?_,?_⟩
    · intro h
      cases h
    · intro h
      cases h
    · apply Set.ext
      intro w
      change HolzerUniformAccepts H w ↔ w ∈ A
      exact (hacc w).trans (hdec w).2

/-- Theorem 6 is exactly the conjunction of the two frozen directions. -/
theorem holzerTheoremSix_of_halves :
    HolzerHeadsToLogspaceStatement → HolzerLogspaceToHeadsStatement →
    HolzerTheoremSixStatement :=
  fun hForward hReverse => ⟨hForward,hReverse⟩

/-- Holzer, Theorem 6 (Hartmanis), conditional only on the six remaining
operation and compilation contracts. The forward direction is imported
as a proved theorem, not assumed as a seventh supplier. -/
theorem holzerTheoremSix_of_ops
    (hRound : HeadRoundStatement)
    (hAlphabet : HeadAlphabetStatement)
    (hLayout : HeadLayoutStatement)
    (hRepresent : HeadRepresentableStatement)
    (hCompile : HeadCompileStatement)
    (hAccept : HeadCompiledAcceptStatement) : HolzerTheoremSixStatement :=
  holzerTheoremSix_of_halves holzerHeadsToLogspace_holds
    (holzerLogspaceToHeads_of_supplier
      (headLogspaceSupplier_of_compile
        (headSpaceProgram_of_round hRound hAlphabet hLayout hRepresent)
        hCompile hAccept))

end Agafonov.Holzer
