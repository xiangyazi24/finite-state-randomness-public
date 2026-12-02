import Agafonov.Holzer.ComplexityTheorems
import Agafonov.Holzer.GapPolyReduction
import Agafonov.Holzer.UniformToNonuniform

/-!
# Holzer, Corollary 16: `L/poly = NL/poly` and the one-way class

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Corollary 16.
The three parts are the equivalence of the collapse of the nonuniform
logarithmic-space classes with the inclusion of `NuNFA(1)` in the union
of the `NuDFA(k)`, its consequence for the uniform one-way classes, and
the converse under the membership of the accessibility language in the
uniform class (Lemma 7), which is a hypothesis here.
-/

namespace Agafonov.Holzer

/-- Deterministic polynomial-size programs are nondeterministic ones. -/
theorem holzerPolySize_det_subset :
    HolzerPolySizeBPClass true ⊆ HolzerPolySizeBPClass false := by
  rintro L ⟨B, C, e, h, hL⟩
  exact ⟨B, C, e, fun n => ⟨(h n).1, (h n).2.1, fun hd => absurd hd (by decide)⟩, hL⟩

/-- A nondeterministic nonuniform language that is in the union of the
deterministic nonuniform classes collapses the polynomial-size classes
once the accessibility language is in that union. -/
theorem holzerPolySize_collapse_of_gap
    (hg : HolzerGapLanguage false ∈
      {L : Set (List Bool) | ∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuClass Bool k true false}) :
    HolzerPolySizeBPClass true = HolzerPolySizeBPClass false := by
  apply Set.Subset.antisymm holzerPolySize_det_subset
  intro L hL
  obtain ⟨k, hk, hgk⟩ := hg
  rw [HolzerLemmaTwelveStatement_holds k hk true] at hgk
  obtain ⟨k', hk', hL'⟩ := HolzerGapPolyReductionStatement_holds k true hgk L hL
  exact (HolzerTheoremThirteenStatement_holds true L).2
    ⟨k', hk', by rw [HolzerLemmaTwelveStatement_holds k' hk' true]; exact hL'⟩

/-- Nondeterministic nonuniform languages with `k` heads lie in the
polynomial-size nondeterministic class. -/
theorem holzerNuClass_subset_polySize (k : ℕ) (hk : 0 < k) :
    HolzerNuClass Bool k false false ⊆ HolzerPolySizeBPClass false := by
  intro L hL
  rw [HolzerLemmaTwelveStatement_holds k hk false] at hL
  exact HolzerLayeredToDagStatement_holds k false hL

/-- Holzer, Corollary 16. -/
theorem HolzerCorollarySixteenStatement_holds : HolzerCorollarySixteenStatement := by
  unfold HolzerCorollarySixteenStatement
  intro uNu
  have hcol : HolzerPolySizeBPClass true = HolzerPolySizeBPClass false →
      HolzerPolySizeBPClass false ⊆ uNu := by
    intro h L hL
    rw [← h] at hL
    exact (HolzerTheoremThirteenStatement_holds true L).1 hL
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h L hL
    exact hcol h (holzerNuClass_subset_polySize 1 Nat.one_pos hL)
  · intro hsub
    apply holzerPolySize_collapse_of_gap
    exact hsub (HolzerLemmaFourteenStatement_holds false)
  · intro h L hL
    have hn := HolzerUniformToNonuniformStatement_holds 2 false true hL
    have hn' : L ∈ HolzerNuClass Bool 2 false false := by
      obtain ⟨hf, hne, hk, q, M, hd, _, hM⟩ := hn
      exact ⟨hf, hne, hk, q, M, hd, fun hh => absurd hh (by decide), hM⟩
    exact hcol h (holzerNuClass_subset_polySize 2 (by omega) hn')
  · intro hgap hsub
    apply holzerPolySize_collapse_of_gap
    exact hsub hgap

end Agafonov.Holzer

#print axioms Agafonov.Holzer.HolzerCorollarySixteenStatement_holds
