import Agafonov.Holzer.GapProgram

/-!
# The program family for the accessibility languages

Holzer, Multi-head finite automata: data-independent versus
data-dependent computations, TCS 286 (2002), 97–116, Lemma 14.

Squares of positive side length use the linear-width program of
`GapProgram`; every other input length uses a rejecting program.
-/

namespace Agafonov.Holzer

open Relation

noncomputable section

private def gapReject (n : ℕ) : HolzerLayeredProgram n :=
  ⟨1, 0, 0, ∅, fun t _ => Fin.elim0 t⟩

private theorem gapReject_accepts {n : ℕ} (x : Fin n → Bool) :
    ¬ HolzerBPAccepts (gapReject n) x := by
  rw [HolzerBPAccepts_zero (gapReject n) x rfl]
  exact Finset.notMem_empty _

private def gapFamily (det : Bool) (n : ℕ) : HolzerLayeredProgram n :=
  if h : 0 < Nat.sqrt n ∧ n = Nat.sqrt n * Nat.sqrt n then
    gapSquareProgram det h.2 h.1 else gapReject n

private theorem gapFamily_bounds (det : Bool) (n : ℕ) :
    (gapFamily det n).width ≤ 3 * (n + 2) ^ 1 ∧
      (gapFamily det n).depth ≤ 4 * (n + 1) ^ 2 ∧
      (det = true → HolzerBPDeterministic (gapFamily det n)) := by
  unfold gapFamily
  split
  · rename_i h
    refine ⟨gapSquare_width det h.2 h.1, gapSquare_depth det h.2 h.1, ?_⟩
    intro hd
    subst det
    exact gapSquare_det h.2 h.1
  · refine ⟨?_, ?_, ?_⟩
    · change 1 ≤ 3 * (n + 2) ^ 1
      rw [pow_one]
      omega
    · exact Nat.zero_le _
    · intro _ t _
      exact Fin.elim0 t

private theorem gapLanguage_square (det : Bool) (w : List Bool) {m : ℕ}
    (hm : 0 < m) (h : w.length = m * m) :
    w ∈ HolzerGapLanguage det ↔
      (det = true → gapFunctional (gapBitEdge h (HolzerBPInput w))) ∧
      ReflTransGen (gapBitEdge h (HolzerBPInput w)) (gapOrigin hm) (gapTarget hm) := by
  constructor
  · rintro ⟨a, _, ha, hd, hr⟩
    have he : a = m := by
      have hb := Nat.sqrt_eq a
      have hc := Nat.sqrt_eq m
      rw [← ha] at hb
      rw [← h] at hc
      exact hb.symm.trans hc
    subst a
    exact ⟨fun ht => (gapFunctional_word w h).mpr (hd ht),
      (gapReach_word w h (gapOrigin hm) (gapTarget hm)).mpr hr⟩
  · rintro ⟨hd, hr⟩
    exact ⟨m, hm, h, fun ht => (gapFunctional_word w h).mp (hd ht),
      (gapReach_word w h (gapOrigin hm) (gapTarget hm)).mp hr⟩

private theorem gapFamily_correct (det : Bool) (w : List Bool) :
    w ∈ HolzerGapLanguage det ↔ HolzerBPAccepts (gapFamily det w.length) (HolzerBPInput w) := by
  unfold gapFamily
  split
  · rename_i h
    exact (gapLanguage_square det w h.1 h.2).trans
      (gapSquare_accepts det h.2 h.1 (HolzerBPInput w)).symm
  · rename_i h
    constructor
    · rintro ⟨m, hm, he, _, _⟩
      have hs : Nat.sqrt w.length = m := by
        rw [he, Nat.sqrt_eq]
      exact (h ⟨by rw [hs]; exact hm, by rw [hs]; exact he⟩).elim
    · intro ha
      exact (gapReject_accepts (HolzerBPInput w) ha).elim

/-- Holzer, Lemma 14 (layered branching-program form): the chosen
monotone adjacency-matrix accessibility languages have linear width
and polynomial depth, with functionality checked in the deterministic
case. The width and depth bounds are uniform over the input length. -/
theorem HolzerGapProgramStatement_holds : HolzerGapProgramStatement := by
  intro det
  exact ⟨by omega, gapFamily det, 3, 4, 2, by omega, by omega,
    gapFamily_bounds det, gapFamily_correct det⟩

#print axioms HolzerGapProgramStatement_holds

end

end Agafonov.Holzer
