import Agafonov.MatrixNormality.UniformWordConcentration

/-!
# Elementary identities for uniform word probabilities

Complement, monotonicity and the two-event union bound for `wordProb`, the
uniform probability of a set of length-`N` words. They are stated for any
decidability instances: the proofs compare filters through `congr`, so callers
need not match the classical instances chosen inside `wordProb`.
-/

namespace Agafonov

/-- The probability of the complement of an event is one minus its
probability. -/
theorem wordProb_not {q N : ℕ} (hq : 0 < q)
    (P : (Fin N → Fin q) → Prop) :
    wordProb N (fun z => ¬ P z) = 1 - wordProb N P := by
  classical
  have hNat :
      (Finset.univ.filter P).card +
        (Finset.univ.filter fun z => ¬ P z).card = q ^ N := by
    simpa using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N → Fin q))) P)
  have hcard :
      ((Finset.univ.filter P).card : ℝ) +
        ((Finset.univ.filter fun z => ¬ P z).card : ℝ) =
          (q : ℝ) ^ N := by
    exact_mod_cast hNat
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (q : ℝ) ^ N ≠ 0 := (pow_pos hqR N).ne'
  unfold wordProb
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden, add_comm]
  convert hcard

/-- Uniform word probability is monotone under implication of events. -/
theorem wordProb_mono {q N : ℕ} (hq : 0 < q)
    {P Q : (Fin N → Fin q) → Prop} (hPQ : ∀ z, P z → Q z) :
    wordProb N P ≤ wordProb N Q := by
  classical
  have hsub :
      (Finset.univ.filter P) ⊆ (Finset.univ.filter Q) := by
    intro z hz
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, hPQ z (Finset.mem_filter.mp hz).2⟩
  have hcard :
      ((Finset.univ.filter P).card : ℝ) ≤
        ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hden : (0 : ℝ) < (q : ℝ) ^ N :=
    pow_pos (by exact_mod_cast hq) N
  unfold wordProb
  refine div_le_div_of_nonneg_right ?_ hden.le
  refine le_trans (le_of_eq ?_) (hcard.trans (le_of_eq ?_))
  · congr
  · congr

/-- Two events of probability at least `1 - δ` and `1 - ε` hold together
with probability at least `1 - (δ + ε)`; no independence is assumed. -/
theorem wordProb_and_ge {q N : ℕ} (hq : 0 < q)
    (P Q : (Fin N → Fin q) → Prop) (δ ε : ℝ)
    (hP : 1 - δ ≤ wordProb N P) (hQ : 1 - ε ≤ wordProb N Q) :
    1 - (δ + ε) ≤ wordProb N (fun z => P z ∧ Q z) := by
  classical
  have hsplit :
      wordProb N (fun z => ¬ (P z ∧ Q z)) ≤
        wordProb N (fun z => ¬ P z) + wordProb N (fun z => ¬ Q z) := by
    let A : Finset (Fin N → Fin q) := Finset.univ.filter fun z => ¬ P z
    let B : Finset (Fin N → Fin q) := Finset.univ.filter fun z => ¬ Q z
    let S : Finset (Fin N → Fin q) :=
      Finset.univ.filter fun z => ¬ (P z ∧ Q z)
    have hsub : S ⊆ A ∪ B := by
      intro z hz
      have hn := (Finset.mem_filter.mp hz).2
      by_cases hp : P z
      · have hnq : ¬ Q z := fun hqz => hn ⟨hp, hqz⟩
        exact Finset.mem_union_right A
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnq⟩)
      · exact Finset.mem_union_left B
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hp⟩)
    have hcard : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast
        ((Finset.card_le_card hsub).trans (Finset.card_union_le A B))
    have hden : (0 : ℝ) < (q : ℝ) ^ N :=
      pow_pos (by exact_mod_cast hq) N
    unfold wordProb
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    refine le_trans (le_of_eq ?_) (hcard.trans (le_of_eq ?_))
    · dsimp only [S]
      congr
    · dsimp only [A, B]
      congr
  rw [wordProb_not hq, wordProb_not hq P, wordProb_not hq Q] at hsplit
  linarith

end Agafonov

#print axioms Agafonov.wordProb_not
#print axioms Agafonov.wordProb_mono
#print axioms Agafonov.wordProb_and_ge
